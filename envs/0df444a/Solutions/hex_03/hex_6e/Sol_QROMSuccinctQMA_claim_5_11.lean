-- Prove2me | solution 1 for QROMSuccinctQMA.claim_5_11
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:59:19.634745+00:00
-- url     : https://prove2.me/submissions/4320d7eb-f034-4474-9a9a-ee156755f916

import Mathlib
import Definitions.hex_38.hex_b5.Def_QROMSuccinctQMA_CompressedOracle

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open scoped Kronecker Matrix

open QROMSuccinctQMA

namespace QROMSuccinctQMA.Aux511

section Cell

variable (m : ℕ)

theorem hatAmp_real (a : Bits m) : star (hatAmp m a (zeros m)) = hatAmp m a (zeros m) := by
  unfold hatAmp
  simp [star_pow, star_neg, star_one]

theorem hatAmp_sq_sum : ∑ a : Bits m, hatAmp m a (zeros m) * star (hatAmp m a (zeros m)) = 1 := by
  have h1 : ∀ a : Bits m, hatAmp m a (zeros m) * star (hatAmp m a (zeros m)) =
      (((Real.sqrt 2)⁻¹ ^ m) ^ 2 : ℝ) := by
    intro a
    rw [hatAmp_real]
    unfold hatAmp
    have : bdot a (zeros m) = 0 := by
      unfold bdot zeros
      simp
    rw [this]
    push_cast
    ring
  have hr : (((Real.sqrt 2)⁻¹ ^ m) ^ 2 : ℝ) = (1 / 2 : ℝ) ^ m := by
    rw [← pow_mul, mul_comm, pow_mul, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  simp only [h1, hr, Finset.sum_const, Finset.card_univ]
  rw [show Fintype.card (Bits m) = 2 ^ m by simp, nsmul_eq_mul]
  push_cast
  rw [← mul_pow]
  norm_num

theorem hz_herm : (hatZeroProj m)ᴴ = hatZeroProj m := by
  ext a b
  rw [Matrix.conjTranspose_apply]
  cases a <;> cases b <;> simp [hatZeroProj, hatAmp_real, mul_comm]

theorem hz_idem : hatZeroProj m * hatZeroProj m = hatZeroProj m := by
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_option]
  cases a <;> cases b
  · simp [hatZeroProj]
  · simp [hatZeroProj]
  · simp [hatZeroProj]
  · rename_i a b
    simp only [hatZeroProj, Matrix.of_apply, zero_mul, zero_add]
    have : ∀ c : Bits m, hatAmp m a (zeros m) * star (hatAmp m c (zeros m)) *
        (hatAmp m c (zeros m) * star (hatAmp m b (zeros m))) =
        (hatAmp m c (zeros m) * star (hatAmp m c (zeros m))) *
          (hatAmp m a (zeros m) * star (hatAmp m b (zeros m))) := fun c => by ring
    simp only [this, ← Finset.sum_mul, hatAmp_sq_sum, one_mul]

theorem hz_none_left (c : Cell m) : hatZeroProj m none c = 0 := by
  cases c <;> simp [hatZeroProj]

theorem hz_none_right (c : Cell m) : hatZeroProj m c none = 0 := by
  cases c <;> simp [hatZeroProj]

end Cell

section PiOp

variable {X : Type} [Fintype X] [DecidableEq X] {m : ℕ}

theorem piOp_mul (A B : X → Matrix (Cell m) (Cell m) ℂ) :
    piOp A * piOp B = piOp (fun x => A x * B x) := by
  ext D D'
  simp only [piOp, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro D'' _
  rw [← Finset.prod_mul_distrib]

theorem siteOp_eq (x : X) (B : Matrix (Cell m) (Cell m) ℂ) :
    siteOp x B = piOp (Function.update (fun _ => (1 : Matrix (Cell m) (Cell m) ℂ)) x B) := by
  ext D D'
  simp only [siteOp, piOp, Matrix.of_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
  simp only [Function.update_self]
  by_cases h : ∀ z, z ≠ x → D z = D' z
  · rw [if_pos h, Finset.prod_eq_one, mul_one]
    intro z hz
    have hzx : z ≠ x := Finset.ne_of_mem_erase hz
    rw [Function.update_of_ne hzx, h z hzx, Matrix.one_apply_eq]
  · rw [if_neg h]
    push_neg at h
    obtain ⟨z, hzx, hne⟩ := h
    rw [Finset.prod_eq_zero (i := z) (Finset.mem_erase.mpr ⟨hzx, Finset.mem_univ z⟩), mul_zero]
    rw [Function.update_of_ne hzx, Matrix.one_apply_ne hne]

theorem piOp_conjTranspose (A : X → Matrix (Cell m) (Cell m) ℂ) :
    (piOp A)ᴴ = piOp (fun x => (A x)ᴴ) := by
  ext D D'
  simp only [piOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [show star (∏ x, A x (D' x) (D x)) = (starRingEnd ℂ) (∏ x, A x (D' x) (D x)) from rfl,
    map_prod]
  rfl

theorem piOp_one : piOp (fun _ : X => (1 : Matrix (Cell m) (Cell m) ℂ)) = 1 := by
  ext D D'
  simp only [piOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h : D = D'
  · subst h; simp
  · rw [if_neg h]
    have : ∃ z, D z ≠ D' z := by
      by_contra hc; push_neg at hc; exact h (funext hc)
    obtain ⟨z, hz⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ z) (if_neg hz)

/-- Operators that never connect `⊥` with a non-`⊥` cell value. -/
def NoneDiag (B : Matrix (Cell m) (Cell m) ℂ) : Prop :=
  ∀ c c', ¬ (c = none ↔ c' = none) → B c c' = 0

/-- The non-`⊥` pattern of a database. -/
def pat (D : DB X m) : Finset X := Finset.univ.filter fun x => D x ≠ none

theorem pat_ne {D D' : DB X m} (h : pat D ≠ pat D') : ∃ x, ¬ (D x = none ↔ D' x = none) := by
  by_contra hc
  push_neg at hc
  apply h
  ext x
  simp only [pat, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [not_iff_not]
  exact hc x

theorem piOp_patDiag (A : X → Matrix (Cell m) (Cell m) ℂ) (hA : ∀ x, NoneDiag (A x))
    (D D' : DB X m) (h : pat D ≠ pat D') : piOp A D D' = 0 := by
  obtain ⟨x, hx⟩ := pat_ne h
  simp only [piOp, Matrix.of_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ x) (hA x _ _ hx)

theorem noneDiag_one : NoneDiag (1 : Matrix (Cell m) (Cell m) ℂ) := by
  intro c c' h
  rw [Matrix.one_apply_ne]
  intro hcc
  exact h (hcc ▸ Iff.rfl)

theorem noneDiag_hz : NoneDiag (hatZeroProj m) := by
  intro c c' h
  cases c with
  | none => exact hz_none_left m c'
  | some a =>
    cases c' with
    | none => exact hz_none_right m _
    | some b => exact absurd (by simp) h

theorem noneDiag_sub {B B' : Matrix (Cell m) (Cell m) ℂ} (hB : NoneDiag B) (hB' : NoneDiag B') :
    NoneDiag (B - B') := by
  intro c c' h
  rw [Matrix.sub_apply, hB c c' h, hB' c c' h, sub_zero]

theorem noneDiag_update (x : X) {B : Matrix (Cell m) (Cell m) ℂ} (hB : NoneDiag B) :
    ∀ z, NoneDiag (Function.update (fun _ => (1 : Matrix (Cell m) (Cell m) ℂ)) x B z) := by
  intro z
  by_cases hz : z = x
  · subst hz; rw [Function.update_self]; exact hB
  · rw [Function.update_of_ne hz]; exact noneDiag_one

end PiOp


section Ops

variable {X : Type} [Fintype X] [DecidableEq X] (m : ℕ)

/-- `Π_{x ∈ T} (I − |0̂⟩⟨0̂|_{D[x]})`. -/
noncomputable def Nt (T : Finset X) : Matrix (DB X m) (DB X m) ℂ :=
  piOp (fun x => if x ∈ T then 1 - hatZeroProj m else 1)

theorem Nt_univ : Nt m (Finset.univ : Finset X) = PiNoHatZero X m := by
  simp [Nt, PiNoHatZero]

theorem Nt_empty : Nt m (∅ : Finset X) = 1 := by
  simp only [Nt, Finset.notMem_empty, if_false]
  exact piOp_one

theorem hz_comm_sub : (1 - hatZeroProj m) * hatZeroProj m = hatZeroProj m * (1 - hatZeroProj m) := by
  rw [sub_mul, mul_sub, one_mul, mul_one]

theorem one_sub_hz_idem : (1 - hatZeroProj m) * (1 - hatZeroProj m) = 1 - hatZeroProj m := by
  rw [sub_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul, hz_idem]
  abel

theorem Nt_insert (x : X) (T : Finset X) (hx : x ∉ T) :
    Nt m (insert x T) = Nt m T * siteOp x (1 - hatZeroProj m) := by
  rw [Nt, Nt, siteOp_eq, piOp_mul]
  congr 1
  funext z
  by_cases hz : z = x
  · subst hz
    simp [hx]
  · rw [Function.update_of_ne hz, mul_one]
    simp [Finset.mem_insert, hz]

theorem Nt_herm (T : Finset X) : (Nt m T)ᴴ = Nt m T := by
  rw [Nt, piOp_conjTranspose]
  congr 1
  funext z
  split_ifs
  · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hz_herm]
  · exact Matrix.conjTranspose_one

theorem Nt_idem (T : Finset X) : Nt m T * Nt m T = Nt m T := by
  rw [Nt, piOp_mul]
  congr 1
  funext z
  split_ifs
  · exact one_sub_hz_idem m
  · exact mul_one 1

theorem Nt_comm_P (T : Finset X) (x : X) :
    Nt m T * siteOp x (hatZeroProj m) = siteOp x (hatZeroProj m) * Nt m T := by
  rw [Nt, siteOp_eq, piOp_mul, piOp_mul]
  congr 1
  funext z
  by_cases hz : z = x
  · subst hz
    simp only [Function.update_self]
    split_ifs
    · exact hz_comm_sub m
    · rw [one_mul, mul_one]
  · rw [Function.update_of_ne hz, mul_one, one_mul]

theorem P_herm (x : X) : (siteOp x (hatZeroProj m))ᴴ = siteOp x (hatZeroProj m) := by
  rw [siteOp_eq, piOp_conjTranspose]
  congr 1
  funext z
  by_cases hz : z = x
  · subst hz; simp only [Function.update_self]; exact hz_herm m
  · rw [Function.update_of_ne hz]; exact Matrix.conjTranspose_one

theorem P_idem (x : X) : siteOp x (hatZeroProj m) * siteOp x (hatZeroProj m) =
    siteOp x (hatZeroProj m) := by
  rw [siteOp_eq, piOp_mul]
  congr 1
  funext z
  by_cases hz : z = x
  · subst hz; simp only [Function.update_self]; exact hz_idem m
  · rw [Function.update_of_ne hz]; exact mul_one 1

theorem N_absorb (x : X) : PiNoHatZero X m * siteOp x (1 - hatZeroProj m) = PiNoHatZero X m := by
  rw [← Nt_univ]
  unfold Nt
  rw [siteOp_eq, piOp_mul]
  congr 1
  funext z
  by_cases hz : z = x
  · subst hz; simp only [Function.update_self, Finset.mem_univ, if_true]; exact one_sub_hz_idem m
  · rw [Function.update_of_ne hz, mul_one]

theorem siteOp_one_sub (x : X) :
    siteOp x (1 - hatZeroProj m) = 1 - siteOp x (hatZeroProj m) := by
  ext D D'
  simp only [siteOp, Matrix.of_apply, Matrix.sub_apply]
  by_cases h : ∀ z, z ≠ x → D z = D' z
  · rw [if_pos h, if_pos h]
    congr 1
    by_cases hD : D = D'
    · subst hD; simp
    · have hx : D x ≠ D' x := by
        intro hx; apply hD; funext z
        by_cases hz : z = x
        · subst hz; exact hx
        · exact h z hz
      rw [Matrix.one_apply_ne hx, Matrix.one_apply_ne hD]
  · rw [if_neg h, if_neg h, sub_zero]
    have hD : D ≠ D' := by
      intro hD; apply h; intro z _; rw [hD]
    rw [Matrix.one_apply_ne hD]

end Ops

section Lift

variable {G H : Type} [Fintype G] [DecidableEq G] [Fintype H] [DecidableEq H]

theorem onSnd_apply (B : Matrix H H ℂ) (g g' : G) (a a' : H) :
    onSnd (G := G) B (g, a) (g', a') = (1 : Matrix G G ℂ) g g' * B a a' := by
  simp [onSnd, Matrix.kronecker_apply]

theorem onSnd_mul' (A B : Matrix H H ℂ) : onSnd (G := G) A * onSnd B = onSnd (A * B) := by
  unfold onSnd
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem onSnd_sub' (A B : Matrix H H ℂ) : onSnd (G := G) A - onSnd B = onSnd (A - B) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [onSnd_apply, mul_sub]

theorem onSnd_one' : onSnd (G := G) (1 : Matrix H H ℂ) = 1 := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [onSnd_apply]
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [h1, h2]

theorem onSnd_conjTranspose' (B : Matrix H H ℂ) : (onSnd (G := G) B)ᴴ = onSnd Bᴴ := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  rw [Matrix.conjTranspose_apply, onSnd_apply, onSnd_apply, Matrix.conjTranspose_apply]
  simp only [Matrix.one_apply, star_mul', apply_ite star, star_one, star_zero]
  by_cases h : a = a'
  · subst h; simp
  · simp [h, Ne.symm h]

end Lift

section Blocks

variable {X R : Type} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R] {m : ℕ}

def PatDiagG (M : Matrix (R × DB X m) (R × DB X m) ℂ) : Prop :=
  ∀ p q, pat p.2 ≠ pat q.2 → M p q = 0

def InBlock (S : Finset X) (v : R × DB X m → ℂ) : Prop := ∀ p, pat p.2 ≠ S → v p = 0

theorem patDiag_mul {M M' : Matrix (R × DB X m) (R × DB X m) ℂ} (hM : PatDiagG M)
    (hM' : PatDiagG M') : PatDiagG (M * M') := by
  intro p q hpq
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro r _
  by_cases h : pat p.2 = pat r.2
  · rw [hM' r q (by rw [← h]; exact hpq), mul_zero]
  · rw [hM p r h, zero_mul]

theorem patDiag_sub {M M' : Matrix (R × DB X m) (R × DB X m) ℂ} (hM : PatDiagG M)
    (hM' : PatDiagG M') : PatDiagG (M - M') := by
  intro p q hpq
  rw [Matrix.sub_apply, hM p q hpq, hM' p q hpq, sub_zero]

theorem patDiag_one : PatDiagG (1 : Matrix (R × DB X m) (R × DB X m) ℂ) := by
  intro p q hpq
  rw [Matrix.one_apply_ne]
  intro h
  exact hpq (by rw [h])

theorem patDiag_onSnd (B : Matrix (DB X m) (DB X m) ℂ)
    (hB : ∀ D D', pat D ≠ pat D' → B D D' = 0) : PatDiagG (onSnd (G := R) B) := by
  rintro ⟨r, D⟩ ⟨r', D'⟩ hpq
  rw [onSnd_apply, hB D D' hpq, mul_zero]

theorem patDiag_piOp (A : X → Matrix (Cell m) (Cell m) ℂ) (hA : ∀ x, NoneDiag (A x)) :
    PatDiagG (onSnd (G := R) (piOp A)) :=
  patDiag_onSnd _ (fun D D' h => piOp_patDiag A hA D D' h)

theorem inBlock_mulVec {M : Matrix (R × DB X m) (R × DB X m) ℂ} (hM : PatDiagG M)
    {S : Finset X} {v : R × DB X m → ℂ} (hv : InBlock S v) : InBlock S (M *ᵥ v) := by
  intro p hp
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro q _
  by_cases h : pat q.2 = S
  · rw [hM p q (by rw [h]; exact hp), zero_mul]
  · rw [hv q h, mul_zero]

/-- Pattern-diagonal operators commute with functions of the pattern. -/
theorem patDiag_comm_diag {M : Matrix (R × DB X m) (R × DB X m) ℂ} (hM : PatDiagG M)
    (g : Finset X → ℂ) :
    M * onSnd (G := R) (Matrix.diagonal fun D => g (pat D)) =
      onSnd (G := R) (Matrix.diagonal fun D => g (pat D)) * M := by
  ext ⟨r, D⟩ ⟨r', D'⟩
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_prod_type]
  simp only [onSnd_apply, Matrix.diagonal_apply, Matrix.one_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  by_cases h : pat D = pat D'
  · rw [h]; ring
  · rw [hM (r, D) (r', D') h]; ring

end Blocks

section Norms

variable {G : Type} [Fintype G] [DecidableEq G]

theorem dot_adj (M : Matrix G G ℂ) (u v : G → ℂ) : star (M *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ (Mᴴ *ᵥ v) := by
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec]

theorem vnorm_sq (v : G → ℂ) : vnorm v ^ 2 = (star v ⬝ᵥ v).re := by
  unfold vnorm
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem vnorm_nonneg' (v : G → ℂ) : 0 ≤ vnorm v := norm_nonneg _

theorem vnorm_add_le (u v : G → ℂ) : vnorm (u + v) ≤ vnorm u + vnorm v := by
  unfold vnorm
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

theorem vnorm_zero' : vnorm (0 : G → ℂ) = 0 := by
  unfold vnorm
  simp

theorem vnorm_mulVec_le (M : Matrix G G ℂ) (v : G → ℂ) : vnorm (M *ᵥ v) ≤ opNorm M * vnorm v := by
  unfold vnorm opNorm
  have : (WithLp.toLp 2 (M *ᵥ v) : EuclideanSpace ℂ G) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) M (WithLp.toLp 2 v) := rfl
  rw [this]
  exact ContinuousLinearMap.le_opNorm _ _

theorem opNorm_le_of (M : Matrix G G ℂ) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ v, vnorm (M *ᵥ v) ≤ K * vnorm v) : opNorm M ≤ K := by
  unfold opNorm
  apply ContinuousLinearMap.opNorm_le_bound _ hK
  intro v
  have := h v.ofLp
  unfold vnorm at this
  exact this

theorem vnorm_pythag (a b : G → ℂ) (h : star a ⬝ᵥ b = 0) :
    vnorm (a + b) ^ 2 = vnorm a ^ 2 + vnorm b ^ 2 := by
  rw [vnorm_sq, vnorm_sq, vnorm_sq]
  have h2 : star b ⬝ᵥ a = 0 := by
    have : star b ⬝ᵥ a = star (star a ⬝ᵥ b) := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
      apply Finset.sum_congr rfl
      intro i _
      ring
    rw [this, h, star_zero]
  rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add, h, h2]
  simp

theorem vnorm_proj_le (M : Matrix G G ℂ) (hM : Mᴴ = M) (hM2 : M * M = M) (v : G → ℂ) :
    vnorm (M *ᵥ v) ≤ vnorm v := by
  have hdec : v = M *ᵥ v + (1 - M) *ᵥ v := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  have horth : star (M *ᵥ v) ⬝ᵥ ((1 - M) *ᵥ v) = 0 := by
    rw [dot_adj, hM, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, hM2, sub_self,
      Matrix.zero_mulVec, dotProduct_zero]
  have := vnorm_pythag _ _ horth
  rw [← hdec] at this
  have h0 : 0 ≤ vnorm ((1 - M) *ᵥ v) ^ 2 := sq_nonneg _
  have h1 : vnorm (M *ᵥ v) ^ 2 ≤ vnorm v ^ 2 := by linarith
  exact (pow_le_pow_iff_left₀ (vnorm_nonneg' _) (vnorm_nonneg' _) (by norm_num)).mp h1

theorem opNorm_conjTranspose' (M : Matrix G G ℂ) : opNorm Mᴴ = opNorm M := by
  unfold opNorm
  rw [← Matrix.star_eq_conjTranspose, map_star]
  exact norm_star (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := G) M)

theorem opNorm_sub_le' (M M' : Matrix G G ℂ) : opNorm (M - M') ≤ opNorm M + opNorm M' := by
  unfold opNorm
  rw [map_sub]
  exact norm_sub_le _ _

end Norms

/-- `Π_⊥` at one site is diagonal. -/
theorem siteOp_bot {X : Type} [Fintype X] [DecidableEq X] (m : ℕ) (x : X) :
    siteOp x (botProj m) = Matrix.diagonal fun D : DB X m => if D x = none then 1 else 0 := by
  ext D D'
  simp only [siteOp, botProj, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases h : D = D'
  · subst h
    simp
  · rw [if_neg h]
    split_ifs with h1 h2
    · exfalso
      apply h
      funext z
      by_cases hz : z = x
      · subst hz; rw [h2.1, h2.2]
      · exact h1 z hz
    · rfl
    · rfl


theorem vnorm_sq' {G : Type} [Fintype G] [DecidableEq G] (v : G → ℂ) :
    vnorm v ^ 2 = ∑ p, ‖v p‖ ^ 2 := by
  unfold vnorm
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]

/-- Splitting a vector into its pattern blocks. -/
theorem block_split {X R : Type} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R] {m : ℕ}
    (T0 : Matrix (R × DB X m) (R × DB X m) ℂ) (hT0 : PatDiagG T0) (w : R × DB X m → ℂ) :
    vnorm (T0 *ᵥ w) ^ 2 =
      ∑ S : Finset X, vnorm (T0 *ᵥ (fun p => if pat p.2 = S then w p else 0)) ^ 2 := by
  simp only [vnorm_sq']
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_eq_single (pat p.2)]
  · congr 2
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_congr rfl
    intro q _
    by_cases h : pat q.2 = pat p.2
    · rw [if_pos h]
    · rw [if_neg h, mul_zero, hT0 p q (Ne.symm h), zero_mul]
  · intro S _ hS
    have : (T0 *ᵥ fun p => if pat p.2 = S then w p else 0) p = 0 := by
      apply inBlock_mulVec hT0 (S := S)
      · intro q hq
        show (if pat q.2 = S then w q else 0) = 0
        rw [if_neg hq]
      · exact Ne.symm hS
    rw [this, norm_zero]
    norm_num
  · intro h; exact absurd (Finset.mem_univ _) h

theorem onSnd_diag_mulVec {X R : Type} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]
    {m : ℕ} (g : DB X m → ℂ) (u : R × DB X m → ℂ) :
    onSnd (G := R) (Matrix.diagonal g) *ᵥ u = fun p => g p.2 * u p := by
  funext ⟨r, D⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [onSnd_apply, Matrix.diagonal_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem main511 {X R : Type} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R] (m t : ℕ)
    (A : Matrix (R × DB X m) (R × DB X m) ℂ) (hA : Aᴴ = A)
    (hbot : ∀ x : X, comm A (onSnd (siteOp x (botProj m))) = 0) :
    opNorm (onSnd (PiSize X m t) * comm (onSnd (PiNoHatZero X m)) A * onSnd (PiSize X m t)) ≤
      2 * Real.sqrt t * ⨆ x : X, opNorm (onSnd (PiSize X m t) * onSnd (siteOp x (1 - hatZeroProj m)) *
        A * onSnd (siteOp x (hatZeroProj m)) * onSnd (PiSize X m t)) := by
  classical
  set Ps : Matrix (R × DB X m) (R × DB X m) ℂ := onSnd (PiSize X m t) with hPs
  set N : Matrix (R × DB X m) (R × DB X m) ℂ := onSnd (PiNoHatZero X m) with hN
  set P : X → Matrix (R × DB X m) (R × DB X m) ℂ :=
    fun x => onSnd (siteOp x (hatZeroProj m)) with hP
  set Q : X → Matrix (R × DB X m) (R × DB X m) ℂ :=
    fun x => onSnd (siteOp x (1 - hatZeroProj m)) with hQ
  set NT : Finset X → Matrix (R × DB X m) (R × DB X m) ℂ := fun T => onSnd (Nt m T) with hNT
  set c := ⨆ x : X, opNorm (Ps * Q x * A * P x * Ps) with hc
  have hc0 : 0 ≤ c := Real.iSup_nonneg (fun x => norm_nonneg _)
  -- basic algebra
  have hQP : ∀ x, Q x = 1 - P x := by
    intro x
    simp only [hQ, hP]
    rw [siteOp_one_sub, ← onSnd_sub', onSnd_one']
  have hNTu : NT Finset.univ = N := by simp only [hNT, hN, Nt_univ]
  have hNT0 : NT ∅ = 1 := by simp only [hNT, Nt_empty, onSnd_one']
  have hNTins : ∀ x T, x ∉ T → NT (insert x T) = NT T * Q x := by
    intro x T hx
    simp only [hNT, hQ]
    rw [Nt_insert m x T hx, onSnd_mul']
  have hNTh : ∀ T, (NT T)ᴴ = NT T := by
    intro T; simp only [hNT]; rw [onSnd_conjTranspose', Nt_herm]
  have hNTi : ∀ T, NT T * NT T = NT T := by
    intro T; simp only [hNT]; rw [onSnd_mul', Nt_idem]
  have hNTP : ∀ T x, NT T * P x = P x * NT T := by
    intro T x; simp only [hNT, hP]; rw [onSnd_mul', onSnd_mul', Nt_comm_P]
  have hPh : ∀ x, (P x)ᴴ = P x := by
    intro x; simp only [hP]; rw [onSnd_conjTranspose', P_herm]
  have hPi : ∀ x, P x * P x = P x := by
    intro x; simp only [hP]; rw [onSnd_mul', P_idem]
  have hNabs : ∀ x, N * Q x = N := by
    intro x; simp only [hN, hQ]; rw [onSnd_mul', N_absorb]
  have hNh : Nᴴ = N := by rw [← hNTu]; exact hNTh _
  have hNi : N * N = N := by rw [← hNTu]; exact hNTi _
  -- `Ps` is a function of the pattern
  have hPsdiag : Ps = onSnd (Matrix.diagonal fun D : DB X m =>
      (fun S : Finset X => if S.card ≤ t then (1 : ℂ) else 0) (pat D)) := by
    simp only [hPs, PiSize, dbDiag]
    rfl
  have hPsh : Psᴴ = Ps := by
    rw [hPsdiag, onSnd_conjTranspose', Matrix.diagonal_conjTranspose]
    congr 2
    funext D
    simp only [Pi.star_apply]
    split_ifs <;> simp
  have hPsi : Ps * Ps = Ps := by
    rw [hPsdiag, onSnd_mul', Matrix.diagonal_mul_diagonal]
    congr 2
    funext D
    dsimp only
    split_ifs <;> simp
  -- pattern-diagonality
  have hAd : PatDiagG A := by
    intro p q hpq
    obtain ⟨x, hx⟩ := pat_ne hpq
    have hcx := hbot x
    unfold comm at hcx
    have hB : onSnd (G := R) (siteOp x (botProj m)) =
        Matrix.diagonal (fun p : R × DB X m => if p.2 x = none then (1 : ℂ) else 0) := by
      rw [siteOp_bot]
      ext ⟨r, D⟩ ⟨r', D'⟩
      rw [onSnd_apply]
      simp only [Matrix.diagonal_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases h1 : r = r' <;> by_cases h2 : D = D' <;> simp [h1, h2]
    rw [hB, sub_eq_zero] at hcx
    have := congrFun (congrFun hcx p) q
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at this
    by_cases hp : p.2 x = none
    · have hq : ¬ q.2 x = none := fun hq => hx ⟨fun _ => hq, fun _ => hp⟩
      simp only [hp, hq, if_true, if_false, mul_zero, one_mul] at this
      exact this.symm
    · have hq : q.2 x = none := by
        by_contra hq
        exact hx ⟨fun h => absurd h hp, fun h => absurd h hq⟩
      simp only [hp, hq, if_true, if_false, mul_one, zero_mul] at this
      exact this
  have hNTd : ∀ T, PatDiagG (NT T) := by
    intro T
    simp only [hNT, Nt]
    apply patDiag_piOp
    intro z
    split_ifs
    · exact noneDiag_sub noneDiag_one (noneDiag_hz (m := m))
    · exact noneDiag_one
  have hNd : PatDiagG N := by rw [← hNTu]; exact hNTd _
  have hPd : ∀ x, PatDiagG (P x) := by
    intro x
    simp only [hP]
    rw [siteOp_eq]
    exact patDiag_piOp _ (noneDiag_update x (noneDiag_hz (m := m)))
  have hQd : ∀ x, PatDiagG (Q x) := by
    intro x; rw [hQP]; exact patDiag_sub patDiag_one (hPd x)
  -- commutation with `Ps`
  have hcommPs : ∀ M, PatDiagG M → M * Ps = Ps * M := by
    intro M hM
    rw [hPsdiag]
    exact patDiag_comm_diag hM (fun S : Finset X => if S.card ≤ t then (1 : ℂ) else 0)
  have hPsA := hcommPs A hAd
  have hPsP : ∀ x, P x * Ps = Ps * P x := fun x => hcommPs _ (hPd x)
  have hPsQ : ∀ x, Q x * Ps = Ps * Q x := fun x => hcommPs _ (hQd x)
  have hPsNT : ∀ T, NT T * Ps = Ps * NT T := fun T => hcommPs _ (hNTd T)
  -- the per-site constant
  have hcx : ∀ x (y : R × DB X m → ℂ), Ps *ᵥ y = y →
      vnorm ((Q x * A * P x) *ᵥ y) ≤ c * vnorm y := by
    intro x y hy
    have hcomm' : Ps * Q x * A * P x = Q x * A * P x * Ps := by
      calc Ps * Q x * A * P x = Q x * (Ps * A) * P x := by rw [← hPsQ x, Matrix.mul_assoc (Q x)]
        _ = Q x * A * (Ps * P x) := by rw [← hPsA]; simp only [Matrix.mul_assoc]
        _ = Q x * A * P x * Ps := by rw [← hPsP x]; simp only [Matrix.mul_assoc]
    have e : (Q x * A * P x) *ᵥ y = (Ps * Q x * A * P x * Ps) *ᵥ y := by
      calc (Q x * A * P x) *ᵥ y = (Q x * A * P x) *ᵥ (Ps *ᵥ y) := by rw [hy]
        _ = (Q x * A * P x * Ps) *ᵥ y := by rw [Matrix.mulVec_mulVec]
        _ = (Ps * Q x * A * P x) *ᵥ y := by rw [hcomm']
        _ = (Ps * Q x * A * P x) *ᵥ (Ps *ᵥ y) := by rw [hy]
        _ = (Ps * Q x * A * P x * Ps) *ᵥ y := by rw [Matrix.mulVec_mulVec]
    rw [e]
    calc vnorm ((Ps * Q x * A * P x * Ps) *ᵥ y) ≤ opNorm (Ps * Q x * A * P x * Ps) * vnorm y :=
          vnorm_mulVec_le _ _
      _ ≤ c * vnorm y :=
          mul_le_mul_of_nonneg_right
            (le_ciSup (f := fun x => opNorm (Ps * Q x * A * P x * Ps)) (Set.finite_range _).bddAbove x)
            (vnorm_nonneg' _)
  -- the estimate on one pattern block
  have hblock : ∀ (S : Finset X) (z : R × DB X m → ℂ), InBlock S z → Ps *ᵥ z = z →
      vnorm ((N * A * (1 - N)) *ᵥ z) ≤ c * Real.sqrt S.card * vnorm z := by
    intro S z hz hPz
    have hPzero : ∀ x, x ∉ S → P x *ᵥ z = 0 := by
      intro x hx
      funext ⟨r, D⟩
      simp only [hP, Matrix.mulVec, dotProduct, Pi.zero_apply]
      apply Finset.sum_eq_zero
      rintro ⟨r', D'⟩ _
      by_cases hD' : pat D' = S
      · have hnone : D' x = none := by
          by_contra hne
          apply hx
          rw [← hD']
          simp [pat, hne]
        rw [onSnd_apply]
        simp only [siteOp, Matrix.of_apply]
        rw [hnone, hz_none_right]
        simp
      · rw [hz (r', D') hD', mul_zero]
    have key : ∀ T : Finset X, ∃ b : X → ℝ, (∀ x, 0 ≤ b x) ∧ (∀ x, x ∉ T → b x = 0) ∧
        (∀ x, x ∉ S → b x = 0) ∧
        vnorm ((N * A * (1 - NT T)) *ᵥ z) ≤ c * ∑ x, b x ∧
        ∑ x, b x ^ 2 = vnorm ((1 - NT T) *ᵥ z) ^ 2 := by
      intro T
      induction T using Finset.induction_on with
      | empty =>
        refine ⟨0, fun _ => le_rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_⟩
        · rw [hNT0, sub_self, Matrix.mul_zero, Matrix.zero_mulVec, vnorm_zero']
          simp
        · rw [hNT0, sub_self, Matrix.zero_mulVec, vnorm_zero']
          simp
      | insert x T hx ih =>
        obtain ⟨b, hb0, hbT, hbS, hbnorm, hbsq⟩ := ih
        set y := NT T *ᵥ (P x *ᵥ z) with hy
        clear_value y
        have hdec : (1 - NT (insert x T)) *ᵥ z = (1 - NT T) *ᵥ z + y := by
          rw [hNTins x T hx, hQP, hy, Matrix.mul_sub, Matrix.mul_one, Matrix.mulVec_mulVec,
            show (1 : Matrix (R × DB X m) (R × DB X m) ℂ) - (NT T - NT T * P x) =
              (1 - NT T) + NT T * P x by abel, Matrix.add_mulVec]
        have hyP : Ps *ᵥ y = y := by
          have hc1 : Ps * (NT T * P x) = NT T * P x * Ps := by
            rw [← Matrix.mul_assoc, ← hPsNT T, Matrix.mul_assoc, ← hPsP x, Matrix.mul_assoc]
          rw [hy]
          simp only [Matrix.mulVec_mulVec]
          rw [hc1, ← Matrix.mulVec_mulVec z (NT T * P x) Ps, hPz]
        have hyPx : P x *ᵥ y = y := by
          rw [hy]
          simp only [Matrix.mulVec_mulVec]
          congr 1
          rw [← Matrix.mul_assoc, ← hNTP T x, Matrix.mul_assoc, hPi]
        have hNAy : (N * A) *ᵥ y = N *ᵥ ((Q x * A * P x) *ᵥ y) := by
          calc (N * A) *ᵥ y = (N * A) *ᵥ (P x *ᵥ y) := by rw [hyPx]
            _ = (N * A * P x) *ᵥ y := by rw [Matrix.mulVec_mulVec]
            _ = (N * Q x * A * P x) *ᵥ y := by rw [hNabs x]
            _ = N *ᵥ ((Q x * A * P x) *ᵥ y) := by
                rw [Matrix.mulVec_mulVec]
                simp only [Matrix.mul_assoc]
        have h2 : vnorm ((N * A) *ᵥ y) ≤ c * vnorm y := by
          rw [hNAy]
          exact (vnorm_proj_le N hNh hNi _).trans (hcx x y hyP)
        have hmain : (N * A * (1 - NT (insert x T))) *ᵥ z =
            (N * A * (1 - NT T)) *ᵥ z + (N * A) *ᵥ y := by
          rw [← Matrix.mulVec_mulVec, hdec, Matrix.mulVec_add, Matrix.mulVec_mulVec]
        have hbx : b x = 0 := hbT x hx
        refine ⟨Function.update b x (vnorm y), ?_, ?_, ?_, ?_, ?_⟩
        · intro w
          by_cases hw : w = x
          · subst hw; rw [Function.update_self]; exact vnorm_nonneg' _
          · rw [Function.update_of_ne hw]; exact hb0 w
        · intro w hw
          rw [Finset.mem_insert, not_or] at hw
          rw [Function.update_of_ne hw.1]
          exact hbT w hw.2
        · intro w hw
          by_cases hwx : w = x
          · subst hwx
            rw [Function.update_self, hy, hPzero w hw, Matrix.mulVec_zero, vnorm_zero']
          · rw [Function.update_of_ne hwx]; exact hbS w hw
        · have hsum : ∑ w, Function.update b x (vnorm y) w = ∑ w, b w + vnorm y := by
            have hupd : ∀ w, Function.update b x (vnorm y) w =
                b w + (if w = x then vnorm y else 0) := by
              intro w
              by_cases hw : w = x
              · subst hw; simp [hbx]
              · simp [hw]
            simp only [hupd, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          rw [hmain, hsum, mul_add]
          exact (vnorm_add_le _ _).trans (add_le_add hbnorm h2)
        · have horth : star ((1 - NT T) *ᵥ z) ⬝ᵥ y = 0 := by
            rw [dot_adj, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hNTh, hy,
              Matrix.mulVec_mulVec, Matrix.sub_mul, Matrix.one_mul, hNTi, sub_self,
              Matrix.zero_mulVec, dotProduct_zero]
          have hsq : ∑ w, (Function.update b x (vnorm y) w) ^ 2 = ∑ w, b w ^ 2 + vnorm y ^ 2 := by
            have e : ∀ w, (Function.update b x (vnorm y) w) ^ 2 =
                b w ^ 2 + (if w = x then vnorm y ^ 2 else 0) := by
              intro w
              by_cases hw : w = x
              · subst hw; simp [hbx]
              · simp [hw]
            simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          rw [hsq, hbsq, hdec, vnorm_pythag _ _ horth]
    obtain ⟨b, hb0, _, hbS, hbnorm, hbsq⟩ := key Finset.univ
    rw [hNTu] at hbnorm hbsq
    have hsumS : ∑ x, b x = ∑ x ∈ S, b x := by
      symm
      apply Finset.sum_subset (Finset.subset_univ S)
      intro x _ hx
      exact hbS x hx
    have hsqS : ∑ x ∈ S, b x ^ 2 = ∑ x, b x ^ 2 := by
      apply Finset.sum_subset (Finset.subset_univ S)
      intro x _ hx
      rw [hbS x hx]
      ring
    have hcs : (∑ x ∈ S, b x) ^ 2 ≤ S.card * ∑ x ∈ S, b x ^ 2 := sq_sum_le_card_mul_sum_sq
    have h1N : vnorm ((1 - N) *ᵥ z) ≤ vnorm z := by
      apply vnorm_proj_le
      · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hNh]
      · rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          Matrix.one_mul, hNi]
        abel
    have hsumb : ∑ x, b x ≤ Real.sqrt S.card * vnorm z := by
      rw [hsumS]
      have h0 : 0 ≤ ∑ x ∈ S, b x := Finset.sum_nonneg (fun x _ => hb0 x)
      rw [← Real.sqrt_sq h0, ← Real.sqrt_sq (vnorm_nonneg' z), ← Real.sqrt_mul (Nat.cast_nonneg _)]
      apply Real.sqrt_le_sqrt
      calc (∑ x ∈ S, b x) ^ 2 ≤ S.card * ∑ x ∈ S, b x ^ 2 := hcs
        _ = S.card * vnorm ((1 - N) *ᵥ z) ^ 2 := by rw [hsqS, hbsq]
        _ ≤ S.card * vnorm z ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          exact pow_le_pow_left₀ (vnorm_nonneg' _) h1N 2
    calc vnorm ((N * A * (1 - N)) *ᵥ z) ≤ c * ∑ x, b x := hbnorm
      _ ≤ c * (Real.sqrt S.card * vnorm z) := mul_le_mul_of_nonneg_left hsumb hc0
      _ = c * Real.sqrt S.card * vnorm z := by ring
  -- assembling the blocks
  set T0 := N * A * (1 - N) with hT0
  have hT0d : PatDiagG T0 := patDiag_mul (patDiag_mul hNd hAd) (patDiag_sub patDiag_one hNd)
  have hPsv : ∀ u : R × DB X m → ℂ, Ps *ᵥ u =
      fun p => (if (pat p.2).card ≤ t then (1 : ℂ) else 0) * u p := by
    intro u
    rw [hPsdiag, onSnd_diag_mulVec]
  have hmainbound : opNorm (Ps * T0 * Ps) ≤ c * Real.sqrt t := by
    apply opNorm_le_of _ _ (mul_nonneg hc0 (Real.sqrt_nonneg _))
    intro v
    set w := Ps *ᵥ v with hw
    have e1 : (Ps * T0 * Ps) *ᵥ v = Ps *ᵥ (T0 *ᵥ w) := by
      rw [hw, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [e1]
    refine (vnorm_proj_le Ps hPsh hPsi _).trans ?_
    have hwS : ∀ S : Finset X, vnorm (T0 *ᵥ (fun p => if pat p.2 = S then w p else 0)) ≤
        c * Real.sqrt t * vnorm (fun p => if pat p.2 = S then w p else 0) := by
      intro S
      by_cases hS : S.card ≤ t
      · have hin : InBlock S (fun p => if pat p.2 = S then w p else 0) := by
          intro p hp
          show (if pat p.2 = S then w p else 0) = 0
          rw [if_neg hp]
        have hPsw : Ps *ᵥ (fun p => if pat p.2 = S then w p else 0) =
            fun p => if pat p.2 = S then w p else 0 := by
          rw [hPsv]
          funext p
          by_cases hp : pat p.2 = S
          · rw [if_pos hp, hp, if_pos hS, one_mul]
          · rw [if_neg hp, mul_zero]
        calc _ ≤ c * Real.sqrt S.card * vnorm (fun p => if pat p.2 = S then w p else 0) :=
              hblock S _ hin hPsw
          _ ≤ c * Real.sqrt t * vnorm (fun p => if pat p.2 = S then w p else 0) := by
              apply mul_le_mul_of_nonneg_right _ (vnorm_nonneg' _)
              apply mul_le_mul_of_nonneg_left _ hc0
              exact Real.sqrt_le_sqrt (by exact_mod_cast hS)
      · have hzero : (fun p => if pat p.2 = S then w p else 0) = 0 := by
          funext p
          by_cases hp : pat p.2 = S
          · rw [if_pos hp, hw, hPsv]
            simp only [hp, if_neg hS, zero_mul, Pi.zero_apply]
          · rw [if_neg hp]; rfl
        rw [hzero, Matrix.mulVec_zero, vnorm_zero']
        simp
    have hsq1 := block_split T0 hT0d w
    have hsq2 := block_split 1 patDiag_one w
    simp only [Matrix.one_mulVec] at hsq2
    have hle : vnorm (T0 *ᵥ w) ^ 2 ≤ (c * Real.sqrt t * vnorm w) ^ 2 := by
      rw [hsq1, mul_pow, hsq2, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro S _
      rw [← mul_pow]
      exact pow_le_pow_left₀ (vnorm_nonneg' _) (hwS S) 2
    have h2 := (pow_le_pow_iff_left₀ (vnorm_nonneg' _)
      (mul_nonneg (mul_nonneg hc0 (Real.sqrt_nonneg _)) (vnorm_nonneg' _)) (by norm_num)).mp hle
    calc vnorm (T0 *ᵥ w) ≤ c * Real.sqrt t * vnorm w := h2
      _ ≤ c * Real.sqrt t * vnorm v :=
          mul_le_mul_of_nonneg_left (vnorm_proj_le Ps hPsh hPsi v)
            (mul_nonneg hc0 (Real.sqrt_nonneg _))
  have hcommeq : Ps * comm N A * Ps = Ps * T0 * Ps - (Ps * T0 * Ps)ᴴ := by
    have hT0h : T0ᴴ = (1 - N) * A * N := by
      rw [hT0, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_one, hNh, hA, Matrix.mul_assoc]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hPsh, hT0h, hT0]
    unfold comm
    noncomm_ring
  have hfinal : opNorm (Ps * comm N A * Ps) ≤ 2 * Real.sqrt t * c := by
    rw [hcommeq]
    calc opNorm (Ps * T0 * Ps - (Ps * T0 * Ps)ᴴ) ≤ opNorm (Ps * T0 * Ps) + opNorm (Ps * T0 * Ps)ᴴ :=
          opNorm_sub_le' _ _
      _ = 2 * opNorm (Ps * T0 * Ps) := by rw [opNorm_conjTranspose']; ring
      _ ≤ 2 * (c * Real.sqrt t) := by linarith [hmainbound]
      _ = 2 * Real.sqrt t * c := by ring
  exact hfinal


end QROMSuccinctQMA.Aux511

theorem solution {X R : Type} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R] (m t : ℕ)
    (A : Matrix (R × DB X m) (R × DB X m) ℂ) (hA : Aᴴ = A)
    (hbot : ∀ x : X, comm A (onSnd (siteOp x (botProj m))) = 0) :
    opNorm (onSnd (PiSize X m t) * comm (onSnd (PiNoHatZero X m)) A * onSnd (PiSize X m t)) ≤
      2 * Real.sqrt t * ⨆ x : X, opNorm (onSnd (PiSize X m t) * onSnd (siteOp x (1 - hatZeroProj m)) * A *
        onSnd (siteOp x (hatZeroProj m)) * onSnd (PiSize X m t)) :=
  QROMSuccinctQMA.Aux511.main511 m t A hA hbot
