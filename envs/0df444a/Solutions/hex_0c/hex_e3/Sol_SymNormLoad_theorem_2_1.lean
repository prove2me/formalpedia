-- Prove2me | solution 1 for SymNormLoad.theorem_2_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:54:13.385623+00:00
-- url     : https://prove2.me/submissions/dbf935b7-4acd-4f95-b2fd-bd6f12c91520

import Mathlib
import Definitions.hex_ab.hex_48.Def_SymNormLoad_IsMonotoneSymmetricNorm
import Definitions.hex_64.hex_4e.Def_SymNormLoad_OnlineAlgorithm
import Definitions.hex_23.hex_2a.Def_SymNormLoad_IsCompetitive
import Theorems.hex_06.hex_55.Thm_SymNormLoad_lemma_A_1
import Theorems.hex_05.hex_c1.Thm_SymNormLoad_lemma_2_10
import Theorems.hex_22.hex_10.Thm_SymNormLoad_eq_2_2

section
namespace SymNormLoad.Dev.Thm21

open Function

section Basic
variable {M : ℕ}

/-- extend a function on `Fin m` by one more value. -/
def ext1 {α : Type} {m : ℕ} (Q : Fin m → α) (v : α) : Fin (m + 1) → α :=
  fun k => if hk : k.val < m then Q ⟨k.val, hk⟩ else v

theorem ext1_castSucc {α : Type} {m : ℕ} (Q : Fin m → α) (v : α) (k : Fin m) :
    ext1 Q v k.castSucc = Q k := by
  simp [ext1]

theorem ext1_last {α : Type} {m : ℕ} (Q : Fin m → α) (v : α) :
    ext1 Q v (Fin.last m) = v := by
  simp [ext1]

theorem single_nonneg (i : Fin M) (a : ℝ) (ha : 0 ≤ a) : (0 : Fin M → ℝ) ≤ Pi.single i a := by
  intro x
  rw [Pi.single_apply]
  split_ifs <;> simp [ha]

theorem smul_single (c : ℝ) (i : Fin M) (a : ℝ) :
    c • (Pi.single i a : Fin M → ℝ) = Pi.single i (c * a) := by
  funext x
  simp only [Pi.smul_apply, Pi.single_apply]
  split_ifs <;> simp

theorem update_add (L : Fin M → ℝ) (i : Fin M) (a : ℝ) :
    update L i (L i + a) = L + Pi.single i a := by
  funext x
  by_cases hx : x = i
  · subst hx; simp
  · simp [hx, Pi.single_apply]

theorem loadVec_ext1 {m : ℕ} (Q : Fin m → Fin M → ℝ) (v : Fin M → ℝ) (σ' : Fin m → Fin M)
    (i : Fin M) :
    loadVec (ext1 Q v) (ext1 σ' i) = loadVec Q σ' + Pi.single i (v i) := by
  funext x
  simp only [loadVec, Finset.sum_filter, Fin.sum_univ_castSucc, ext1_castSucc, ext1_last,
    Pi.add_apply]
  rw [Pi.single_apply]
  by_cases hx : x = i
  · subst hx; simp
  · simp [hx, Ne.symm hx]

theorem loadVec_nonneg {N : ℕ} (Q : Fin N → Fin M → ℝ) (hQ : ∀ k i, 0 ≤ Q k i)
    (σ : Fin N → Fin M) : 0 ≤ loadVec Q σ := by
  intro x
  simp only [loadVec, Pi.zero_apply]
  exact Finset.sum_nonneg (fun j _ => hQ j x)

theorem prefix_congr {N N' : ℕ} (h : ℝ → ℝ) (p : Fin N → Fin M → ℝ) (p' : Fin N' → Fin M → ℝ) :
    ∀ m (hm : m ≤ N) (hm' : m ≤ N'),
      (∀ k (hk : k < m), p ⟨k, by omega⟩ = p' ⟨k, by omega⟩) →
      greedyLoadPrefix h p m = greedyLoadPrefix h p' m := by
  intro m
  induction m with
  | zero => intro _ _ _; rfl
  | succ m ih =>
    intro hm hm' hk
    have h1 : m < N := by omega
    have h2 : m < N' := by omega
    simp only [greedyLoadPrefix, dif_pos h1, dif_pos h2]
    rw [ih (by omega) (by omega) (fun k hk' => hk k (by omega)), hk m (by omega)]

theorem greedyLoad_ext1 {m : ℕ} (h : ℝ → ℝ) (Q : Fin m → Fin M → ℝ) (v : Fin M → ℝ) :
    greedyLoad h (ext1 Q v) = greedyStep h (greedyLoad h Q) v := by
  unfold greedyLoad
  simp only [greedyLoadPrefix, dif_pos (Nat.lt_succ_self m)]
  have e : greedyLoadPrefix h (ext1 Q v) m = greedyLoadPrefix h Q m :=
    prefix_congr h _ _ m (by omega) le_rfl (fun k hk => by simp [ext1, hk])
  have e2 : ext1 Q v ⟨m, Nat.lt_succ_self m⟩ = v := by simp [ext1]
  rw [e, e2]

/-- the machine chosen by greedy -/
noncomputable def pick [NeZero M] (h : ℝ → ℝ) (L q : Fin M → ℝ) : Fin M :=
  if hS : (greedyArgmin h L q).Nonempty then (greedyArgmin h L q).min' hS else 0

theorem step_add [NeZero M] (h : ℝ → ℝ) (L q : Fin M → ℝ) :
    greedyStep h L q = L + Pi.single (pick h L q) (q (pick h L q)) := by
  obtain ⟨m, -, hm⟩ := Finset.exists_min_image Finset.univ (greedyCost h L q)
    Finset.univ_nonempty
  have hS : (greedyArgmin h L q).Nonempty := by
    refine ⟨m, ?_⟩
    simp only [greedyArgmin, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i'
    exact hm i' (Finset.mem_univ _)
  rw [← update_add]
  unfold greedyStep pick
  rw [dif_pos hS, dif_pos hS]

theorem step_nonneg [NeZero M] (h : ℝ → ℝ) (L q : Fin M → ℝ) (hL : 0 ≤ L) (hq : 0 ≤ q) :
    0 ≤ greedyStep h L q := by
  rw [step_add]
  exact add_nonneg hL (single_nonneg _ _ (hq _))

end Basic

section PsiFacts
variable {M : ℕ} {Ψ : (Fin M → ℝ) → ℝ}

theorem Psi_zero (hΨ : IsMonotoneSymmetricNorm Ψ) : Ψ 0 = 0 := by
  have := hΨ.smul 0 (0 : Fin M → ℝ)
  simpa using this

theorem Psi_smul (hΨ : IsMonotoneSymmetricNorm Ψ) {a : ℝ} (ha : 0 ≤ a) (x : Fin M → ℝ) :
    Ψ (a • x) = a * Ψ x := by
  rw [hΨ.smul, abs_of_nonneg ha]

theorem Psi_single [NeZero M] (hΨ : IsMonotoneSymmetricNorm Ψ) (i : Fin M) {a : ℝ}
    (ha : 0 ≤ a) : Ψ (Pi.single i a) = a * phi Ψ 1 := by
  have e : (Pi.single i a : Fin M → ℝ) = a • (flatVec M 1 ∘ Equiv.swap (0 : Fin M) i) := by
    funext x
    have key : ((Equiv.swap (0 : Fin M) i) x).val < 1 ↔ x = i := by
      rw [Nat.lt_one_iff, Fin.val_eq_zero_iff, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
    simp only [Pi.smul_apply, comp_apply, flatVec, Pi.single_apply]
    by_cases hx : x = i
    · simp [hx]
    · have : ¬ ((Equiv.swap (0 : Fin M) i) x).val < 1 := fun h => hx (key.1 h)
      simp [hx, this]
  rw [e, Psi_smul hΨ ha, hΨ.perm]
  rfl

theorem phi_one_pos [NeZero M] (hΨ : IsMonotoneSymmetricNorm Ψ) : 0 < phi Ψ 1 := by
  refine lt_of_le_of_ne (hΨ.nonneg _) (fun h0 => ?_)
  have := hΨ.eq_zero _ h0.symm
  have h1 := congrFun this 0
  simp [flatVec] at h1

end PsiFacts

section Algo
variable {M : ℕ} [NeZero M]

/-- `T_M` -/
noncomputable def Tm (M : ℕ) : ℝ := (M : ℝ) * (1 + (harmonic M : ℝ))

/-- `Γ_M` -/
noncomputable def Gam (M : ℕ) : ℝ := (Real.log M + (harmonic M : ℝ)) / Real.log (3 / 2)

noncomputable def zeroPick (v : Fin M → ℝ) : Fin M :=
  if hz : ∃ i, v i = 0 then Classical.choose hz else 0

open Classical in
/-- one step of the doubling algorithm: state `(B, L)`, new job `v`; returns the new state and the
machine. -/
noncomputable def nextSt (Ψ : (Fin M → ℝ) → ℝ) (h : ℝ → ℝ) (s : ℝ × (Fin M → ℝ))
    (v : Fin M → ℝ) : (ℝ × (Fin M → ℝ)) × Fin M :=
  if ∃ i, v i = 0 then (s, zeroPick v)
  else if 0 < s.1 ∧ Phi h (greedyStep h s.2 ((1 / s.1) • v)) ≤ Tm M then
    ((s.1, greedyStep h s.2 ((1 / s.1) • v)), pick h s.2 ((1 / s.1) • v))
  else
    ((max (2 * s.1) (phi Ψ 1 * ⨅ i, v i),
      greedyStep h 0 ((1 / max (2 * s.1) (phi Ψ 1 * ⨅ i, v i)) • v)),
     pick h 0 ((1 / max (2 * s.1) (phi Ψ 1 * ⨅ i, v i)) • v))

noncomputable def stSeq (Ψ : (Fin M → ℝ) → ℝ) (h : ℝ → ℝ) (q : ℕ → Fin M → ℝ) :
    ℕ → ℝ × (Fin M → ℝ)
  | 0 => (0, 0)
  | n + 1 => (nextSt Ψ h (stSeq Ψ h q n) (q n)).1

noncomputable def mach (Ψ : (Fin M → ℝ) → ℝ) (h : ℝ → ℝ) (q : ℕ → Fin M → ℝ) (n : ℕ) :
    Fin M :=
  (nextSt Ψ h (stSeq Ψ h q n) (q n)).2

theorem stSeq_congr (Ψ : (Fin M → ℝ) → ℝ) (h : ℝ → ℝ) (q q' : ℕ → Fin M → ℝ) :
    ∀ n, (∀ k, k < n → q k = q' k) → stSeq Ψ h q n = stSeq Ψ h q' n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hk
    simp only [stSeq]
    rw [ih (fun k hk' => hk k (by omega)), hk n (by omega)]

theorem mach_congr (Ψ : (Fin M → ℝ) → ℝ) (h : ℝ → ℝ) (q q' : ℕ → Fin M → ℝ) (n : ℕ)
    (hk : ∀ k, k ≤ n → q k = q' k) : mach Ψ h q n = mach Ψ h q' n := by
  unfold mach
  rw [stSeq_congr Ψ h q q' n (fun k hk' => hk k (by omega)), hk n le_rfl]

/-- partial sums of the loads of an assignment `a` on `q` -/
noncomputable def psum (a : ℕ → Fin M) (q : ℕ → Fin M → ℝ) (n : ℕ) : Fin M → ℝ :=
  ∑ j ∈ Finset.range n, Pi.single (a j) (q j (a j))

theorem psum_succ (a : ℕ → Fin M) (q : ℕ → Fin M → ℝ) (n : ℕ) :
    psum a q (n + 1) = psum a q n + Pi.single (a n) (q n (a n)) := by
  unfold psum
  rw [Finset.sum_range_succ]

theorem psum_nonneg (a : ℕ → Fin M) (q : ℕ → Fin M → ℝ) (hq : ∀ j i, 0 ≤ q j i) (n : ℕ) :
    0 ≤ psum a q n := by
  unfold psum
  exact Finset.sum_nonneg (fun j _ => single_nonneg _ _ (hq _ _))

theorem psum_congr (a a' : ℕ → Fin M) (q q' : ℕ → Fin M → ℝ) (n : ℕ)
    (h : ∀ j, j < n → a j = a' j ∧ q j = q' j) : psum a q n = psum a' q' n := by
  unfold psum
  refine Finset.sum_congr rfl (fun j hj => ?_)
  obtain ⟨h1, h2⟩ := h j (Finset.mem_range.1 hj)
  rw [h1, h2]

end Algo

section Inv
variable {M : ℕ} [NeZero M] {Ψ : (Fin M → ℝ) → ℝ}

theorem Gam_nonneg (hM : 2 ≤ M) : 0 ≤ Gam M := by
  unfold Gam
  have h1 : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have h2 : 0 ≤ (harmonic M : ℝ) := by exact_mod_cast (harmonic_pos (by omega)).le
  have h3 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  positivity

/-- A phase with potential at most `T_M` has physical cost at most `Γ_M B`. -/
theorem phase_bound (hM : 2 ≤ M) (hΨ : IsMonotoneSymmetricNorm Ψ) (h : ℝ → ℝ)
    (hh : IsLoadTransform Ψ h) (B : ℝ) (L : Fin M → ℝ) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hΦ : 0 < B → Phi h L ≤ Tm M) : Ψ (B • L) ≤ Gam M * B := by
  rcases hB.eq_or_lt with h0 | hpos
  · subst h0
    simp [Psi_zero hΨ]
  · rw [Psi_smul hΨ hB, mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ hB
    have h2 := lemma_2_10 M hM Ψ hΨ h hh L hL
    have hΦ' := hΦ hpos
    have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
    have hc : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
    refine h2.trans ?_
    unfold Gam
    rw [one_div, inv_mul_eq_div]
    refine div_le_div_of_nonneg_right ?_ hc.le
    have : (Phi h L - M) / M ≤ (harmonic M : ℝ) := by
      rw [div_le_iff₀ hMpos]
      unfold Tm at hΦ'
      nlinarith
    linarith

structure Inv (Ψ : (Fin M → ℝ) → ℝ) (h : ℝ → ℝ) (σj : ℕ → Fin M) (pj : ℕ → Fin M → ℝ)
    (Lσ : Fin M → ℝ) (n : ℕ) (Pa : Fin M → ℝ) (s : ℝ × (Fin M → ℝ)) : Prop where
  hB : 0 ≤ s.1
  hL : 0 ≤ s.2
  hΦ : 0 < s.1 → Phi h s.2 ≤ Tm M
  hR : ∃ R, Pa = R + s.1 • s.2 ∧ Ψ R ≤ Gam M * s.1
  hO : s.1 ≤ 2 * Ψ Lσ
  hQ : 0 < s.1 → ∃ (m : ℕ) (Q : Fin m → Fin M → ℝ) (σ' : Fin m → Fin M),
    s.2 = greedyLoad h Q ∧ (∀ k i, 0 ≤ Q k i) ∧ s.1 • loadVec Q σ' ≤ psum σj pj n

/-- a single job at scale `B' ≥ σ_j`. -/
theorem single_job (hM : 2 ≤ M) (hΨ : IsMonotoneSymmetricNorm Ψ) (h : ℝ → ℝ)
    (hh : IsLoadTransform Ψ h) (v : Fin M → ℝ) (hv : ∀ i, 0 ≤ v i) (B' : ℝ) (hB' : 0 < B')
    (hle : phi Ψ 1 * (⨅ i, v i) ≤ B') :
    Phi h (greedyStep h 0 ((1 / B') • v)) ≤ Tm M := by
  obtain ⟨i0, hi0⟩ := exists_eq_ciInf_of_finite (f := v)
  let Q0 : Fin 0 → Fin M → ℝ := fun k => k.elim0
  have hQ0 : greedyLoad h Q0 = 0 := rfl
  have hnn : ∀ k i, 0 ≤ ext1 Q0 ((1 / B') • v) k i := by
    intro k i
    simp only [ext1]
    split_ifs with hk
    · omega
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) (hv i)
  have hlv : loadVec (ext1 Q0 ((1 / B') • v)) (ext1 (fun k : Fin 0 => k.elim0) i0) =
      Pi.single i0 ((1 / B') * v i0) := by
    rw [loadVec_ext1]
    have : loadVec Q0 (fun k : Fin 0 => k.elim0) = 0 := by
      funext x; simp [loadVec]
    rw [this, zero_add]; rfl
  have := (lemma_A_1 M hM Ψ hΨ h hh 1 (ext1 Q0 ((1 / B') • v)) hnn
    ⟨ext1 (fun k : Fin 0 => k.elim0) i0, by
      rw [hlv, Psi_single hΨ _ (by have := hv i0; positivity)]
      have e : 1 / B' * v i0 * phi Ψ 1 = (phi Ψ 1 * (⨅ i, v i)) / B' := by
        rw [← hi0]; field_simp
      rw [e, div_le_one hB']
      exact hle⟩).1
  rwa [greedyLoad_ext1, hQ0] at this


theorem single_le_Lσ (σj : ℕ → Fin M) (pj : ℕ → Fin M → ℝ) (Lσ : Fin M → ℝ)
    (hp : ∀ j i, 0 ≤ pj j i) (hSL : ∀ n, psum σj pj n ≤ Lσ) (n : ℕ) :
    Pi.single (σj n) (pj n (σj n)) ≤ Lσ := by
  refine le_trans ?_ (hSL (n + 1))
  rw [psum_succ]
  exact le_add_of_nonneg_left (psum_nonneg _ _ hp n)

theorem sig_le (hΨ : IsMonotoneSymmetricNorm Ψ) (σj : ℕ → Fin M) (pj : ℕ → Fin M → ℝ)
    (Lσ : Fin M → ℝ) (hp : ∀ j i, 0 ≤ pj j i) (hSL : ∀ n, psum σj pj n ≤ Lσ) (n : ℕ) :
    phi Ψ 1 * (⨅ i, pj n i) ≤ Ψ Lσ := by
  have h1 := hΨ.mono _ _ (single_nonneg (σj n) _ (hp n _)) (single_le_Lσ σj pj Lσ hp hSL n)
  rw [Psi_single hΨ _ (hp n _)] at h1
  refine le_trans ?_ h1
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (ciInf_le (Finite.bddBelow_range _) (σj n))
    (phi_one_pos hΨ).le

/-- Failure certificate: a failed threshold test certifies `B < Ψ(L_σ)`. -/
theorem cert (hM : 2 ≤ M) (hΨ : IsMonotoneSymmetricNorm Ψ) (h : ℝ → ℝ)
    (hh : IsLoadTransform Ψ h) (σj : ℕ → Fin M) (pj : ℕ → Fin M → ℝ) (Lσ : Fin M → ℝ)
    (hp : ∀ j i, 0 ≤ pj j i) (hSL : ∀ n, psum σj pj n ≤ Lσ) (n : ℕ)
    (B : ℝ) (hB : 0 < B) (L : Fin M → ℝ) (m : ℕ) (Q : Fin m → Fin M → ℝ)
    (σ' : Fin m → Fin M) (hL : L = greedyLoad h Q) (hQ0 : ∀ k i, 0 ≤ Q k i)
    (hlv : B • loadVec Q σ' ≤ psum σj pj n)
    (hfail : ¬ Phi h (greedyStep h L ((1 / B) • pj n)) ≤ Tm M) : B < Ψ Lσ := by
  by_contra hge
  have hge := not_lt.1 hge
  let Q' := ext1 Q ((1 / B) • pj n)
  have hQ' : ∀ k i, 0 ≤ Q' k i := by
    intro k i
    simp only [Q', ext1]
    split_ifs with hk
    · exact hQ0 _ _
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (by positivity) (hp n i)
  have hlv' : loadVec Q' (ext1 σ' (σj n)) =
      loadVec Q σ' + Pi.single (σj n) ((1 / B) * pj n (σj n)) := by
    rw [loadVec_ext1]; rfl
  have hle : B • loadVec Q' (ext1 σ' (σj n)) ≤ Lσ := by
    rw [hlv', smul_add, smul_single]
    have e : B * (1 / B * pj n (σj n)) = pj n (σj n) := by field_simp
    rw [e]
    refine le_trans ?_ (hSL (n + 1))
    rw [psum_succ]
    exact add_le_add hlv le_rfl
  have hle2 : loadVec Q' (ext1 σ' (σj n)) ≤ (1 / B) • Lσ := by
    intro i
    have := hle i
    simp only [Pi.smul_apply, smul_eq_mul] at this ⊢
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hB]
    linarith
  have hnn := loadVec_nonneg Q' hQ' (ext1 σ' (σj n))
  have hA := (lemma_A_1 M hM Ψ hΨ h hh (m + 1) Q' hQ'
    ⟨ext1 σ' (σj n), by
      refine le_trans (hΨ.mono _ _ hnn hle2) ?_
      rw [Psi_smul hΨ (by positivity)]
      rw [one_div, inv_mul_le_iff₀ hB]
      linarith⟩).1
  rw [greedyLoad_ext1, ← hL] at hA
  exact hfail hA

theorem inv_zero (hΨ : IsMonotoneSymmetricNorm Ψ) (hM : 2 ≤ M) (h : ℝ → ℝ)
    (σj : ℕ → Fin M) (pj : ℕ → Fin M → ℝ) (Lσ : Fin M → ℝ) :
    Inv Ψ h σj pj Lσ 0 0 (0, 0) := by
  refine ⟨le_rfl, le_rfl, fun h0 => absurd h0 (lt_irrefl _), ⟨0, ?_, ?_⟩, ?_, fun h0 => absurd h0 (lt_irrefl _)⟩
  · simp
  · simp [Psi_zero hΨ]
  · simp [hΨ.nonneg]


theorem ext1_nonneg {m : ℕ} (Q : Fin m → Fin M → ℝ) (v : Fin M → ℝ) (hQ : ∀ k i, 0 ≤ Q k i)
    (hv : ∀ i, 0 ≤ v i) : ∀ k i, 0 ≤ ext1 Q v k i := by
  intro k i
  simp only [ext1]
  split_ifs
  · exact hQ _ _
  · exact hv i

theorem scale_nonneg (B : ℝ) (hB : 0 < B) (v : Fin M → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ∀ i, 0 ≤ ((1 / B) • v) i := by
  intro i
  simp only [Pi.smul_apply, smul_eq_mul]
  exact mul_nonneg (by positivity) (hv i)

theorem inv_step (hM : 2 ≤ M) (hΨ : IsMonotoneSymmetricNorm Ψ) (h : ℝ → ℝ)
    (hh : IsLoadTransform Ψ h) (σj : ℕ → Fin M) (pj : ℕ → Fin M → ℝ) (Lσ : Fin M → ℝ)
    (hp : ∀ j i, 0 ≤ pj j i) (hSL : ∀ n, psum σj pj n ≤ Lσ) (n : ℕ) (Pa : Fin M → ℝ)
    (s : ℝ × (Fin M → ℝ)) (hI : Inv Ψ h σj pj Lσ n Pa s) :
    Inv Ψ h σj pj Lσ (n + 1)
      (Pa + Pi.single (nextSt Ψ h s (pj n)).2 (pj n (nextSt Ψ h s (pj n)).2))
      (nextSt Ψ h s (pj n)).1 := by
  obtain ⟨B, L⟩ := s
  have hS1 : psum σj pj n ≤ psum σj pj (n + 1) := by
    rw [psum_succ]
    exact le_add_of_nonneg_right (single_nonneg _ _ (hp _ _))
  obtain ⟨hB, hL, hΦ, ⟨R, hR1, hR2⟩, hO, hQ⟩ := hI
  by_cases hz : ∃ i, pj n i = 0
  · have e : nextSt Ψ h (B, L) (pj n) = ((B, L), zeroPick (pj n)) := by
      simp only [nextSt, if_pos hz]
    have hzp : pj n (zeroPick (pj n)) = 0 := by
      unfold zeroPick
      rw [dif_pos hz]
      exact Classical.choose_spec hz
    rw [e]
    show Inv Ψ h σj pj Lσ (n + 1)
      (Pa + Pi.single (zeroPick (pj n)) (pj n (zeroPick (pj n)))) (B, L)
    rw [hzp, Pi.single_zero, add_zero]
    refine ⟨hB, hL, hΦ, ⟨R, hR1, hR2⟩, hO, fun hB0 => ?_⟩
    obtain ⟨m, Q, σ', h1, h2, h3⟩ := hQ hB0
    exact ⟨m, Q, σ', h1, h2, h3.trans hS1⟩
  · by_cases hf : 0 < B ∧ Phi h (greedyStep h L ((1 / B) • pj n)) ≤ Tm M
    · have e : nextSt Ψ h (B, L) (pj n) =
          ((B, greedyStep h L ((1 / B) • pj n)), pick h L ((1 / B) • pj n)) := by
        simp only [nextSt, if_neg hz, if_pos hf]
      rw [e]
      obtain ⟨hBpos, hfit⟩ := hf
      have hv'nn := scale_nonneg B hBpos (pj n) (hp n)
      have hstep := step_add h L ((1 / B) • pj n)
      have hBv : B * ((1 / B) • pj n) (pick h L ((1 / B) • pj n)) =
          pj n (pick h L ((1 / B) • pj n)) := by
        simp only [Pi.smul_apply, smul_eq_mul]; field_simp
      show Inv Ψ h σj pj Lσ (n + 1)
        (Pa + Pi.single (pick h L ((1 / B) • pj n)) (pj n (pick h L ((1 / B) • pj n))))
        (B, greedyStep h L ((1 / B) • pj n))
      refine ⟨hB, step_nonneg h L _ hL hv'nn, fun _ => hfit, ⟨R, ?_, hR2⟩, hO, fun _ => ?_⟩
      · show Pa + _ = R + B • greedyStep h L ((1 / B) • pj n)
        rw [hstep, smul_add, smul_single, hBv, ← add_assoc, ← hR1]
      · obtain ⟨m, Q, σ', h1, h2, h3⟩ := hQ hBpos
        refine ⟨m + 1, ext1 Q ((1 / B) • pj n), ext1 σ' (σj n), ?_,
          ext1_nonneg Q _ h2 hv'nn, ?_⟩
        · show greedyStep h L _ = _
          rw [greedyLoad_ext1, ← h1]
        · show B • loadVec _ _ ≤ _
          rw [loadVec_ext1, smul_add, smul_single, psum_succ]
          have e2 : B * ((1 / B) • pj n) (σj n) = pj n (σj n) := by
            simp only [Pi.smul_apply, smul_eq_mul]; field_simp
          rw [e2]
          exact add_le_add h3 le_rfl
    · have e : nextSt Ψ h (B, L) (pj n) =
          ((max (2 * B) (phi Ψ 1 * ⨅ i, pj n i),
            greedyStep h 0 ((1 / max (2 * B) (phi Ψ 1 * ⨅ i, pj n i)) • pj n)),
           pick h 0 ((1 / max (2 * B) (phi Ψ 1 * ⨅ i, pj n i)) • pj n)) := by
        simp only [nextSt, if_neg hz, if_neg hf]
      rw [e]
      obtain ⟨B', hB'def⟩ : ∃ B', B' = max (2 * B) (phi Ψ 1 * ⨅ i, pj n i) := ⟨_, rfl⟩
      rw [← hB'def]
      have hz' : ∀ i, pj n i ≠ 0 := by
        intro i hi; exact hz ⟨i, hi⟩
      obtain ⟨i0, hi0⟩ := exists_eq_ciInf_of_finite (f := pj n)
      have hpos0 : 0 < pj n i0 := lt_of_le_of_ne (hp n i0) (Ne.symm (hz' i0))
      have hσpos : 0 < phi Ψ 1 * ⨅ i, pj n i := by
        rw [← hi0]; exact mul_pos (phi_one_pos hΨ) hpos0
      have hB'ge1 : 2 * B ≤ B' := by rw [hB'def]; exact le_max_left _ _
      have hB'ge2 : phi Ψ 1 * (⨅ i, pj n i) ≤ B' := by rw [hB'def]; exact le_max_right _ _
      have hB'pos : 0 < B' := lt_of_lt_of_le hσpos hB'ge2
      have hv'nn := scale_nonneg B' hB'pos (pj n) (hp n)
      have hstep := step_add h (0 : Fin M → ℝ) ((1 / B') • pj n)
      have hBv : B' * ((1 / B') • pj n) (pick h 0 ((1 / B') • pj n)) =
          pj n (pick h 0 ((1 / B') • pj n)) := by
        simp only [Pi.smul_apply, smul_eq_mul]; field_simp
      have hΦ' : 0 < B → Phi h L ≤ Tm M := hΦ
      have hbound := phase_bound hM hΨ h hh B L hB hL hΦ'
      have hsig := sig_le hΨ σj pj Lσ hp hSL n
      have hΨnn := hΨ.nonneg Lσ
      show Inv Ψ h σj pj Lσ (n + 1)
        (Pa + Pi.single (pick h 0 ((1 / B') • pj n)) (pj n (pick h 0 ((1 / B') • pj n))))
        (B', greedyStep h 0 ((1 / B') • pj n))
      refine ⟨hB'pos.le, step_nonneg h 0 _ le_rfl hv'nn,
        fun _ => single_job hM hΨ h hh (pj n) (hp n) B' hB'pos hB'ge2,
        ⟨R + B • L, ?_, ?_⟩, ?_, fun _ => ?_⟩
      · show Pa + _ = R + B • L + B' • greedyStep h 0 ((1 / B') • pj n)
        rw [hstep, zero_add, smul_single, hBv, hR1, add_assoc]
      · have hG := Gam_nonneg hM
        calc Ψ (R + B • L) ≤ Ψ R + Ψ (B • L) := hΨ.triangle _ _
          _ ≤ Gam M * B + Gam M * B := add_le_add hR2 hbound
          _ = Gam M * (2 * B) := by ring
          _ ≤ Gam M * B' := mul_le_mul_of_nonneg_left hB'ge1 hG
      · show B' ≤ 2 * Ψ Lσ
        rw [hB'def]
        refine max_le ?_ (by linarith)
        rcases (show (0:ℝ) ≤ B from hB).eq_or_lt with h0 | hBpos
        · rw [← h0]; linarith
        · have hfail : ¬ Phi h (greedyStep h L ((1 / B) • pj n)) ≤ Tm M :=
            fun hf' => hf ⟨hBpos, hf'⟩
          obtain ⟨m, Q, σ', h1, h2, h3⟩ := hQ hBpos
          have := cert hM hΨ h hh σj pj Lσ hp hSL n B hBpos L m Q σ' h1 h2 h3 hfail
          linarith
      · refine ⟨1, ext1 (fun k : Fin 0 => k.elim0) ((1 / B') • pj n),
          ext1 (fun k : Fin 0 => k.elim0) (σj n), ?_,
          ext1_nonneg _ _ (fun k => k.elim0) hv'nn, ?_⟩
        · show greedyStep h 0 _ = _
          rw [greedyLoad_ext1]
          rfl
        · show B' • loadVec _ _ ≤ _
          rw [loadVec_ext1, psum_succ]
          have e0 : loadVec (fun k : Fin 0 => (k.elim0 : Fin M → ℝ))
              (fun k : Fin 0 => k.elim0) = 0 := by
            funext x; simp [loadVec]
          rw [e0, zero_add, smul_single]
          have e2 : B' * ((1 / B') • pj n) (σj n) = pj n (σj n) := by
            simp only [Pi.smul_apply, smul_eq_mul]; field_simp
          rw [e2]
          exact le_add_of_nonneg_left (psum_nonneg _ _ hp n)

end Inv

section Final
variable {M : ℕ} [NeZero M]

/-- extend a function on `Fin N` to `ℕ`. -/
def extN {α : Type} {N : ℕ} (f : Fin N → α) (d : α) : ℕ → α :=
  fun k => if hk : k < N then f ⟨k, hk⟩ else d

theorem loadVec_eq_psum {N : ℕ} (p : Fin N → Fin M → ℝ) (σ : Fin N → Fin M) (d : Fin M) :
    loadVec p σ = psum (extN σ d) (extN p 0) N := by
  funext x
  simp only [loadVec, psum, Finset.sum_apply, Finset.sum_filter, Pi.single_apply]
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [extN, dif_pos j.isLt]
  by_cases hx : σ j = x
  · subst hx; simp
  · simp [hx, Ne.symm hx]

theorem four_gam_le (hM : 2 ≤ M) : 4 * Gam M ≤ 20 * Real.log (2 * M) := by
  have hc : (2 : ℝ) / 5 ≤ Real.log (3 / 2) := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    by_contra hlt
    have hlt := not_le.1 hlt
    have h5 : ((3 : ℝ) / 2) ^ 5 < Real.exp (2 / 5) ^ 5 :=
      pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at h5
    have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    have : Real.exp 2 < 7.4 := by
      rw [he]; nlinarith
    norm_num at h5
    linarith
  have hH := harmonic_le_one_add_log M
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hl : 0 ≤ Real.log M := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M))
  have h2 := Real.log_two_gt_d9
  have hlog : Real.log (2 * M) = Real.log 2 + Real.log M :=
    Real.log_mul (by norm_num) hMpos.ne'
  unfold Gam
  have hcpos : 0 < Real.log (3 / 2) := by linarith
  have : (Real.log M + (harmonic M : ℝ)) / Real.log (3 / 2) ≤
      (2 * Real.log M + 1) / (2 / 5) := by
    calc _ ≤ (2 * Real.log M + 1) / Real.log (3 / 2) :=
          div_le_div_of_nonneg_right (by linarith) hcpos.le
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by norm_num) hc
  rw [hlog]
  have e : (2 * Real.log M + 1) / (2 / 5) = 5 * Real.log M + 5 / 2 := by ring
  rw [e] at this
  linarith

theorem main (hM : 2 ≤ M) (Ψ : (Fin M → ℝ) → ℝ) (hΨ : IsMonotoneSymmetricNorm Ψ)
    (h : ℝ → ℝ) (hh : IsLoadTransform Ψ h) (N : ℕ) (p : Fin N → Fin M → ℝ)
    (hp : ∀ j i, 0 ≤ p j i) (σ : Fin N → Fin M) :
    Ψ (loadVec p (runAssign (fun n pre => mach Ψ h (extN pre 0) n) p)) ≤
      (4 * Gam M) * Ψ (loadVec p σ) := by
  let pj : ℕ → Fin M → ℝ := extN p 0
  let σj : ℕ → Fin M := extN σ 0
  let Lσ : Fin M → ℝ := loadVec p σ
  have hpj : ∀ j i, 0 ≤ pj j i := by
    intro j i
    simp only [pj, extN]
    split_ifs
    · exact hp _ _
    · exact le_rfl
  have hLσ : Lσ = psum σj pj N := loadVec_eq_psum p σ 0
  have hSL : ∀ n, psum σj pj n ≤ Lσ := by
    intro n
    rw [hLσ]
    rcases le_total n N with hn | hn
    · unfold psum
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
        (fun j _ _ => single_nonneg _ _ (hpj _ _))
    · have : ∀ k, N ≤ k → psum σj pj k = psum σj pj N := by
        intro k hk
        induction k, hk using Nat.le_induction with
        | base => rfl
        | succ k hk ih =>
          rw [psum_succ, ih]
          have : pj k = 0 := by
            funext i
            simp [pj, extN, show ¬ k < N by omega]
          rw [this]
          simp
      rw [this n hn]
  have hrun : ∀ j : Fin N, runAssign (fun n pre => mach Ψ h (extN pre 0) n) p j =
      mach Ψ h pj j.val := by
    intro j
    unfold runAssign
    apply mach_congr
    intro k hk
    have hkN : k < N := lt_of_le_of_lt hk j.isLt
    simp only [pj, extN, dif_pos hkN, dif_pos (Nat.lt_succ_of_le hk)]
    rfl
  have hA : loadVec p (runAssign (fun n pre => mach Ψ h (extN pre 0) n) p) =
      psum (mach Ψ h pj) pj N := by
    rw [loadVec_eq_psum p _ 0]
    refine psum_congr _ _ _ _ N (fun j hj => ⟨?_, rfl⟩)
    simp only [extN, dif_pos hj]
    exact hrun ⟨j, hj⟩
  have hInv : ∀ n, Inv Ψ h σj pj Lσ n (psum (mach Ψ h pj) pj n) (stSeq Ψ h pj n) := by
    intro n
    induction n with
    | zero =>
      have := inv_zero hΨ hM h σj pj Lσ
      simpa [psum, stSeq] using this
    | succ n ih =>
      have := inv_step hM hΨ h hh σj pj Lσ hpj hSL n _ _ ih
      rw [psum_succ]
      exact this
  obtain ⟨hB, hL, hΦ, ⟨R, hR1, hR2⟩, hO, -⟩ := hInv N
  rw [hA, hR1]
  have hbound := phase_bound hM hΨ h hh _ _ hB hL hΦ
  have hG := Gam_nonneg hM
  calc Ψ (R + (stSeq Ψ h pj N).1 • (stSeq Ψ h pj N).2)
      ≤ Ψ R + Ψ ((stSeq Ψ h pj N).1 • (stSeq Ψ h pj N).2) := hΨ.triangle _ _
    _ ≤ Gam M * (stSeq Ψ h pj N).1 + Gam M * (stSeq Ψ h pj N).1 := add_le_add hR2 hbound
    _ = Gam M * (2 * (stSeq Ψ h pj N).1) := by ring
    _ ≤ Gam M * (2 * (2 * Ψ Lσ)) := by gcongr
    _ = 4 * Gam M * Ψ (loadVec p σ) := by ring

end Final

end SymNormLoad.Dev.Thm21

namespace SymNormLoad

/-- **Theorem 2.1.** (statement copied verbatim) -/
theorem chk_theorem_2_1 (M : ℕ) (hM : 2 ≤ M) (Ψ : (Fin M → ℝ) → ℝ)
    (hΨ : IsMonotoneSymmetricNorm Ψ) :
    ∃ A : OnlineAlgorithm M, IsCompetitive Ψ A (20 * Real.log (2 * M)) := by
  haveI : NeZero M := ⟨by omega⟩
  obtain ⟨h, hh⟩ := (eq_2_2 M hM Ψ hΨ).1
  refine ⟨fun n pre => Dev.Thm21.mach Ψ h (Dev.Thm21.extN pre 0) n, ?_⟩
  intro N p hp σ
  refine le_trans (Dev.Thm21.main hM Ψ hΨ h hh N p hp σ) ?_
  exact mul_le_mul_of_nonneg_right (Dev.Thm21.four_gam_le hM) (hΨ.nonneg _)

end SymNormLoad

end

theorem solution : type_of% @SymNormLoad.chk_theorem_2_1 := @SymNormLoad.chk_theorem_2_1
