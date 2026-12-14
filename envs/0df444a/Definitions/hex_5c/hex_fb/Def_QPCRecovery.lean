-- Prove2me | Definitions.hex_5c.hex_fb.Def_QPCRecovery
-- name    : QPCRecovery
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T16:43:05.086226+00:00
-- url     : https://prove2.me/theorems/5cfb6e32-db9d-5418-9d6f-7009fb1d6514
-- title:
--   Recovering a finite strategy from a score witness
-- statement:
--   The memory indices support two families of approximate measurements. Filtering, normalization and a bound on the loss in the score recover a strategy in the same local dimension.
-- source:
--   Jinzhao Wang, Undecidability of positive quantum capacity, manuscript, Theorem 1 (p. 1), Corollary 5 (p. 10) and Theorem 6 (p. 11). Supporting Lean modules include Positivity.Locality, Positivity.FilterEffects, Positivity.GameNormalize, Positivity.GameBornBound, Positivity.GameQuestion.

import Definitions.hex_ba.hex_81.Def_QPCPencil
import Definitions.hex_21.hex_72.Def_QPCScore
import Definitions.hex_24.hex_f1.Def_QPCCompile
import Definitions.hex_ec.hex_a9.Def_QPCGames
import Definitions.hex_50.hex_0b.Def_QPCCycles
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus

/- Positivity.Locality -/
section
/-!
# Locality with two different memory states

Taking odds cancels the column weight in a left action and the row
weight in a right action. No simultaneous diagonalization of the two
endpoint marginals is needed.
-/

noncomputable section
namespace CapacityPositivity.Coordinates

open Matrix FilterVector
open scoped ComplexOrder MatrixOrder Kronecker

variable {I L : Type} [Fintype I] [DecidableEq L] (C : Coordinates I L) {s : ℝ}

theorem row_odds (hs : s ∈ Set.Ioo (0:ℝ) 1) (a b : L) :
    C.h s (a,b) / (1 - C.h s (a,b)) = (1-s) / (s * C.col.x b) * C.row.x a := by
  change C.h s (a,b) / C.j s (a,b) = _
  rw [C.j_eq hs, h, div_div_div_cancel_right₀ (C.den_pos hs (a,b)).ne']
  ring

theorem col_odds (hs : s ∈ Set.Ioo (0:ℝ) 1) (a b : L) :
    C.j s (a,b) / (1 - C.j s (a,b)) = s / ((1-s) * C.row.x a) * C.col.x b := by
  have hj : 1 - C.j s (a,b) = C.h s (a,b) := sub_sub_cancel _ _
  rw [hj, C.j_eq hs, h, div_div_div_cancel_right₀ (C.den_pos hs (a,b)).ne']
  ring

theorem row_avg (hs : s ∈ Set.Ioo (0:ℝ) 1) (X : Matrix L L ℂ) :
    avg (C.h s) (X ⊗ₖ (1 : Matrix L L ℂ)) =
    localFilter C.row.x X ⊗ₖ (1 : Matrix L L ℂ) := by
  ext ⟨a,b⟩ ⟨u,w⟩ : 1
  by_cases hb : b = w
  · subst w
    have hp := div_pos (sub_pos.mpr hs.2) (mul_pos hs.1 (C.col.pos b))
    simp only [avg, localFilter, hadamard_apply, filterMatrix, of_apply, kronecker_apply,
      one_apply_eq, mul_one, C.row_odds hs, filterKernel_mul _ _ hp]
  · simp [avg, localFilter, hadamard_apply, one_apply, hb]

theorem col_avg (hs : s ∈ Set.Ioo (0:ℝ) 1) (X : Matrix L L ℂ) :
    avg (C.j s) ((1 : Matrix L L ℂ) ⊗ₖ Xᵀ) =
    (1 : Matrix L L ℂ) ⊗ₖ (localFilter C.col.x X)ᵀ := by
  ext ⟨a,b⟩ ⟨u,w⟩ : 1
  by_cases ha : a = u
  · subst u
    have hp := div_pos hs.1 (mul_pos (sub_pos.mpr hs.2) (C.row.pos a))
    simp only [avg, localFilter, hadamard_apply, filterMatrix, of_apply, kronecker_apply,
      transpose_apply, one_apply_eq, one_mul, C.col_odds hs, filterKernel_mul _ _ hp,
      filterKernel_comm (C.col.x w) (C.col.x b)]
  · simp [avg, localFilter, hadamard_apply, one_apply, ha]

variable [Fintype L]

theorem row_effects : (∀ i, (C.row.effect i ⊗ₖ (1 : Matrix L L ℂ)).PosSemidef) ∧
    ∑ i, C.row.effect i ⊗ₖ (1 : Matrix L L ℂ) = 1 := by
  refine ⟨fun i => (C.row.effect_psd i).kronecker PosSemidef.one, ?_⟩
  conv => rhs; rw [← one_kronecker_one (m := L) (n := L)]
  ext ⟨a,b⟩ ⟨u,w⟩ : 1
  rw [Matrix.sum_apply]
  simp only [kronecker_apply, ← Finset.sum_mul, ← Matrix.sum_apply, C.row.sum_effect]

theorem col_effects : (∀ i, ((1 : Matrix L L ℂ) ⊗ₖ (C.col.effect i)ᵀ).PosSemidef) ∧
    ∑ i, (1 : Matrix L L ℂ) ⊗ₖ (C.col.effect i)ᵀ = 1 := by
  refine ⟨fun i => PosSemidef.one.kronecker (C.col.effect_psd i).transpose, ?_⟩
  conv => rhs; rw [← one_kronecker_one (m := L) (n := L)]
  ext ⟨a,b⟩ ⟨u,w⟩ : 1
  rw [Matrix.sum_apply]
  simp only [kronecker_apply, transpose_apply, ← Finset.mul_sum,
    ← Matrix.sum_apply, C.col.sum_effect, one_apply, eq_comm]

end CapacityPositivity.Coordinates
end
end

/- Positivity.FilterEffects -/
section
/-!
# Local effects for the two orientations of the score

The positive contractions on the memory registers come from the
averaged marginal effects. The question penalty controls the failure
of their scaled sums to act as the identity on the weighted vector.
-/

noncomputable section
namespace CapacityPositivity.GameEncoding.Table

open FilterVector
open scoped Matrix ComplexOrder MatrixOrder Kronecker

variable {I : Type} [Fintype I] {d : ℕ}

theorem member_le_one {L : Type} [Fintype L] [DecidableEq L] {M : I → Matrix L L ℂ}
    (h : (∀ i, (M i).PosSemidef) ∧ ∑ i, M i = 1) (i : I) : M i ≤ 1 :=
  (Finset.single_le_sum (fun j _ => (h.1 j).nonneg) (Finset.mem_univ i)).trans_eq h.2

variable (t : Table) (x : t.Letters I) (C : Coordinates I (Fin d))

def leftFamily : t.Effects d :=
  fun q a => t.scale • localFilter C.row.x (C.row.effect (x q a))

def rightFamily : t.Effects d :=
  fun q a => t.scale • (localFilter C.col.x (C.col.effect (x q a)))ᵀ

theorem leftFamily_nonneg (q a) : 0 ≤ t.leftFamily x C q a :=
  ((C.row.filtered.1 _).smul t.scale_nonneg).nonneg

theorem rightFamily_nonneg (q a) : 0 ≤ t.rightFamily x C q a :=
  ((C.col.filtered.1 _).transpose.smul t.scale_nonneg).nonneg

private theorem scaled_sum {M : Fin t.answers → Mat d ℂ} (h : ∀ a, M a ≤ 1) :
    (∑ a, t.scale • M a) ≤ (t.size : ℝ) • (1 : Mat d ℂ) := by
  calc
    _ ≤ ∑ _ : Fin t.answers, t.scale • (1 : Mat d ℂ) := by
      apply Finset.sum_le_sum
      intro a _
      rw [Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp (h a)).smul t.scale_nonneg
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
        smul_smul, mul_comm, t.scale_card]

theorem leftFamily_sum (q) :
    (∑ a, t.leftFamily x C q a) ≤ (t.size : ℝ) • (1 : Mat d ℂ) :=
  t.scaled_sum (fun a => member_le_one C.row.filtered (x q a))

theorem rightFamily_sum (q) :
    (∑ a, t.rightFamily x C q a) ≤ (t.size : ℝ) • (1 : Mat d ℂ) := by
  unfold rightFamily
  apply t.scaled_sum
  intro a
  rw [Matrix.le_iff, ← Matrix.transpose_one, ← Matrix.transpose_sub]
  exact (Matrix.le_iff.mp (member_le_one C.col.filtered (x q a))).transpose

variable {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) (v : StateVec d)

include hs in
theorem row_sum_eq (q) :
    onRow (∑ a, t.leftFamily x C q a) =
      t.scale • (∑ a, avg (C.h s) (onRow (C.row.effect (x q a)))) := by
  simp only [leftFamily, onRow, C.row_avg hs, ← Finset.smul_sum, Matrix.smul_kronecker]
  congr 1
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Finset.sum_mul]

include hs in
theorem col_sum_eq (q) :
    onCol (∑ a, t.rightFamily x C q a) =
      t.scale • (∑ a, avg (C.j s) (onCol (C.col.effect (x q a))ᵀ)) := by
  simp only [rightFamily, onCol, C.col_avg hs, ← Finset.smul_sum, Matrix.kronecker_smul]
  congr 1
  ext ⟨i,j⟩ ⟨k,l⟩ : 1
  simp only [Matrix.sum_apply, Matrix.kronecker_apply, Finset.mul_sum]

def Small (s : ℝ) (v : StateVec d) : Prop :=
  t.penalty x (C.h s) (C.j s) (C.A s) (C.B s) v ≤ t.eta ^ 2 * length v ^ 2

theorem xi_le (hp : t.Small x C s v) (q a) :
    length (Xi (C.h s) (C.A s (x q a)) t.degree *ᵥ v) ≤ t.eta * length v ∧
    length (Xi (C.j s) (C.B s (x q a)) t.degree *ᵥ v) ≤ t.eta * length v := by
  have h := (t.letterError_le x (C.h s) (C.j s) (C.A s) (C.B s) v q a).trans hp
  unfold letterError at h
  have hn := mul_nonneg t.eta_pos.le (length_nonneg v)
  constructor
  · apply le_of_sq_le_sq _ hn
    rw [mul_pow]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans h
  · apply le_of_sq_le_sq _ hn
    rw [mul_pow]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans h

include hs in
theorem leftFamily_question (hp : t.Small x C s v) (q) :
    length (onRow (∑ a, t.leftFamily x C q a) *ᵥ psi (C.h s) v - psi (C.h s) v) ≤
      5 * t.size * t.eta * length v := by
  rw [t.row_sum_eq x C hs]
  refine question (fun i => (C.h_mem hs i).1) (fun i => (C.h_mem hs i).2)
    (fun a => onRow (C.row.effect (x q a)))
    (fun a => (C.row_effects.1 _).nonneg) (fun a => member_le_one C.row_effects _)
    t.scale_nonneg t.scale_card t.size_ge t.degree_eta v ?_ ?_
  · intro a
    simpa only [onRow, C.A_eq hs] using (t.xi_le x C v hp q a).1
  · have h := (t.questionError_le x (C.h s) (C.j s) (C.A s) (C.B s) v q).trans hp
    simp only [questionError, C.A_eq hs] at h
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)).trans h

include hs in
theorem rightFamily_question (hp : t.Small x C s v) (q) :
    length (onCol (∑ a, t.rightFamily x C q a) *ᵥ psi (C.h s) v - psi (C.h s) v) ≤
      5 * t.size * t.eta * length v := by
  have he : psi (C.j s) v = psi (C.h s) v := psi_flip _ _
  rw [t.col_sum_eq x C hs, ← he]
  refine question (fun i => (C.j_mem hs i).1) (fun i => (C.j_mem hs i).2)
    (fun a => onCol (C.col.effect (x q a))ᵀ)
    (fun a => (C.col_effects.1 _).nonneg) (fun a => member_le_one C.col_effects _)
    t.scale_nonneg t.scale_card t.size_ge t.degree_eta v ?_ ?_
  · intro a
    simpa only [onCol, C.B_eq hs] using (t.xi_le x C v hp q a).2
  · have h := (t.questionError_le x (C.h s) (C.j s) (C.A s) (C.B s) v q).trans hp
    simp only [questionError, C.B_eq hs] at h
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)).trans h

end CapacityPositivity.GameEncoding.Table
end
end

/- Positivity.GameNormalize -/
section
/-!
# Normalizing local effects, including singular sums

The inverse on the support of the square root maps the original effects to
a measurement on that support. Add the kernel projection to one answer.
Conjugation by the square root then recovers every original effect.
-/

noncomputable section
namespace CapacityPositivity.GameEncoding

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {d : ℕ}

private theorem partial_inverse {S : Mat d ℂ} (hs : S.IsHermitian) :
    ∃ T : Mat d ℂ, Tᴴ = T ∧ T * S = S * T ∧ S * T * S = S := by
  let f : ℝ → ℝ := fun x => x⁻¹
  have cont (g : ℝ → ℝ) : ContinuousOn g (spectrum ℝ S) := by
    rw [continuousOn_iff_continuous_domRestrict]
    fun_prop
  have hi := cfc_id ℝ S hs.isSelfAdjoint
  refine ⟨cfc f S,?_,?_,?_⟩
  · change star (cfc f S) = _
    rw [← cfc_star]
    simp only [star_trivial]
  · have h : cfc f S * cfc (id : ℝ → ℝ) S = cfc (id : ℝ → ℝ) S * cfc f S := by
      rw [← cfc_mul _ _ _ (cont _) (cont _), ← cfc_mul _ _ _ (cont _) (cont _)]
      exact cfc_congr fun _ _ => mul_comm _ _
    rwa [hi] at h
  · have h : cfc (id : ℝ → ℝ) S * cfc f S * cfc (id : ℝ → ℝ) S = cfc (id : ℝ → ℝ) S := by
      rw [← cfc_mul _ _ _ (cont _) (cont _), ← cfc_mul _ _ _ (cont _) (cont _)]
      apply cfc_congr
      intro x _
      by_cases hx : x = 0 <;> simp [f,hx]
    rwa [hi] at h

private theorem supported {E C R : Mat d ℂ} (he : 0 ≤ E) (hle : E ≤ C) (hr : C * R = 0) :
    E * R = 0 := by
  have he' := (Matrix.nonneg_iff_posSemidef.mp he).conjTranspose_mul_mul_same R
  have hle' := ((Matrix.nonneg_iff_posSemidef.mp
    (sub_nonneg.mpr hle)).conjTranspose_mul_mul_same R).nonneg
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc _ C, hr, Matrix.mul_zero] at hle'
  have hz := le_antisymm (sub_nonneg.mp hle') he'.nonneg
  obtain ⟨B,rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp he
  have hB : B * R = 0 := Matrix.conjTranspose_mul_self_eq_zero.mp (by
    simpa only [Matrix.conjTranspose_mul, Matrix.star_eq_conjTranspose, Matrix.mul_assoc] using hz)
  rw [Matrix.mul_assoc, hB, Matrix.mul_zero]

theorem normalize_effects {A : Type} [Fintype A] (a₀ : A) (E : A → Mat d ℂ)
    (he : ∀ a, 0 ≤ E a) :
    ∃ M : A → Mat d ℂ, (∀ a, 0 ≤ M a) ∧ (∑ a, M a = 1) ∧
      ∀ a, CFC.sqrt (∑ i, E i) * M a * CFC.sqrt (∑ i, E i) = E a := by
  classical
  let C := ∑ i, E i
  let S := CFC.sqrt C
  have hc : 0 ≤ C := Finset.sum_nonneg fun i _ => he i
  have hs : S.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg C)).isHermitian
  have hsq : S * S = C := CFC.sqrt_mul_sqrt_self _ hc
  obtain ⟨T,ht,hcomm,hsts⟩ := partial_inverse hs
  let P := S * T
  have hp : Pᴴ = P := by rw [show P = S * T from rfl, conjTranspose_mul, ht, hs.eq, hcomm]
  have hps : P * S = S := hsts
  have hsp : S * P = S := by change S * (S * T) = _; rw [← hcomm, ← Matrix.mul_assoc, hsts]
  have hpp : P * P = P := by change P * (S * T) = _; rw [← Matrix.mul_assoc, hps]
  have hr : C * (1 - P) = 0 := by
    rw [← hsq, Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, hsp, sub_self, Matrix.mul_zero]
  have hk : 0 ≤ 1 - P := by
    have h := (Matrix.posSemidef_conjTranspose_mul_self (1 - P)).nonneg
    simpa only [conjTranspose_sub, conjTranspose_one, hp, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, hpp, sub_self, sub_zero] using h
  refine ⟨fun a => T * E a * T + if a = a₀ then 1 - P else 0, ?_, ?_, ?_⟩
  · intro a
    apply add_nonneg
    · simpa only [ht] using
        ((Matrix.nonneg_iff_posSemidef.mp (he a)).conjTranspose_mul_mul_same T).nonneg
    · split
      · exact hk
      · exact le_rfl
  · rw [Finset.sum_add_distrib, ← Matrix.sum_mul, ← Matrix.mul_sum]
    have htc : T * C * T = P := by
      rw [← hsq, ← Matrix.mul_assoc, hcomm, hsts]
    simp [show ∑ i, E i = C from rfl, htc]
  · intro a
    have ha : E a ≤ C := Finset.single_le_sum (fun i _ => he i) (Finset.mem_univ a)
    have hap : E a * P = E a := by
      have h := supported (he a) ha hr
      rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero] at h
      exact h.symm
    have hpa : P * E a = E a := by
      simpa only [conjTranspose_mul, hp, (Matrix.nonneg_iff_posSemidef.mp (he a)).isHermitian.eq]
        using congrArg Matrix.conjTranspose hap
    have hkill : S * (if a = a₀ then 1 - P else 0) = 0 := by
      split
      · rw [Matrix.mul_sub, Matrix.mul_one, hsp, sub_self]
      · exact Matrix.mul_zero _
    change S * _ * S = E a
    rw [Matrix.mul_add, hkill, add_zero, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    change P * E a * T * S = E a
    rw [hpa, Matrix.mul_assoc, hcomm]
    exact hap

end CapacityPositivity.GameEncoding
end
end

/- Positivity.GameBornBound -/
section
/-!
# Stability of joint acceptance probabilities

For positive local square roots, the change in a vector is bounded by the
change under their squares. This avoids dividing by small eigenvalues.
-/

noncomputable section
namespace CapacityPositivity.FilterVector

open Matrix
open scoped ComplexOrder MatrixOrder

variable {ι : Type} [Fintype ι]

theorem positive_pair {M : Matrix ι ι ℂ} (hM : 0 ≤ M) (v : ι → ℂ) :
    0 ≤ pair v (M *ᵥ v) :=
  (Complex.le_def.mp ((Matrix.nonneg_iff_posSemidef.mp hM).dotProduct_mulVec_nonneg v)).1

theorem pair_mono {M N : Matrix ι ι ℂ} (h : M ≤ N) (v : ι → ℂ) :
    pair v (M *ᵥ v) ≤ pair v (N *ᵥ v) := by
  have h' := positive_pair (sub_nonneg.mpr h) v
  rwa [Matrix.sub_mulVec, pair_sub_right, sub_nonneg] at h'

theorem root_displacement {S : Matrix ι ι ℂ} (hs : 0 ≤ S) (ψ : ι → ℂ) :
    length (S *ᵥ ψ - ψ) ≤ length ((S * S) *ᵥ ψ - ψ) := by
  let y := S *ᵥ ψ - ψ
  have h : S *ᵥ y = ((S * S) *ᵥ ψ - ψ) - y := by
    unfold y
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    abel
  have hp := positive_pair hs y
  rw [h, pair_sub_right, pair_self, sub_nonneg] at hp
  have hh := hp.trans ((le_abs_self _).trans (pair_bound _ _))
  by_cases hz : length y = 0
  · exact hz.trans_le (length_nonneg _)
  · rw [pow_two] at hh
    exact le_of_mul_le_mul_left hh (lt_of_le_of_ne (length_nonneg _) (Ne.symm hz))

variable [DecidableEq ι]

theorem root_scale {S : Matrix ι ι ℂ} {m : ℝ} (hs : 0 ≤ S) (hm : 1 ≤ m)
    (hb : S * S ≤ m • (1 : Matrix ι ι ℂ)) (ψ : ι → ℂ) :
    length (S *ᵥ ψ) ≤ m * length ψ := by
  have hm' : 0 ≤ m := zero_le_one.trans hm
  apply (sq_le_sq₀ (length_nonneg _) (mul_nonneg hm' (length_nonneg _))).mp
  rw [← pair_self, pair_move (Matrix.nonneg_iff_posSemidef.mp hs).isHermitian,
    Matrix.mulVec_mulVec]
  refine (pair_mono hb ψ).trans ?_
  have smul (x : ι → ℂ) : pair x (m • x) = m * pair x x := by
    rw [pair, dotProduct_smul, Complex.smul_re, smul_eq_mul]
    rfl
  rw [Matrix.smul_mulVec, Matrix.one_mulVec, smul, pair_self, mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith : m ≤ m ^ 2) (sq_nonneg _)

theorem joint_displacement {S T : Matrix ι ι ℂ} {m η v : ℝ} {ψ : ι → ℂ}
    (hs : 0 ≤ S) (ht : 0 ≤ T) (hm : 1 ≤ m) (hη : 0 ≤ η) (hv : 0 ≤ v)
    (hb : S * S ≤ m • (1 : Matrix ι ι ℂ))
    (hl : length ((S * S) *ᵥ ψ - ψ) ≤ 5 * m * η * v)
    (hr : length ((T * T) *ᵥ ψ - ψ) ≤ 5 * m * η * v) :
    length ((S * T) *ᵥ ψ - ψ) ≤ 10 * m ^ 2 * η * v := by
  have hm' : 0 ≤ m := zero_le_one.trans hm
  rw [← Matrix.mulVec_mulVec]
  refine (length_sub_le _ (S *ᵥ ψ) _).trans ?_
  rw [← Matrix.mulVec_sub]
  refine (add_le_add ((root_scale hs hm hb _).trans
    (mul_le_mul_of_nonneg_left ((root_displacement ht ψ).trans hr) hm'))
    ((root_displacement hs ψ).trans hl)).trans ?_
  have h := mul_le_mul_of_nonneg_right hm (show 0 ≤ 5 * m * η * v by positivity)
  linarith only [h]

theorem acceptance_change {M : Matrix ι ι ℂ} (hM : 0 ≤ M) (hM' : M ≤ 1)
    (φ ψ : ι → ℂ) :
    pair φ (M *ᵥ φ) - pair ψ (M *ᵥ ψ) ≤ length (φ - ψ) * (length φ + length ψ) := by
  have hl := (le_abs_self _).trans ((pair_bound (φ - ψ) (M *ᵥ φ)).trans
    (mul_le_mul_of_nonneg_left (effect_le hM hM' φ) (length_nonneg _)))
  have hr := (le_abs_self _).trans ((pair_bound ψ (M *ᵥ (φ - ψ))).trans
    (mul_le_mul_of_nonneg_left (effect_le hM hM' _) (length_nonneg _)))
  rw [pair_sub_left] at hl
  rw [Matrix.mulVec_sub, pair_sub_right] at hr
  linarith only [hl,hr]

theorem acceptance_bound {M : Matrix ι ι ℂ} (hM : 0 ≤ M) (hM' : M ≤ 1)
    {φ ψ : ι → ℂ} {m η v : ℝ} (hv : 0 ≤ v) (hψ : length ψ ≤ v / 2)
    (hsize : m ^ 2 * η = 1 / 100000)
    (hφ : length (φ - ψ) ≤ 10 * m ^ 2 * η * v) :
    pair φ (M *ᵥ φ) ≤ pair ψ (M *ᵥ ψ) + 11 * m ^ 2 * η * v ^ 2 := by
  have hlen : length φ ≤ length (φ - ψ) + length ψ := by
    simpa using length_add (φ - ψ) ψ
  have hsum : length φ + length ψ ≤ 11 / 10 * v := by
    rw [mul_assoc 10, hsize] at hφ
    linarith
  rw [add_comm, ← sub_le_iff_le_add]
  refine (acceptance_change hM hM' φ ψ).trans ?_
  refine (mul_le_mul hφ hsum (add_nonneg (length_nonneg _) (length_nonneg _))
    ((length_nonneg _).trans hφ)).trans_eq ?_
  ring

end CapacityPositivity.FilterVector
end
end

/- Positivity.GameQuestion -/
section
/-!
# Measurement normalization costs at most 11 m² η per question pair

The conjugating operators act on different factors. Thus every accepted
term uses the same transformed vector and the error can be charged once
per question pair, irrespective of the number of accepted answers.
-/

noncomputable section
namespace CapacityPositivity.GameEncoding

open Matrix FilterVector
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

variable {d : ℕ} {A B : Type} [Fintype A] [Fintype B]

theorem normalized_question (E : A → Mat d ℂ) (F : B → Mat d ℂ)
    (M : A → Mat d ℂ) (N : B → Mat d ℂ) (ψ : StateVec d) (V : A × B → Bool)
    {m η v : ℝ} (hm : 1 ≤ m) (hη : 0 ≤ η) (hv : 0 ≤ v)
    (hψ : length ψ ≤ v / 2) (hsize : m ^ 2 * η = 1 / 100000)
    (he : ∀ a, 0 ≤ E a) (hf : ∀ b, 0 ≤ F b)
    (hM : ∀ a, 0 ≤ M a) (hN : ∀ b, 0 ≤ N b)
    (hms : ∑ a, M a = 1) (hns : ∑ b, N b = 1)
    (hs : ∀ a, CFC.sqrt (∑ i, E i) * M a * CFC.sqrt (∑ i, E i) = E a)
    (ht : ∀ b, CFC.sqrt (∑ j, F j) * N b * CFC.sqrt (∑ j, F j) = F b)
    (hme : (∑ a, E a) ≤ m • (1 : Mat d ℂ))
    (hl : length (onRow (∑ a, E a) *ᵥ ψ - ψ) ≤ 5 * m * η * v)
    (hr : length (onCol (∑ b, F b) *ᵥ ψ - ψ) ≤ 5 * m * η * v) :
    (∑ p : A × B, (if V p then 1 else 0) *
      pair (onRow (E p.1) *ᵥ ψ) (onCol (F p.2) *ᵥ ψ)) ≤
    pair ψ (accepting V M N *ᵥ ψ) + 11 * m ^ 2 * η * v ^ 2 := by
  let S := CFC.sqrt (∑ a, E a)
  let T := CFC.sqrt (∑ b, F b)
  have hs₀ : 0 ≤ S := CFC.sqrt_nonneg _
  have ht₀ : 0 ≤ T := CFC.sqrt_nonneg _
  have hss : onRow S * onRow S = onRow (∑ a, E a) := by
    rw [onRow_mul, show S * S = ∑ a, E a from
      CFC.sqrt_mul_sqrt_self _ (Finset.sum_nonneg fun a _ => he a)]
  have htt : onCol T * onCol T = onCol (∑ b, F b) := by
    rw [onCol_mul, show T * T = ∑ b, F b from
      CFC.sqrt_mul_sqrt_self _ (Finset.sum_nonneg fun b _ => hf b)]
  have hshift := joint_displacement (onRow_nonneg hs₀) (onCol_nonneg ht₀) hm hη hv
    (hss.trans_le (onRow_le hme)) (ψ := ψ) (by rwa [hss]) (by rwa [htt])
  rw [onRow_onCol] at hshift
  obtain ⟨h₀,h₁⟩ := accepting_effect V hM hN hms hns
  refine le_trans (le_of_eq ?_) (acceptance_bound h₀ h₁ hv hψ hsize hshift)
  rw [accepting_pair]
  refine Finset.sum_congr rfl fun p _ => congrArg ((if V p then (1 : ℝ) else 0) * ·) ?_
  exact sandwich_pair (he _) hs₀ ht₀ _ _ (hs _) (ht _) _

end CapacityPositivity.GameEncoding
end
end

/- Positivity.GameLocal -/
section
/-!
# A finite strategy from the local filtered measurements

One normalization per question and a single normalized state suffice for all
question pairs. The argument keeps the local dimension unchanged.
-/

noncomputable section
namespace CapacityPositivity.GameEncoding.Table

open Matrix FilterVector
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

variable {t : Table} {d : ℕ}

def Play.win (S : t.Play d) (x y : Fin t.questions) : ℝ :=
  ∑ p : Fin t.answers × Fin t.answers, (if t.D x y p.1 p.2 then 1 else 0) *
    S.prob x p.1 y p.2

theorem Play.win_value (S : t.Play d) :
    ∑ x, ∑ y, t.μ x y * S.win x y = t.value S.prob := by
  simp only [value, Play.win, Fintype.sum_prod_type]

private theorem normalize_family (E : t.Effects d) (he : ∀ x a, 0 ≤ E x a) :
    ∃ M : t.Effects d, t.Normalized M ∧
      ∀ x a, CFC.sqrt (∑ i, E x i) * M x a * CFC.sqrt (∑ i, E x i) = E x a := by
  choose M hp hs h using fun x =>
    normalize_effects (⟨0,Nat.succ_pos _⟩ : Fin t.answers) (E x) (he x)
  exact ⟨M,⟨fun x a => Matrix.nonneg_iff_posSemidef.mp (hp x a),hs⟩,h⟩

private theorem pair_scale (r : ℝ) (ψ : StateVec d) (A : Joint d) :
    pair (r • ψ) (A *ᵥ (r • ψ)) = pair ψ (A *ᵥ ψ) * r ^ 2 := by
  rw [Matrix.mulVec_smul, pair, star_smul, star_trivial, smul_dotProduct, dotProduct_smul,
    Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul, pair]
  ring

private theorem vector_play (ψ : StateVec d) (hpos : 0 < length ψ) (M N : t.Effects d)
    (hm : t.Normalized M) (hn : t.Normalized N) :
    ∃ S : t.Play d, ∀ x y, pair ψ
      (accepting (fun p => t.D x y p.1 p.2) (M x) (N y) *ᵥ ψ) =
        S.win x y * length ψ ^ 2 := by
  let r := length ψ
  let χ : Mat d ℂ := fun i j => (r⁻¹ • ψ) (i,j)
  have he : vector χ = r⁻¹ • ψ := rfl
  have hu : massC χ = 1 := by
    have h := pair_self (vector χ)
    rw [pair,vector_unit,Complex.ofReal_re,he,length_smul,abs_of_pos (inv_pos.mpr hpos),
      inv_mul_cancel₀ hpos.ne',one_pow] at h
    exact h
  have hv : r • vector χ = ψ := by
    rw [he, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  refine ⟨⟨χ,M,N,hu,hm,hn⟩,fun x y => ?_⟩
  let A := accepting (fun p => t.D x y p.1 p.2) (M x) (N y)
  have h := pair_scale r (vector χ) A
  rw [hv] at h
  refine h.trans ?_
  dsimp only [A]
  rw [accepting_pair]
  simp only [Play.win, Play.prob, born_tensor, pair,r]

theorem recover_local (E F : t.Effects d) (ψ : StateVec d)
    {m η v : ℝ} (hm : 1 ≤ m) (hη : 0 ≤ η) (hv : 0 ≤ v)
    (hψ : length ψ ≤ v / 2) (hpos : 0 < length ψ) (hsize : m ^ 2 * η = 1 / 100000)
    (he : ∀ x a, 0 ≤ E x a) (hf : ∀ y b, 0 ≤ F y b)
    (hme : ∀ x, (∑ a, E x a) ≤ m • (1 : Mat d ℂ))
    (hl : ∀ x, length (onRow (∑ a, E x a) *ᵥ ψ - ψ) ≤ 5 * m * η * v)
    (hr : ∀ y, length (onCol (∑ b, F y b) *ᵥ ψ - ψ) ≤ 5 * m * η * v) :
    ∃ S : t.Play d, ∀ x y,
      (∑ p : Fin t.answers × Fin t.answers, (if t.D x y p.1 p.2 then 1 else 0) *
        pair (onRow (E x p.1) *ᵥ ψ) (onCol (F y p.2) *ᵥ ψ)) ≤
      S.win x y * length ψ ^ 2 + 11 * m ^ 2 * η * v ^ 2 := by
  obtain ⟨M,hM,hms⟩ := normalize_family E he
  obtain ⟨N,hN,hns⟩ := normalize_family F hf
  obtain ⟨S,hS⟩ := vector_play ψ hpos M N hM hN
  refine ⟨S,fun x y => ?_⟩
  rw [← hS]
  exact normalized_question (E x) (F y) (M x) (N y) ψ _ hm hη hv hψ hsize (he x) (hf y)
    (fun a => (hM.1 x a).nonneg) (fun b => (hN.1 y b).nonneg)
    (hM.2 x) (hN.2 y) (hms x) (hns y) (hme x) (hl x) (hr y)

end CapacityPositivity.GameEncoding.Table
end
end

/- Positivity.GameSwap -/
section
/-!
# Interchanging the tensor factors

In the reverse orientation Bob acts on rows and Alice on columns. Swap
the vector and the effects, keeping the order of the questions and the
acceptance predicate fixed. No symmetry of the game is needed.
-/

noncomputable section
namespace CapacityPositivity.GameEncoding.Table

open Matrix FilterVector
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Kronecker

variable {t : Table} {d : ℕ}

private def swapVec (ψ : StateVec d) : StateVec d := fun p => ψ (p.2,p.1)

private theorem length_swap (ψ : StateVec d) : length (swapVec ψ) = length ψ := by
  apply (sq_eq_sq₀ (length_nonneg _) (length_nonneg _)).mp
  simp only [length_sq, Fintype.sum_prod_type, swapVec]
  rw [Finset.sum_comm]

private theorem pair_swap (v w : StateVec d) : pair (swapVec v) (swapVec w) = pair w v := by
  have he : pair (swapVec v) (swapVec w) = pair v w := by
    simp only [pair, dotProduct, Fintype.sum_prod_type, Pi.star_apply, swapVec]
    rw [Finset.sum_comm]
  rw [he, pair, pair, star_dotProduct, Complex.star_def, Complex.conj_re]

private theorem swap_row (E : Mat d ℂ) (ψ : StateVec d) :
    onRow E *ᵥ swapVec ψ = swapVec (onCol E *ᵥ ψ) := by
  funext ⟨i,j⟩
  simp only [onRow, onCol, mulVec, dotProduct, swapVec, Fintype.sum_prod_type, kronecker_apply]
  rw [Finset.sum_comm]
  simp only [mul_comm]

private theorem swap_col (E : Mat d ℂ) (ψ : StateVec d) :
    onCol E *ᵥ swapVec ψ = swapVec (onRow E *ᵥ ψ) := by
  exact congrArg swapVec (swap_row E (swapVec ψ)).symm

private theorem swap_error (v w : StateVec d) :
    length (swapVec v - swapVec w) = length (v - w) := length_swap (v - w)

theorem recover_reverse (E F : t.Effects d) (ψ : StateVec d)
    {m η v : ℝ} (hm : 1 ≤ m) (hη : 0 ≤ η) (hv : 0 ≤ v)
    (hψ : length ψ ≤ v / 2) (hpos : 0 < length ψ) (hsize : m ^ 2 * η = 1 / 100000)
    (he : ∀ x a, 0 ≤ E x a) (hf : ∀ y b, 0 ≤ F y b)
    (hmf : ∀ y, (∑ b, F y b) ≤ m • (1 : Mat d ℂ))
    (hl : ∀ x, length (onRow (∑ a, E x a) *ᵥ ψ - ψ) ≤ 5 * m * η * v)
    (hr : ∀ y, length (onCol (∑ b, F y b) *ᵥ ψ - ψ) ≤ 5 * m * η * v) :
    ∃ S : t.Play d, ∀ x y,
      (∑ p : Fin t.answers × Fin t.answers, (if t.D x y p.1 p.2 then 1 else 0) *
        pair (onRow (E y p.2) *ᵥ ψ) (onCol (F x p.1) *ᵥ ψ)) ≤
      S.win x y * length ψ ^ 2 + 11 * m ^ 2 * η * v ^ 2 := by
  have h := recover_local F E (swapVec ψ) hm hη hv ((length_swap ψ).trans_le hψ)
    (hpos.trans_eq (length_swap ψ).symm) hsize hf he hmf
    (fun x => by rw [swap_row,swap_error]; exact hr x)
    (fun y => by rw [swap_col,swap_error]; exact hl y)
  simpa only [swap_row,swap_col,pair_swap,length_swap] using h

end CapacityPositivity.GameEncoding.Table
end
end

/- Positivity.FilterRecovery -/
section
/-!
# From the geometric filter to two game strategies

The raw score has a dimension-independent bound for arbitrary inputs.
When the penalty is small, the recovered strategies live on the memory
indices themselves. Their scores may differ, so both enter the estimate.
-/

noncomputable section
namespace CapacityPositivity.GameEncoding.Table

open FilterVector
open scoped Matrix ComplexOrder MatrixOrder Kronecker

variable {I : Type} [Fintype I] {d : ℕ}
variable (t : Table) (x : t.Letters I) (C : Coordinates I (Fin d))
  {s : ℝ} (hs : s ∈ Set.Ioo (0:ℝ) 1) (v : StateVec d)

include hs in
theorem rawPair_le (i j : I) :
    rawPair (C.A s) (C.B s) v i j ≤ length v ^ 2 := by
  rw [rawPair, C.A_eq hs, C.B_eq hs, sq]
  refine (le_abs_self _).trans ((pair_bound _ _).trans ?_)
  exact mul_le_mul
    (Z_le (fun p => (C.h_mem hs p).2) (C.row_effects.1 i).nonneg
      (member_le_one C.row_effects i) v)
    (Z_le (fun p => (C.j_mem hs p).2) (C.col_effects.1 j).nonneg
      (member_le_one C.col_effects j) v) (length_nonneg _) (length_nonneg _)

include hs in
theorem score_le :
    t.score x (C.A s) (C.B s) v ≤ (t.size : ℝ) ^ 2 * length v ^ 2 := by
  refine gameScore_le (A := fun _ => t.APair) t.weights_nonneg t.weights_sum
    (fun q => sq_nonneg t.scale) (fun q => t.scale_sq_card)
    t.acceptWeight_range (sq_nonneg _) ?_
  intro q a
  unfold symmPair
  linarith only [rawPair_le C hs v (x q.1 a.1) (x q.2 a.2),
    rawPair_le C hs v (x q.2 a.2) (x q.1 a.1)]

def localPair (s : ℝ) (v : StateVec d) (i j : I) : ℝ :=
  pair (onRow (localFilter C.row.x (C.row.effect i)) *ᵥ psi (C.h s) v)
    (onCol (localFilter C.col.x (C.col.effect j))ᵀ *ᵥ psi (C.h s) v)

include hs in
theorem localPair_error (hp : t.Small x C s v) (q a r b) :
    rawPair (C.A s) (C.B s) v (x q a) (x r b) ≤
      localPair C s v (x q a) (x r b) + 9 * t.eta * length v ^ 2 := by
  have h₁ := (t.xi_le x C v hp q a).1
  have h₂ := (t.xi_le x C v hp r b).2
  rw [C.A_eq hs] at h₁
  rw [C.B_eq hs] at h₂
  have h := FilterVector.cross (s := C.h s) (fun p => (C.h_mem hs p).1) (fun p => (C.h_mem hs p).2)
    (C.row_effects.1 (x q a)).nonneg (member_le_one C.row_effects _)
    (C.col_effects.1 (x r b)).nonneg (member_le_one C.col_effects _)
    t.degree_eta v h₁ h₂
  change |pair _ _ - pair _ (avg (C.j s) _ *ᵥ _)| ≤ _ at h
  rw [C.row_avg hs, C.col_avg hs] at h
  rw [rawPair, C.A_eq hs, C.B_eq hs, add_comm]
  exact sub_le_iff_le_add.mp (le_trans (le_abs_self _) h)

include hs in
theorem orientation_error (hp : t.Small x C s v) (q a) :
    t.symmPair x (rawPair (C.A s) (C.B s) v) q a ≤
      t.symmPair x (localPair C s v) q a + 9 * t.eta * length v ^ 2 := by
  unfold symmPair
  linarith only [t.localPair_error x C hs v hp q.1 a.1 q.2 a.2,
    t.localPair_error x C hs v hp q.2 a.2 q.1 a.1]

def playPair (s : ℝ) (v : StateVec d) (q a r b) :=
  pair (onRow (t.leftFamily x C q a) *ᵥ psi (C.h s) v)
    (onCol (t.rightFamily x C r b) *ᵥ psi (C.h s) v)

theorem playPair_eq (s : ℝ) (q a r b) :
    t.playPair x C s v q a r b = t.scale ^ 2 * localPair C s v (x q a) (x r b) := by
  unfold playPair leftFamily rightFamily localPair onRow onCol
  rw [Matrix.smul_kronecker, Matrix.kronecker_smul, Matrix.smul_mulVec,
    Matrix.smul_mulVec, pair, star_smul, star_trivial, smul_dotProduct, dotProduct_smul,
    Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul, pair]
  ring

theorem average_orientations (s : ℝ) (q : t.QPair) :
    questionScore (t.scale ^ 2) (t.acceptWeight q) (t.symmPair x (localPair C s v) q) =
    ((∑ a, t.acceptWeight q a * t.playPair x C s v q.1 a.1 q.2 a.2) +
      ∑ a, t.acceptWeight q a * t.playPair x C s v q.2 a.2 q.1 a.1) / 2 := by
  rw [questionScore, ← Finset.sum_add_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [symmPair, playPair_eq, playPair_eq]
  ring

include hs in
theorem recover_orientations (hp : t.Small x C s v) (hpos : 0 < length (psi (C.h s) v)) :
    ∃ S T : t.Play d, ∀ q,
      questionScore (t.scale ^ 2) (t.acceptWeight q) (t.symmPair x (localPair C s v) q) ≤
      (S.win q.1 q.2 + T.win q.1 q.2) / 2 * length (psi (C.h s) v) ^ 2 +
        11 * (t.size : ℝ) ^ 2 * t.eta * length v ^ 2 := by
  have hm : 1 ≤ (t.size : ℝ) := le_trans (by norm_num) t.size_ge
  have hψ : length (psi (C.h s) v) ≤ length v / 2 :=
    (psi_le _ _).trans_eq (by ring)
  have he := t.leftFamily_nonneg x C
  have hf := t.rightFamily_nonneg x C
  have hl := t.leftFamily_question x C hs v hp
  have hr := t.rightFamily_question x C hs v hp
  obtain ⟨S,hS⟩ := recover_local _ _ _ hm t.eta_pos.le (length_nonneg v) hψ hpos
    t.size_eta he hf (t.leftFamily_sum x C) hl hr
  obtain ⟨T,hT⟩ := recover_reverse _ _ _ hm t.eta_pos.le (length_nonneg v) hψ hpos
    t.size_eta he hf (t.rightFamily_sum x C) hl hr
  refine ⟨S,T,fun q => ?_⟩
  rw [t.average_orientations x C v s]
  have h := add_le_add (hS q.1 q.2) (hT q.1 q.2)
  refine (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring

theorem play_average (S : t.Play d) :
    gameAverage t.weights (fun q => S.win q.1 q.2) = t.value S.prob := by
  rw [gameAverage, Fintype.sum_prod_type]
  exact S.win_value

include hs in
theorem score_recovered (hp : t.Small x C s v) (hpos : 0 < length (psi (C.h s) v)) :
    ∃ S T : t.Play d,
      t.score x (C.A s) (C.B s) v ≤
      (t.value S.prob + t.value T.prob) / 2 * length (psi (C.h s) v) ^ 2 +
        20 * (t.size : ℝ) ^ 2 * t.eta * length v ^ 2 := by
  obtain ⟨S,T,h⟩ := t.recover_orientations x C hs v hp hpos
  refine ⟨S,T,?_⟩
  rw [← t.play_average S, ← t.play_average T]
  exact gameScore_recovered (A := fun _ => t.APair) t.weights_nonneg t.weights_sum
    (fun _ => sq_nonneg t.scale) (fun _ => t.scale_sq_card) t.acceptWeight_range
    (sq_nonneg _) t.eta_pos (t.orientation_error x C hs v hp) h

include hs in
private theorem psi_zero (hz : length (psi (C.h s) v) = 0) : v = 0 := by
  have hp : psi (C.h s) v = 0 := by
    exact congrArg (WithLp.ofLp (p := 2)) (norm_eq_zero.mp hz)
  funext p
  have he := congrFun hp p
  rw [psi, diag_mulVec, Pi.zero_apply] at he
  have ha := (C.h_mem hs p).1
  have hb := sub_pos.mpr (C.h_mem hs p).2
  exact (mul_eq_zero.mp he).resolve_left (by positivity)

include hs in
/-- The small-penalty estimate, with a uniform bound over strategies in
the original memory dimension and no normalization of the input vector. -/
theorem filter_small {val : ℝ} (hlow : ∀ S : t.Play d, t.value S.prob ≤ val)
    (hp : t.Small x C s v) :
    t.score x (C.A s) (C.B s) v ≤ val * length (psi (C.h s) v) ^ 2 + length v ^ 2 / 1000 := by
  rcases (length_nonneg (psi (C.h s) v)).eq_or_lt with hz | hpos
  · refine (t.score_le x C hs v).trans ?_
    rw [← hz, psi_zero C hs v hz.symm]
    simp [length]
  obtain ⟨S,T,h⟩ := t.score_recovered x C hs v hp hpos
  refine h.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) ?_)
  · linarith only [hlow S, hlow T]
  · rw [mul_assoc 20, t.size_eta]
    linarith only [sq_nonneg (length v)]

include hs in
/-- The full penalized score, allowing for realization error. -/
theorem filter_bound {val : ℝ} (hlow : ∀ S : t.Play d, t.value S.prob ≤ val) :
    penalizedScore t.size t.eta (length v ^ 2) (length (psi (C.h s) v) ^ 2)
      (t.penalty x (C.h s) (C.j s) (C.A s) (C.B s) v)
      (t.score x (C.A s) (C.B s) v) + length v ^ 2 / 1000 ≤
    max 0 (val - 3/4) * length (psi (C.h s) v) ^ 2 - length v ^ 2 / 125 :=
  penalizedScore_bound t.eta_pos (sq_nonneg _) (sq_nonneg _)
    (t.penalty_nonneg x _ _ _ _ v) (t.score_le x C hs v) (t.filter_small x C hs v hlow)

include hs in
/-- A closed threshold suffices at every finite memory dimension. -/
theorem filter_low (hlow : ∀ S : t.Play d, t.value S.prob ≤ 3/4) :
    penalizedScore t.size t.eta (length v ^ 2) (length (psi (C.h s) v) ^ 2)
      (t.penalty x (C.h s) (C.j s) (C.A s) (C.B s) v)
      (t.score x (C.A s) (C.B s) v) + length v ^ 2 / 1000 ≤ -(length v ^ 2 / 125) := by
  simpa only [sub_self, max_self, zero_mul, zero_sub] using t.filter_bound x C hs v hlow

end CapacityPositivity.GameEncoding.Table
end
end

/- Positivity.GameReadout -/
section
/-!
# From compiled words to the score of a game

The ordinary letters are numbered in question-major order. The positive
and negative auxiliary letters come last. The word index zero reads the
sum over all letters, including those two auxiliary letters.
-/

noncomputable section
namespace CapacityPositivity.Readout

open Nonadditivity Entropy GameEncoding Preparation FilterVector CapacityPositivity.Cycle
open scoped Matrix ComplexOrder MatrixOrder

private def signs : Bool ≃ Fin 2 where
  toFun b := if b then 0 else 1
  invFun i := i == 0
  left_inv := by decide
  right_inv := by decide

def alphabet (t : Table) : t.Alphabet ≃ Fin (t.questions*t.answers+2) :=
  (Equiv.sumCongr finProdFinEquiv signs).trans finSumFinEquiv

theorem alphabet_letter (t : Table) (q : Fin t.questions) (a : Fin t.answers) :
    alphabet t (.inl (q,a)) = ordinary (finProdFinEquiv (q,a)) := rfl

theorem alphabet_plus (t : Table) :
    alphabet t (.inr true) = plus (t.questions*t.answers) := rfl

theorem alphabet_minus (t : Table) :
    alphabet t (.inr false) = Fin.last (t.questions*t.answers+1) := rfl

def target {a n : ℕ} (e : Words.Expr) (C : Coordinates (Fin (a+2)) (Fin n)) (s : ℝ) :=
  Words.eval (A C s) (B C s) (C.v s (plus a)) e

variable (t : Table) {d : ℕ} (C : Coordinates (Fin (t.questions*t.answers+2)) (Fin d))
  {s : ℝ}

/-- The word compiler numbers the game letters starting at one. -/
private theorem read_index {α : Type} [AddCommMonoid α]
    (P : Fin (t.questions*t.answers+2) → α) (q : Fin t.questions) (a : Fin t.answers) :
    pick P (safe (t.questions*t.answers) (Words.index t q.val a.val)) =
      P (alphabet t (.inl (q,a))) := by
  let i := finProdFinEquiv (q,a)
  have hi : Words.index t q.val a.val = i.val+1 := by
    change q.val * t.answers + a.val + 1 = a.val + t.answers * q.val + 1
    ac_rfl
  rw [hi, safe, if_pos (show i.val + 1 ≤ t.questions*t.answers from i.isLt)]
  exact pick_letter P (ordinary i)

theorem target_compile (hs : s ∈ Set.Ioo (0:ℝ) 1) :
    let x : t.Letters (Fin (t.questions*t.answers+2)) := fun q a => alphabet t (.inl (q,a))
    let v := C.v s (plus (t.questions*t.answers))
    target (Words.compile t) C s =
      penalizedScore t.size t.eta (length v ^ 2) (length (psi (C.h s) v) ^ 2)
        (t.penalty x (C.h s) (C.j s) (C.A s) (C.B s) v)
        (t.score x (C.A s) (C.B s) v) := by
  intro x v
  refine Words.eval_compile t (A C s) (B C s) v (h := C.h s)
    (fun i => ⟨(C.h_mem hs i).1.le, (C.h_mem hs i).2.le⟩) ?_ ?_ ?_ ?_
    x (C.A s) (C.B s) (read_index t (C.A s)) (read_index t (C.B s))
  · rw [A, safe, if_pos (Nat.zero_le _), pick_zero, C.sum_A hs]
  · rw [B, safe, if_pos (Nat.zero_le _), pick_zero, C.sum_B hs]
    rfl
  · exact fun i => (Matrix.nonneg_iff_posSemidef.mp (left_bounds C hs (safe _ i)).1).isHermitian
  · exact fun i => (Matrix.nonneg_iff_posSemidef.mp (right_bounds C hs (safe _ i)).1).isHermitian

theorem low (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (hlow : ∀ S : t.Play d, t.value S.prob ≤ 3/4) :
    target (Words.compile t) C s + (V C s)^2 / 1000 ≤ 0 := by
  rw [target_compile t C hs]
  exact (t.filter_low (fun q a => alphabet t (.inl (q,a))) C hs _ hlow).trans
    (neg_nonpos.mpr (by positivity))

/-- A high-value strategy makes every ordinary endpoint vector vanish.
The residual lower bound is a single polynomial in the integral variable. -/
theorem high (ht : t.High) :
    ∃ (d : ℕ) (_ : 0 < d) (ρ σ : DensityMatrix (Fin (t.questions*t.answers+2) × Fin d))
      (C : Coordinates (Fin (t.questions*t.answers+2)) (Fin d)) (g : ℝ → ℝ),
      C.Represents ρ σ 1 1 ∧ (∃ i, (block ρ i).PosDef) ∧ (∃ j, (block σ j).PosDef) ∧
      Continuous g ∧ 0 < (∫ s : ℝ in 0..1, g s) ∧ ∀ s ∈ Set.Ioo (0:ℝ) 1,
      R C s = 0 ∧ g s ≤ target (Words.compile t) C s - (V C s)^2 / 1000 := by
  obtain ⟨d,hd,ρ,σ,C,p,hc,hρ,hσ,hp,hscores⟩ := Table.high_coordinates ht (alphabet t)
  let g := fun s : ℝ => 1 / (t.size : ℝ)^2 * ((p - 3/4) * (s * (1-s)) - 11/1000)
  refine ⟨d,hd,ρ,σ,C,g,hc,⟨_,hρ⟩,⟨_,hσ⟩,?_,?_,?_⟩
  · unfold g
    fun_prop
  · have hm : 0 < (t.size : ℝ) := lt_of_lt_of_le (by norm_num) t.size_ge
    unfold g
    rw [intervalIntegral.integral_const_mul]
    exact highScore_pos hp (by positivity)
  · intro s hs
    have he := hscores s hs
    dsimp only [alphabet_plus] at he
    obtain ⟨hz,_,hlen,hpsi,hpen,hscore⟩ := he
    constructor
    · apply R_zero
      intro i
      obtain ⟨⟨q,a⟩,rfl⟩ := finProdFinEquiv.surjective i
      exact hz q a
    · apply le_of_eq
      rw [target_compile t C hs]
      dsimp only [V, penalizedScore, g]
      rw [hscore, hpen, hpsi, hlen]
      ring

end CapacityPositivity.Readout
end
end


