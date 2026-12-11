-- Prove2me | solution 1 for DaviesMFHeis.proposition_3_20
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-10T23:47:02.96711+00:00
-- url     : https://prove2.me/submissions/c7b150d5-e572-4b60-aca0-57b3437edbef

import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Theorems.hex_fb.hex_af.Thm_DaviesMFHeis_rank_spectrum_zero_weight
import Theorems.hex_d1.hex_04.Thm_DaviesMFHeis_invariant_sector_rayleigh_minimum
import Theorems.hex_f9.hex_61.Thm_DaviesMFHeis_observation_3_4
import Theorems.hex_c0.hex_5b.Thm_DaviesMFHeis_observation_3_16
import Theorems.hex_cb.hex_d8.Thm_DaviesMFHeis_proposition_F_14
/-! # Faithfulness of the mission's KMS inner product

At every finite inverse temperature the weight in the KMS inner product is
strictly positive. Its square root embeds the inner product into the
Hilbert–Schmidt inner product by sandwiching observables on both sides. -/

namespace DaviesMissionPort

open Matrix MFHeisGibbs ComplexConjugate
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

private theorem gibbsExp_posDef (n : ℕ) (t : ℝ) :
    (NormedSpace.exp ((-(t : ℂ)) • Hn n)).PosDef := by
  have h := (Hn_isHermitian n).smul (show IsSelfAdjoint (-(t : ℂ)) by simp [IsSelfAdjoint])
  exact h.isSelfAdjoint.exp_nonneg.posSemidef.posDef_iff_isUnit.mpr (Matrix.isUnit_exp _)

/-- Positive partition function of the mission's concrete Hamiltonian. -/
theorem partition_pos (n : ℕ) (β : ℝ) : 0 < partition β n :=
  (Complex.pos_iff.mp (gibbsExp_posDef n β).trace_pos).1

/-- Every real power of the Gibbs density is positive definite. -/
theorem rhoPow_posDef (n : ℕ) (β a : ℝ) : (rhoPow β a n).PosDef := by
  unfold rhoPow
  have hcoef : 0 < partition β n ^ (-a) := Real.rpow_pos_of_pos (partition_pos n β) _
  exact (gibbsExp_posDef n (a * β)).smul (Complex.pos_iff.mpr ⟨hcoef, by simp⟩)

/-- Core for the KMS inner product using precisely the platform's trace formula. -/
@[instance_reducible] noncomputable def missionKMSCore (n : ℕ) (β : ℝ) : InnerProductSpace.Core ℂ (Op n) := by
  let R := rhoPow β (1 / 2) n
  have hR : R.PosDef := rhoPow_posDef n β _
  have hsquare : ∃ Q : Op n, IsUnit Q ∧ IsSelfAdjoint Q ∧ R = Q * Q :=
    CStarAlgebra.isStrictlyPositive_iff_exists_isUnit_and_isSelfAdjoint_and_eq_mul_self.mp
      hR.isStrictlyPositive
  let Q := hsquare.choose
  have hunit : IsUnit Q := hsquare.choose_spec.1
  have hHerm : IsSelfAdjoint Q := hsquare.choose_spec.2.1
  have hQQ : R = Q * Q := hsquare.choose_spec.2.2
  have hnorm (X : Op n) : kmsInner β X X =
      ((Q * X * Q)ᴴ * (Q * X * Q)).trace := by
    change (R * Xᴴ * R * X).trace = _
    rw [hQQ]
    simp only [conjTranspose_mul, hHerm.isHermitian.eq, mul_assoc]
    rw [Matrix.trace_mul_comm Q]
    simp only [mul_assoc]
  exact {
    inner := kmsInner β
    conj_inner_symm := by
      intro X Y
      change star (R * Yᴴ * R * X).trace = (R * Xᴴ * R * Y).trace
      rw [← Matrix.trace_conjTranspose]
      simp only [conjTranspose_mul, hR.isHermitian.eq, conjTranspose_conjTranspose, mul_assoc]
      rw [Matrix.trace_mul_comm R]
      simp only [mul_assoc]
    re_inner_nonneg := fun X ↦ by
      rw [hnorm]
      exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
    add_left := fun X Y Z ↦ by simp [kmsInner, Matrix.mul_add, Matrix.add_mul]
    smul_left := fun X Y r ↦ by simp [kmsInner]
    definite := fun X hx ↦ by
      rw [hnorm, Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at hx
      apply hunit.mul_left_cancel
      apply hunit.mul_right_cancel
      simpa using hx
  }

end DaviesMissionPort

namespace DaviesMissionPort
open DaviesMFHeis MFHeisGibbs Matrix
open scoped InnerProductSpace

theorem kmsNormSq_strict {n : ℕ} (β : ℝ) {X : Op n} (hX : X ≠ 0) : 0 < kmsNormSq β X := by
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ (Op n))
  exact (re_inner_self_pos (𝕜 := ℂ)).mpr hX

/-- A Dirichlet lower bound controls every eigenvalue in the subspace.
The empty subspace contributes the top element to the infimum. -/
theorem lower_minSpec_of_form {n : ℕ} (β : ℝ) (L : Module.End ℂ (Op n))
    (V : Submodule ℂ (Op n)) {c : ℝ}
    (bound : ∀ X ∈ V, X ≠ 0 → c * kmsNormSq β X ≤ dirichlet β L X) :
    (c : EReal) ≤ minSpecOn L V := by
  apply le_sInf
  rintro _ ⟨z, ⟨X, hx, hn, hz⟩, rfl⟩
  apply EReal.coe_le_coe_iff.mpr
  let C := missionKMSCore n β
  let : NormedAddCommGroup (Op n) := C.toNormedAddCommGroup
  let : InnerProductSpace ℂ (Op n) := InnerProductSpace.ofCore
    (inferInstance : PreInnerProductSpace.Core ℂ (Op n))
  have him : (kmsInner β X X).im = 0 := inner_self_im (𝕜 := ℂ) X
  have he : dirichlet β L X = -z.re * kmsNormSq β X := by
    unfold dirichlet
    rw [hz, ← neg_smul]
    change (⟪X, (-z) • X⟫_ℂ).re = _
    rw [inner_smul_right]
    change ((-z) * kmsInner β X X).re = _
    simp [Complex.mul_re, him, kmsNormSq]
  exact (le_of_mul_le_mul_right (he ▸ bound X hx hn) (kmsNormSq_strict β hn))

end DaviesMissionPort

open DaviesMFHeis MFHeisGibbs DaviesMissionPort

theorem solution :
    ∃ c > (0 : ℝ), ∀ β : ℝ, 0 ≤ β → β < 2 → ∀ n : ℕ, 1 ≤ n → ∀ O ∈ Asec n 1,
      c * (2 - β) * kmsNormSq β O ≤ dirichlet β (Lloc β n) O := by
  obtain ⟨c,hc,zero⟩ := proposition_F_14
  refine ⟨c,hc,?_⟩
  intro β hb hot n hn X hX
  by_cases hne : X = 0
  · simp [hne,kmsNormSq,dirichlet,kmsInner]
  have hp := kmsNormSq_strict β hne
  apply (le_div_iff₀ hp).mp
  apply EReal.coe_le_coe_iff.mp
  have hzero : ((c * (2-β) : ℝ) : EReal) ≤ rayleighInf β (Lloc β n) (Asec2 n 1 0) := by
    apply le_sInf
    rintro _ ⟨Y,⟨hY,hneY⟩,rfl⟩
    exact EReal.coe_le_coe_iff.mpr ((le_div_iff₀ (kmsNormSq_strict β hneY)).mpr
      (zero β hb hot n hn Y hY))
  rw [← invariant_sector_rayleigh_minimum n β hb _ (observation_3_16 β hb n hn 1 0)] at hzero
  have hs : minSpecOn (Lloc β n) (Asec n 1) = minSpecOn (Lloc β n) (Asec2 n 1 0) :=
    congrArg (fun s : Set ℂ ↦ sInf ((fun z : ℂ ↦ ((-z.re : ℝ) : EReal)) '' s))
      (rank_spectrum_zero_weight n 1 β)
  rw [← hs, invariant_sector_rayleigh_minimum n β hb _ ((observation_3_4 β hb n hn).1 1)] at hzero
  exact hzero.trans (sInf_le ⟨X,⟨hX,hne⟩,rfl⟩)
