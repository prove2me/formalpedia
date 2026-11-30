-- Prove2me | solution 1 for GlobalTheory.SW.TwistBound.exists_moved
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:48:09.143683+00:00
-- url     : https://prove2.me/submissions/439cc4f0-6e40-4df8-bb52-804f405cc458

import Mathlib
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_9e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SchwartzBruhatInnerProductSelfNonnegBounds
import Definitions.hex_4d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UnitaryActHalfSpace
import Definitions.hex_05.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteClsAndStab
import Definitions.hex_4e.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TwistAdmissible
import Definitions.hex_b4.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianWeilActionSiegelParabolicExplicitStatement
import Definitions.hex_08.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SiegelWeilDifferenceAutomorphyLinearityStatement
import Definitions.hex_4c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SiegelWeilDifferenceInvariantNormBoundedStatement
import Definitions.hex_43.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsRationalMatrixMoveAdmissibleUniformLevelStatement
import Definitions.hex_30.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_TwistedSiegelWeilDifferenceBounded
import Theorems.hex_c1.hex_83.Thm_GlobalTheory_SW_TwistBound_abs_norm_eq
import Theorems.hex_c2.hex_c9.Thm_GlobalTheory_SW_TwistBound_det_ccT
import Theorems.hex_64.hex_58.Thm_GlobalTheory_SW_TwistBound_diag_mem_UU
import Theorems.hex_33.hex_8e.Thm_GlobalTheory_SW_Base_classSum_congr
import Theorems.hex_78.hex_bf.Thm_GlobalTheory_SW_Base_map_cc
import Theorems.hex_c8.hex_0f.Thm_GlobalTheory_SW_rowEmb_apply
import Theorems.hex_b2.hex_2a.Thm_GlobalTheory_SW_unitary_act_halfSpace
import Theorems.hex_0a.hex_90.Thm_GlobalTheory_T_hermitianWeilAction_siegelParabolic_explicit
import Theorems.hex_8f.hex_3a.Thm_GlobalTheory_T_siegelWeilDifference_automorphy_linearity
import Theorems.hex_d9.hex_0d.Thm_GlobalTheory_spanCovol_bot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.SW.rowEmb_apply
attribute [local simp] GlobalTheory.spanCovol_bot



set_option autoImplicit false
open Matrix Complex NumberField GlobalTheory.SW Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (cc herm)
open scoped ComplexConjugate ComplexOrder Real Classical
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.TwistBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Ψ : Finset (E →+* ℂ)} {n N : ℕ}
namespace GlobalTheory.SW.TwistBound
theorem _root_.solution (hΨ : IsType Ψ) (hn : Even n) (hN : 4 * N < n) {M : ℕ} (hM : 0 < M)
    {φ : Fam E n N} (hφ : ∀ Λ ∈ Vset E n M, IsSB (φ Λ)) {a : Matrix (Fin N) (Fin N) E}
    (ha : a.det ≠ 0) (hψ : ∀ Λ ∈ Vset E n M, IsSB fun x => φ Λ (x * a))
    {Z : CM Ψ N N} (hZ : Z ∈ Hn Ψ N) : ∃ Z' ∈ Hn Ψ N,
      swd Ψ M (fun Λ x => φ Λ (x * a)) Z' 0 0 = swd Ψ M φ Z 0 0 ∧
        detIm Z' = |((Algebra.norm ℚ a.det : ℚ) : ℝ)| * detIm Z := by
  have ha' : (ccT a).det ≠ 0 := by
    rw [det_ccT]; simpa [cc] using ha
  set d := (ccT a)⁻¹ with hd
  have had : ccT a * d = 1 := Matrix.mul_nonsing_inv _ ha'.isUnit
  have hdet : cc a.det * d.det = 1 := by rw [← det_ccT, ← Matrix.det_mul, had, Matrix.det_one]
  have hd0 : d.det ≠ 0 := right_ne_zero_of_mul_eq_one hdet
  set γ : M2 E N := Matrix.fromBlocks a 0 0 d with hγ
  have hU : γ ∈ UU E N := diag_mem_UU had
  obtain ⟨-, hZ', hIm, -⟩ := (unitary_act_halfSpace E Ψ N γ hU).2 Z hZ
  have hden : ∀ τ, (hDen Ψ γ Z τ).det = τ.1 d.det := fun τ => by
    simp only [hDen, hγ, Matrix.toBlocks_fromBlocks₂₁, Matrix.toBlocks_fromBlocks₂₂,
      Matrix.map_zero _ (map_zero τ.1), Matrix.zero_mul, zero_add]
    exact (τ.1.map_det d).symm
  set k : ℂ := ∏ τ : Ψ, τ.1 d.det ^ n with hk
  have hk0 : k ≠ 0 := Finset.prod_ne_zero_iff.2 fun τ _ => pow_ne_zero _ (by simpa using hd0)
  have hfac : hFac Ψ γ Z (0 : CM Ψ n N) 0 = k := by
    have h : ∀ (τ : Ψ) (k : Fin n), (0 : CM Ψ n N) τ k = 0 := fun _ _ => rfl
    simp only [hFac, hden, h, zero_dotProduct, Finset.sum_const_zero, mul_zero, Complex.exp_zero,
      mul_one, hk]
  refine ⟨_, hZ', ?_, ?_⟩
  · have h1 := (GlobalTheory.T.siegelWeilDifference_automorphy_linearity E Ψ hΨ n N hn hN M φ hM hφ Z hZ).1 γ hU
    have h2 := (GlobalTheory.T.siegelWeilDifference_automorphy_linearity E Ψ hΨ n N hn hN M (fun Λ x => φ Λ (x * a)) hM hψ _ hZ').2.2.2.1 k
    apply mul_left_cancel₀ hk0
    rw [← h2, ← hfac, ← h1, hfac]
    refine Base.classSum_congr fun Λ hΛ => ?_
    have : weil Ψ γ (φ Λ) = (k • fun Λ x => φ Λ (x * a) : Fam E n N) Λ := by
      funext x
      rw [(GlobalTheory.T.hermitianWeilAction_siegelParabolic_explicit E Ψ hΨ n N hn (φ Λ) (hφ Λ hΛ)).1 γ hU rfl x]
      simp [hγ, chiH, hk]
    simp only [this]
  · rw [← hIm, abs_norm_eq hΨ, mul_left_comm, ← Finset.prod_mul_distrib,
      Finset.prod_eq_one, mul_one]
    intro τ _
    rw [hden, ← mul_pow, ← Complex.norm_conj (τ.1 a.det), ← Base.map_cc, ← norm_mul, ← map_mul,
      hdet]
    simp
end GlobalTheory.SW.TwistBound
