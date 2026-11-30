-- Prove2me | solution 1 for GlobalTheory.SW.InvBound.chiH_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:54:57.065469+00:00
-- url     : https://prove2.me/submissions/14fbea2c-db18-4b07-a090-910885caae32

import Mathlib
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_53.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianThetaEisensteinConvergeBoundedStatement
import Definitions.hex_c8.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DecayOfVanishingAtCuspsStatement
import Definitions.hex_4d.hex_07.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_UnitaryActHalfSpace
import Definitions.hex_c6.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AdmissibleLatticeFamilyHermitianWeilActionStatement
import Definitions.hex_25.hex_56.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionLevelSupNormUniformInLatticeStatement
import Definitions.hex_7b.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsHeatSwdStatement
import Definitions.hex_05.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteClsAndStab
import Definitions.hex_a3.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SwdTendstoZeroAtCuspsStatement
import Definitions.hex_22.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsUnitaryMoveHermitianHalfSpaceHighStatement
import Definitions.hex_08.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SiegelWeilDifferenceAutomorphyLinearityStatement
import Definitions.hex_65.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SiegelWeilDifferenceInvariantNormBounded
import Theorems.hex_bf.hex_e8.Thm_GlobalTheory_SW_InvBound_exists_int_sum_type
import Theorems.hex_24.hex_92.Thm_GlobalTheory_DualFamily_isIntegral_cc
import Theorems.hex_82.hex_64.Thm_GlobalTheory_SW_Base_ccT_ccT
import Theorems.hex_4e.hex_fd.Thm_GlobalTheory_SW_Base_ccT_mul
import Theorems.hex_7a.hex_06.Thm_GlobalTheory_SW_Base_isIntegral_cc
import Theorems.hex_ec.hex_3f.Thm_GlobalTheory_SW_HAct_ccT_ccT
import Theorems.hex_58.hex_bb.Thm_GlobalTheory_SW_HAct_ccT_mul
import Theorems.hex_2e.hex_f5.Thm_GlobalTheory_SW_MinkowskiProductBounds_ccT_mul
import Theorems.hex_c8.hex_0f.Thm_GlobalTheory_SW_rowEmb_apply
import Theorems.hex_0a.hex_0e.Thm_GlobalTheory_TraceDualMin_isIntegral_cc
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
open GlobalTheory GlobalTheory.SW
open GlobalTheory.SW.InvBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Ψ : Finset (E →+* ℂ)} {n N : ℕ}
namespace GlobalTheory.SW.InvBound
theorem _root_.solution (hΨ : IsType Ψ) (R : ℕ) {y : Matrix (Fin N) (Fin N) E} (hy : IntM y)
    (hc : ccT y = y) {x : Matrix (Fin n) (Fin N) E} (hx : IntM ((R : E) • x)) :
    chiH Ψ (((2 * R ^ 2 : ℕ) : E) • y) x = 1 := by
  set u := (R : E) • x with hu
  have e : (x * (((2 * R ^ 2 : ℕ) : E) • y) * ccT x).trace = 2 * (u * y * ccT u).trace := by
    have : ccT u = (R : E) • ccT x := by
      ext i j; simp [hu, ccT, cc]
    rw [this, hu]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    push_cast; ring
  have hi : IsIntegral ℤ (u * y * ccT u).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact IsIntegral.sum _ fun k _ => IsIntegral.sum _ fun b _ =>
      (IsIntegral.sum _ fun a _ => (hx k a).mul (hy a b)).mul (Base.isIntegral_cc (hx k b))
  have hr : cc (u * y * ccT u).trace = (u * y * ccT u).trace := by
    have h1 : ccT (u * y * ccT u) = u * y * ccT u := by
      rw [Base.ccT_mul, Base.ccT_mul, Base.ccT_ccT, hc, Matrix.mul_assoc]
    have h2 : ∀ w : Matrix (Fin n) (Fin n) E, cc w.trace = (ccT w).trace := fun w => by
      simp [Matrix.trace, ccT, cc]
    rw [h2, h1]
  obtain ⟨k, hk⟩ := exists_int_sum_type hΨ hi hr
  rw [chiH, e, hk, mul_comm]
  exact Complex.exp_int_mul_two_pi_mul_I k
end GlobalTheory.SW.InvBound
