-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SuccessiveMinimaDual_hyps_inhabited_5404f1ffcb31
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:04:07.476771+00:00
-- url     : https://prove2.me/submissions/dc6dfb05-c00a-4cef-b5ad-61997a64d56a

import Mathlib
import Definitions.hex_b6.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ArithRes
import Definitions.hex_65.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Objects
import Definitions.hex_ca.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsExamples
import Definitions.hex_db.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_PenHost
import Definitions.hex_a3.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_TargetSt
import Definitions.hex_f9.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_AmpleSt
import Definitions.hex_a3.hex_6e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ProjDefs
import Definitions.hex_29.hex_02.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_EqZeroOfSecTraceMulEqZero
import Definitions.hex_62.hex_bb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_ExistsNatMulMemConeRingIntFin
import Definitions.hex_32.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_HSClosing
import Definitions.hex_46.hex_37.Def_ReciprocityTheory_GeometryOfNumbers_AsymptoticSequences_DefectSt
import Definitions.hex_28.hex_05.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_PenHSRes
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_00.hex_b8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMDefs
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Theorems.hex_54.hex_78.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_monomials_le_fs_bd04dca88abd
import Theorems.hex_5d.hex_38.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_existsUnique_liesOver_rat_1847eba0a00b
import Theorems.hex_27.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_birational_y_fdd488b9eb35
import Theorems.hex_92.hex_be.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isArithVar_y__5050707623b3
import Theorems.hex_f4.hex_92.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isConjInvariantH_fs_e9afde28417e
import Theorems.hex_80.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isSemipositiveRel_fs_514db98cb097


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.GeometryOfNumbersTheory Filter Asymptotics MeasureTheory
  Topology
noncomputable section
set_option linter.unusedSectionVars false
attribute [instance] HSMBlockDatum.meas HSMBlockDatum.borel
open ProjLine
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace SuccessiveMinimaDual
theorem _root_.solution :
    IsArithVar (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) (1 + 1) ∧ Birational (ι := GlobalTheory (Fin 2)) y ∧
      fsLine1.a = (fun _ => ((1 : ℕ) : ℤ)) ∧ IsSemipositiveRel ⊥ (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) fsLine1 ∧
      IsConjInvariantH fsLine1 ∧ (∀ _sg : ℚ →+* ℂ, (0 : ℝ) < 1) ∧
      (∀ z ∈ mcPts (mCoordIdeal (ι := GlobalTheory (Fin 2)) y), ∃! sg : ℚ →+* ℂ, LiesOver (ι := GlobalTheory (Fin 2)) y sg z) ∧
      ∀ z ∈ mcPts (mCoordIdeal (ι := GlobalTheory (Fin 2)) y), ∀ sg : ℚ →+* ℂ, LiesOver (ι := GlobalTheory (Fin 2)) y sg z →
        ∀ μ : Ix (Fin 2) →₀ ℕ, (∀ k, ∑ i, μ ⟨k, i⟩ = 1) → ‖∏ p, z p ^ μ p‖ ≤ 1 * fsLine1.h z :=
  ⟨isArithVar_y', birational_y, rfl, isSemipositiveRel_fs _ _, isConjInvariantH_fs _, fun _ => one_pos,
    fun z _ => existsUnique_liesOver_rat z, fun z _ _ _ μ hμ => monomials_le_fs z μ hμ⟩
end SuccessiveMinimaDual
end GroundTheory.Heights₂.Heights.HilbertSamuel
