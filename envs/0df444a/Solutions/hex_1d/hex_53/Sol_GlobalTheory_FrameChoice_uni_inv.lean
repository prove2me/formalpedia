-- Prove2me | solution 1 for GlobalTheory.FrameChoice.uni_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:00:02.227412+00:00
-- url     : https://prove2.me/submissions/ae9dc8ba-75b2-433d-ba2a-c055570d5148

import Mathlib
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_0f.hex_24.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PlacesOf
import Definitions.hex_e1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitriangularFrameChangeLocalScalings
import Definitions.hex_68.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularChangeRationalFlagIffRationalUnipotStatement
import Definitions.hex_6e.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PatternUnitriangularStrongApproximationStatement
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRationalFramesPrescribedLocalClasses
import Theorems.hex_24.hex_96.Thm_GlobalTheory_FrameChoice_uni_det
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full
  Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
  ValuativeRel Formalism.L2.SG.Pf Formalism.L2.SG.Pf.BBTie
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FrameChoice
variable {K : Type} [CommRing K] {n : ℕ}
namespace GlobalTheory.FrameChoice
theorem _root_.solution {X : Matrix (Fin n) (Fin n) K} (h : Uni X) : Uni X⁻¹ := by
  have hdet : IsUnit X.det := by rw [uni_det h]; exact isUnit_one
  have : Invertible X := Matrix.invertibleOfIsUnitDet X hdet
  have hlow : ∀ a b, b < a → X⁻¹ a b = 0 := fun a b hab =>
    (Matrix.blockTriangular_inv_of_blockTriangular (b := id) (fun ⦃i j⦄ hij => h.1 i j hij)) hab
  refine ⟨hlow, fun a => ?_⟩
  have hm := congrFun (congrFun (Matrix.mul_nonsing_inv X hdet) a) a
  rw [Matrix.mul_apply, Finset.sum_eq_single a, h.2 a, one_mul, Matrix.one_apply_eq] at hm
  · exact hm
  · intro c _ hca
    rcases lt_or_gt_of_ne hca with hc | hc
    · rw [h.1 a c hc, zero_mul]
    · rw [hlow c a hc, mul_zero]
  · intro hn; exact absurd (Finset.mem_univ a) hn
end GlobalTheory.FrameChoice
