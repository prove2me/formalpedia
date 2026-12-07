-- Prove2me | solution 1 for GlobalTheory.ExportSeries.DualType.dual_type
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:25:20.565576+00:00
-- url     : https://prove2.me/submissions/f3ae4677-2923-4ef1-85df-e220f34201ee

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_14.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StepVectorLiftPairFlagLevelRealizedChain
import Definitions.hex_7b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdjointHalfDatumStabilizerPairMove
import Definitions.hex_c7.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FrameMatrixMovedHomIntegralReductions
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmPureTensorOOfFinite
import Definitions.hex_84.hex_63.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_PureTensorLIntertwine
import Definitions.hex_ae.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetTwoDiagBlocksPropertiesStatement
import Definitions.hex_e0.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameTwistFamilySpecializationGoodStatement
import Definitions.hex_f0.hex_de.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_VacC
import Definitions.hex_45.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypeResidueCharsUnramifiedTupleStatement
import Definitions.hex_67.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionTrivialOffSupport
import Definitions.hex_99.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitaryDetCharacterEqProdResidueGoodBaseFrameStatement
import Definitions.hex_74.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualTypePlacesIsSplitNonconjugateOfAdmissible
import Theorems.hex_dd.hex_d8.Thm_GlobalTheory_ExportSeries_DualType_om_vec_move
import Theorems.hex_61.hex_78.Thm_GlobalTheory_ExportSeries_DualType_one_mem_St
import Theorems.hex_76.hex_d8.Thm_GlobalTheory_ExportSeries_DualType_datumFunction_sourceLevel_scalar
import Theorems.hex_b2.hex_b6.Thm_GlobalTheory_ExportSeries_DualType_dualTypeVacuumScalar_div_levelScalar
import Theorems.hex_9a.hex_ab.Thm_Formalism_L2_DIV_lev_le_parLev
import Theorems.hex_24.hex_35.Thm_GlobalTheory_ExportSeries_Base_finPt_mem_levJ
import Theorems.hex_4e.hex_f2.Thm_GlobalTheory_ExportSeries_Base_levLam_finPt
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_c5.hex_44.Thm_GlobalTheory_TwistDetStab_val_mul
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Links (PolF)
open Formalism.L2.NTheta (IsIdemAt)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.ExportSeries GlobalTheory.ExportSeries.DualType
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StepLaw (ResAt UnrOff)
variable {D : D7} {S T : HSp D}
variable {B : Base S T}
namespace GlobalTheory.ExportSeries.DualType
theorem _root_.solution (hB : B.Good) (hS : S.SigOK) {ψ : Twist D Circle} (hψ : ψ.Good) (hQ : B.admitted ψ.Q) {ω : PairRep S T}
    (hω : B.IsWeil ψ.chi ω) {k : GA D S} (hk : k ∈ GfC S) (hJ : finPt S k ∈ B.levJ ψ) :
    ω (k, 1) (B.vecFlat ψ) = ((B.levLam ψ ⟨_, hJ⟩ : ℂˣ) : ℂ)⁻¹ • B.vecFlat ψ := by
  have hk' : Lev.finE S k ∈ Formalism.L2.DIV.lev D.sp.cm S.gram B.F.βS (B.levS ψ) := ((B.finPt_mem_levJ ψ hk).1 hJ).2
  have e := om_vec_move hB hS hψ hQ hω hk (one_mem _) (parLev_St (Formalism.L2.DIV.lev_le_parLev hk')) (one_mem_St T _)
    (φ := fun PP => flat (ψ.resC PP.1)) (φ' := fun PP => flat (ψ.resC PP.1)) (c' := (((srcC B ψ k hk')⁻¹ : ℂˣ) : ℂ))
    (fun x => by rw [datumFunction_sourceLevel_scalar B ψ hk' x, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul])
  rw [Base.vecFlat, e, B.levLam_finPt ψ hJ]
  congr 1
  rw [← Units.val_mul, dualTypeVacuumScalar_div_levelScalar hQ hk', Units.val_inv_eq_inv_val]
  rfl
end GlobalTheory.ExportSeries.DualType
