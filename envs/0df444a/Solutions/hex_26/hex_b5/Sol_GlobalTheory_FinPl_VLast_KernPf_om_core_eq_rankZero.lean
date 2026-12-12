-- Prove2me | solution 1 for GlobalTheory.FinPl.VLast.KernPf.om_core_eq_rankZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T11:41:43.049421+00:00
-- url     : https://prove2.me/submissions/cf6de4e5-956c-4f4a-9b50-59abf514e7dd

import Mathlib
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SmallQ
import Definitions.hex_e9.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawThetaIdentity
import Definitions.hex_eb.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HyperbolicZeroEmbeddingId
import Definitions.hex_9b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawWeilBiActionCommutes
import Definitions.hex_f2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WeilRepRankZeroWittEmbeddingValueAtZero
import Definitions.hex_8a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LastSeeSawDatumIsTwoVariableThetaFunction
import Definitions.hex_22.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittDecompositionRankZeroExtRestriction
import Theorems.hex_70.hex_f8.Thm_GlobalTheory_FinPl_VLast_KernPf_wittCoreRestrictionHom_apply
import Theorems.hex_49.hex_c4.Thm_GlobalTheory_FinPl_VLast_KernPf_theta_restrict_j_zero
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_1d.hex_31.Thm_GlobalTheory_FinPl_VLast_Transport_weilRep_rankZeroWittEmbedding_valueAtZero
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_06.hex_fc.Thm_GlobalTheory_SuperposS_matrixExtendByZero_apply
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing MeasureTheory GlobalTheory.FinPl.VLast
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.VLast GlobalTheory.FinPl.VLast.KernPf
variable {D : D7}
namespace GlobalTheory.FinPl.VLast.KernPf
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) {S S₀ T : HSp D} (e : HypDec S S₀ 0)
    (χS χT χS' χT' : (AE D)ˣ →* Circle) (om : Om S T) (om₁ om₂ : Om S₀ T)
    (h1 : IsWeilDatumO ψ S T χS χT om) (h1' : IsWeilDatumO ψ S₀ T χS χT om₁)
    (h2 : IsWeilDatumO ψ S T χS' χT' om) (h2' : IsWeilDatumO ψ S₀ T χS' χT' om₂)
    (Φ : WO S₀ T → ℂ) (hΦ : IsThetaFunO ψ S₀ T Φ) (g : GA D S₀) (h : GA D T) :
    om₁ (g, h) Φ 0 = om₂ (g, h) Φ 0 := by
  have hf := theta_restrict_j_zero e hΦ
  have a := GlobalTheory.FinPl.VLast.Transport.weilRep_rankZeroWittEmbedding_valueAtZero D ψ S S₀ T e χS χT om om₁ h1 h1' _ hf g h
  have b := GlobalTheory.FinPl.VLast.Transport.weilRep_rankZeroWittEmbedding_valueAtZero D ψ S S₀ T e χS' χT' om om₂ h2 h2' _ hf g h
  have hw : (fun w => Φ (wittCoreRestrictionHom e T (e.ext0 T w))) = Φ := by
    funext w; rw [HypDec.matrixExtendByZero_apply, wittCoreRestrictionHom_apply, Matrix.mul_assoc, HypDec.p0_j0, Matrix.mul_one]
  rw [hw] at a b
  rw [← a, ← b]
end GlobalTheory.FinPl.VLast.KernPf
