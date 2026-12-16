-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.JFinTr.ltr_mem_goodCT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-15T22:57:57.146252+00:00
-- url     : https://prove2.me/submissions/96e2e5ca-c35b-4cca-b5d0-8261c0ba38ea

import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_3e.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermFiniteOfSmaller
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_97.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_ConstantTermFiniteness_LieInvariants_InvariantOfLieOneLEqZero
import Definitions.hex_f3.hex_27.Def_GroundTheory_PAdicHodge_NormalizedTrace
import Definitions.hex_cf.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_DiagonalInfinityValues_InfGLValDiag
import Theorems.hex_e2.hex_7f.Thm_PositivityTheory_Rg_Rs_JFinTr_ltr_lie
import Theorems.hex_13.hex_18.Thm_PositivityTheory_Rg_Rs_JFinTr_commute_zalg
import Theorems.hex_a8.hex_a5.Thm_PositivityTheory_Rg_Rs_JFinTr_aT_val
import Theorems.hex_70.hex_be.Thm_PositivityTheory_Rg_Rs_JFinTr_aT_inv_val
import Theorems.hex_b8.hex_ca.Thm_PositivityTheory_Rg_Rs_JFinTr_diag_mul_unip
import Theorems.hex_65.hex_63.Thm_PositivityTheory_Rg_Rs_JFinTr_aT_comm_lev
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_13.hex_42.Thm_GlobalTheory_GKExtLevel_lev
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin PositivityTheory.Affgl GlobalTheory.PRep GlobalTheory.CuspRep.LocEx
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.JFinTr
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace PositivityTheory.Rg.Rs.JFinTr
theorem _root_.solution {r s : ℕ} {L : Subgroup (GL (Fin (r + s)) (Af E))} {W : Type} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ (Kinf E (r + s)) W} {J : Set (Module.End ℂ (Sm E (r + s)))} (hJ : J ⊆ Zalg E (r + s))
    (t : ℝ) {F : Sm E (r + s)} (hF : F ∈ goodCT L ρ J) : ltr (aT E (r + s) r t) F ∈ goodCT L ρ J := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := hF
  refine ⟨fun x g => ?_, fun γ g => ?_, fun k hk => ?_, fun g => ?_, fun g => ?_, fun z hz => ?_⟩
  · obtain ⟨y, hy⟩ := diag_mul_unip (aT E (r + s) r t) _ _ (aT_val (r + s) r t) (aT_inv_val (r + s) r t) x
    change F.1 (aT E (r + s) r t * (unip x * g)) = F.1 (aT E (r + s) r t * g)
    rw [← mul_assoc, hy, mul_assoc, a1]
  · change F.1 (aT E (r + s) r t * (lev (Ad E) r s (ratGL E r γ.1, ratGL E s γ.2) * g)) = F.1 (aT E (r + s) r t * g)
    rw [← mul_assoc, aT_comm_lev, mul_assoc, a2]
  · refine Subtype.ext (funext fun g => ?_)
    change F.1 (aT E (r + s) r t * (g * finGL E (r + s) k)) = F.1 (aT E (r + s) r t * g)
    rw [← mul_assoc]
    exact congrFun (congrArg Subtype.val (a3 k hk)) (aT E (r + s) r t * g)
  · convert a4 (aT E (r + s) r t * g) using 1
    funext k
    change F.1 (aT E (r + s) r t * (g * infGL E (r + s) (Unitary.toUnits k))) =
      F.1 (aT E (r + s) r t * g * infGL E (r + s) (Unitary.toUnits k))
    rw [mul_assoc]
  · obtain ⟨C, n, hC⟩ := a5 (aT E (r + s) r t * g)
    refine ⟨C, n, fun y => ?_⟩
    change ‖F.1 (aT E (r + s) r t * (g * infGL E (r + s) y))‖ ≤ _
    rw [← mul_assoc]
    exact hC y
  · rw [← Module.End.mul_apply, ← (commute_zalg (ltr_lie (aT E (r + s) r t)) (hJ hz)).eq, Module.End.mul_apply,
      a6 z hz, map_zero]
end PositivityTheory.Rg.Rs.JFinTr
