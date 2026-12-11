-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.kernel_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T05:01:27.93063+00:00
-- url     : https://prove2.me/submissions/6afc6802-f254-45c7-9fc9-984a8039f690

import Mathlib
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_6f.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MtOfFactors
import Definitions.hex_3e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsDefiniteLaws
import Definitions.hex_bb.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotDvdDifferent
import Definitions.hex_0d.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AbsNormEqOfSplit
import Definitions.hex_25.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnfIsAllOfSame
import Theorems.hex_d0.hex_63.Thm_GlobalTheory_Mem_Col2_TC_unfIsAll_of_same
import Theorems.hex_48.hex_6e.Thm_GlobalTheory_Mem_Col2_TC_isSel_of_heq
import Theorems.hex_36.hex_14.Thm_Formalism_L2_Col_Primes_Ok_g_mem
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_f8.hex_d5.Thm_Formalism_L2_Col_T_mem
import Theorems.hex_8c.hex_18.Thm_Formalism_L2_Col_seenBarC_T_mem
import Theorems.hex_f3.hex_87.Thm_Formalism_L2_Col_seenC_T_mem
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_Mem_Col2_TC_lift_objects
import Theorems.hex_55.hex_3c.Thm_GlobalTheory_Mem_FieldsLaws_fields_ok
import Theorems.hex_0a.hex_8f.Thm_GlobalTheory_PeriodIdealUnit_locP_AA_eq_one
import Theorems.hex_2f.hex_de.Thm_GlobalTheory_Proof_NarrowJetMoments_g_mem
import Theorems.hex_6c.hex_a1.Thm_GlobalTheory_ThetaMove_BadPrimes_bad_primes
import Theorems.hex_03.hex_fd.Thm_GlobalTheory_ThetaMove_Dom_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
namespace GlobalTheory.Mem.Col2.TC
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), ∀ (L : SizeData₂ (I.rec7 l Z)) (hT : GatTies (I.rec7 l Z)) (Gi : G.Inst (I.rec7 l Z) L) (Gl : G.LatInst (I.rec7 l Z)) (K : G.Consts) (Y : DivX (I.rec7 l Z)) (cX : ExtraC) (ex : Extra (I.rec7 l Z) L hT Gi Gl K Y cX) (t : KerEntTied ex), I.StdKer l Z t → t.TopPinned → I.IsTw → t.AAUnit ∧ t.UnfAll := by
  intro B X I hok hp l Z L hT Gi Gl K Y cX ex t hS _ _
  refine ⟨fun u μ P hP => ?_, fun u μ i hi => ?_⟩
  · have hsel : IsSel t.X t.sel := isSel_of_heq hS.X_eq hS.sel hok.sel_ok
    have hXok : t.X.Ok := hS.X_eq ▸ FieldsLaws.fields_ok B
    have hTS : t.Pr.T (t.word u) ∈ t.S := by
      rw [t.T_rec, hS.S]
      exact hok.T_mem u
    have hgS : ∀ k, t.Pr.g k ∈ t.S := fun k => by
      rw [t.g_rec, hS.S]
      exact hok.g_mem k
    have bad := GlobalTheory.ThetaMove.BadPrimes.bad_primes t.X t.Pr t.sel t.S (t.tup μ) (t.word u) hXok t.pr_ok hsel hTS hgS P hP
    have hcop : Nat.Coprime (Ideal.absNorm t.cc) (Ideal.absNorm P.asIdeal) := by
      have h1 : t.cc = ⊤ := t.cc_rec.trans B.toPre.ccK_top
      rw [h1, Ideal.absNorm_top]
      exact Nat.coprime_one_left _
    exact GlobalTheory.PeriodIdealUnit.locP_AA_eq_one t.X _ t.seam t.cc t.δ t.B t.χ t.cD P bad.2.1 bad.2.2.1 hcop
  · obtain ⟨O₀, h0, hU⟩ := lift_objects I hok hp l Z Y.Qp
    have hO := hS.O
    refine unfIsAll_of_same (O := O₀ u μ) ?_ ?_ ?_ (hU u μ i hi)
    · funext n y
      rw [h0.frm, hO.frm]
    · rw [h0.dgen, hO.dgen]
    · funext n c c'
      rw [h0.Th, hO.Th]
end GlobalTheory.Mem.Col2.TC
