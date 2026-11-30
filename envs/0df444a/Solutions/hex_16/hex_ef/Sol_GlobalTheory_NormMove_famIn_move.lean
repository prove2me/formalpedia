-- Prove2me | solution 1 for GlobalTheory.NormMove.famIn_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:06:30.479612+00:00
-- url     : https://prove2.me/submissions/508358b9-ebaf-4235-8b17-a829495ca565

import Mathlib
import Definitions.hex_56.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_ConclOfInputs4
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_63.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsFormFamilyHypothesesChangedSecondNorm
import Theorems.hex_ff.hex_6c.Thm_GlobalTheory_NormMove_shareRhoR_iff
import Theorems.hex_da.hex_95.Thm_GlobalTheory_NormMove_inBasis_iff
import Theorems.hex_52.hex_43.Thm_GlobalTheory_NormMove_inContainMR_iff
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_NormMove_tiedW_iff
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_NormMove_tiedTh_iff
import Theorems.hex_a6.hex_b9.Thm_GlobalTheory_NormMove_tiedEt_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RunJoin GlobalTheory.RunIn GlobalTheory.FinalJoin
open GlobalTheory GlobalTheory.NormMove
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (n : SecNorm B) {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
variable (G : GlobalFamilyData X ka wL wF) (S : Scal B)
set_option maxHeartbeats 4000000
namespace GlobalTheory.NormMove
theorem _root_.solution (large₂ : SizeData₂ D) (K : KAdm) (H : KHyp) (Ch Ah Cq Aq C2 A2 CR : ℝ) (Tn : ℕ) (Gc PH Prw Pet Pd : ℝ)
    (h : FamIn large₂ K H Ch Ah Cq Aq C2 A2 CR S Tn G Gc PH Prw Pet Pd) :
    FamIn large₂ K H Ch Ah Cq Aq C2 A2 CR (sT n S) Tn (gT n G) Gc PH Prw Pet Pd := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h
  exact ⟨(tiedW_iff n G S Gc Prw).2 a1, (tiedTh_iff n G S Gc).2 a2, (tiedEt_iff n G large₂ _ _).2 a3, a4, a5, a6, a7,
    (shareRhoR_iff n G S _ _).2 a8, a9, a10, fun la => (inBasis_iff n G la).2 (a11 la),
    fun la => (inContainMR_iff n G S la _ _ _).2 (a12 la)⟩
end GlobalTheory.NormMove
