-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.PInvLe.invLeOf_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:09:38.881067+00:00
-- url     : https://prove2.me/submissions/87b8edc4-e90d-46a6-9fed-edd070d005ee

import Definitions.hex_e1.hex_6e.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypRankGe
import Definitions.hex_46.hex_3c.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MRatSpanOfRatInv
import Definitions.hex_06.hex_cf.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_LowestInvariantLeDelta
import Definitions.hex_b3.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ProdMemSpan
import Definitions.hex_5a.hex_18.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LBidetLemmas
import Definitions.hex_42.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_UnramifiedQuadraticSetting
import Definitions.hex_cb.hex_33.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_CastGLSymmBc
import Definitions.hex_cd.hex_a9.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_NatActRVtupR
import Definitions.hex_4e.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypInvLe
import Theorems.hex_05.hex_bd.Thm_Formalism_MainNotions_G_CmpJ_PInvLe_finrank_le_transfer
import Theorems.hex_75.hex_b3.Thm_Formalism_MainNotions_G_CmpJ_PInvLe_spanRat_holds
import Theorems.hex_0f.hex_b8.Thm_Formalism_MainNotions_G_CmpJ_PInvLe_inv_le_span
import Theorems.hex_fd.hex_9f.Thm_Formalism_MainNotions_G_CmpJ_PInvLe_isLatTup_of_repOk
import Theorems.hex_5c.hex_4f.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_vEqK_rep
import Theorems.hex_e9.hex_0d.Thm_Formalism_MainNotions_G_CmpJ_PRankGe_finDim_FiB
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PInvLe
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms NumberField Module Formalism.MainNotions.G.CmpJ Formalism.MainNotions.G.CmpJ.PCard
  Formalism.MainNotions.G.CmpJ.PRankGe
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ} {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p}
namespace Formalism.MainNotions.G.CmpJ.PInvLe
theorem _root_.solution (S : StepIn M i hi G) (e : D.what₂.LL →+* G.Kf) (hR : ActRatOf S e) (hV : ValLiftOf S e) : InvLeOf S e := by
  intro hS H X β rep hok c
  have h2 := hR hS H X β rep hok c
  obtain ⟨Φ, hΦ⟩ := hV hS H X β rep hok c
  have : FiniteDimensional ℂ (FiBc S β c) := by
    have := finDim_FiB S β (c.2 ▸ chOf_mem S c.1)
    exact Module.Finite.map _ _
  let Yc := YInv (Hc S β) e (rep c).1 (rep c).2
  refine finrank_le_transfer e ((MvPolynomial.map e).toAddMonoidHom.comp Yc.subtype.toAddMonoidHom)
    (fun r Q => map_smul_e (Hc S β) e r Q.1) Φ hΦ _ ?_
  refine (inv_le_span (Hc S β) e (isLatTup_of_repOk hok c) (spanRat_holds (Hc S β) e) h2).trans (Submodule.span_mono ?_)
  rintro _ ⟨Q, hQ, rfl⟩
  exact ⟨⟨Q, hQ⟩, rfl⟩
end Formalism.MainNotions.G.CmpJ.PInvLe
