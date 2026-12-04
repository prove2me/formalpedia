-- Prove2me | solution 1 for GlobalTheory.WachRankOne.rankOne_of_caseA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:30:09.5145+00:00
-- url     : https://prove2.me/submissions/09358602-a3bc-465d-9726-4e3fecb6e2e2

import Mathlib
import Definitions.hex_1a.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Saturated
import Definitions.hex_38.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_LettersFreeOfRank
import Definitions.hex_e5.hex_53.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PointRingCommRing
import Definitions.hex_13.hex_6a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_WachModuleUniqueness
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_41.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubstInvariants
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_f2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNoetherianRingOL
import Theorems.hex_6c.hex_57.Thm_GlobalTheory_WachRankOne_rankOne_of_qFrame
import Theorems.hex_ba.hex_37.Thm_GlobalTheory_WachRankOne_exists_c
import Theorems.hex_5c.hex_1e.Thm_GlobalTheory_WachRankOne_exists_gam
import Theorems.hex_38.hex_73.Thm_GlobalTheory_WachRankOne_gam_X
import Theorems.hex_23.hex_34.Thm_GlobalTheory_WachRankOne_isNoetherianRing_OL
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p
import Theorems.hex_4a.hex_48.Thm_GlobalTheory_SenLines_exists_qFrame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.WachUse Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.AdmLoc GlobalTheory.SenLines
open GlobalTheory GlobalTheory.WachRankOne
variable {l : ℕ} [Fact l.Prime] (P : LocPrime l) (K LL : FinExt l) {n : ℕ}
  (W : LocWach (P.PD K) ↥LL.1 ↥(OL LL) (P.v LL) n)
namespace GlobalTheory.WachRankOne
theorem _root_.solution (h : CaseA K LL) (hs : W.s = 1) (h1 : InvBasis W) (h2 : SenOp W) : RankOne W := by
  have hp := P.PD_p K
  obtain ⟨g, hg⟩ := exists_gam P K LL W h.2.2.2.2.1
  obtain ⟨-, J, hJ⟩ := exists_qFrame P K LL W g h hg
  have hγ := gam_X P K LL W hg
  obtain ⟨c, hc⟩ := exists_c (LL := ↥LL.1) l (W.χΓ g) hg
  haveI := isNoetherianRing_OL LL
  exact rankOne_of_qFrame W hs hJ (by rw [hp]; exact hg) (by rw [hp]; exact hγ) (c := c)
    (fun a => by rw [hp]; exact hc a) h1 h2
end GlobalTheory.WachRankOne
