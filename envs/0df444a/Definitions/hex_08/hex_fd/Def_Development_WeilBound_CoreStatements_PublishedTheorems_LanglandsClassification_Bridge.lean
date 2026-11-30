-- Prove2me | Definitions.hex_08.hex_fd.Def_Development_WeilBound_CoreStatements_PublishedTheorems_LanglandsClassification_Bridge
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_LanglandsClassification_Bridge
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T06:29:46.879724+00:00
-- url     : https://prove2.me/theorems/08fd96f5-403c-416f-9d5b-ae12833245ab
-- title:
--   Bridge
-- statement:
--   Definitions and structural lemmas for Bridge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/LanglandsClassification/Bridge.lean

import Definitions.hex_95.hex_19.Def_Development_WeilBound_CoreStatements_PublishedTheorems_LanglandsClassification_LanglandsClassification2
import Definitions.hex_8b.hex_b1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsExhaustionGL_80d5d41743c10de7
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_ba.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsListPairwiseNotRel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.JHMult ValuativeRel
namespace PositivityTheory.Lit1
section
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {Lseg : Segment k → IrrGL k} {L : Multiset (Segment k) → IrrGL k} (h1 : ∀ Δ, IsLSeg Δ (Lseg Δ).rep)
  (h3 : ∀ (𝔪 : Multiset (Segment k)) (h : ℕ) (Δ : Fin h → Segment k), IsOrderedForm Δ 𝔪 →
    ∃ hd : ∑ a, (Lseg (Δ a)).1 = (L 𝔪).1, IsCosocle (L 𝔪).rep (prodIrr (fun a => Lseg (Δ a)) hd))
end
end PositivityTheory.Lit1
end


