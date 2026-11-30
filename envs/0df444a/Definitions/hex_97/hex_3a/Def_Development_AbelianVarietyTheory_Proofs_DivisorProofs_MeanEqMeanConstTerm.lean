-- Prove2me | Definitions.hex_97.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanEqMeanConstTerm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanEqMeanConstTerm
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T11:56:36.955936+00:00
-- url     : https://prove2.me/theorems/973ad9dc-e1cb-5dd5-89d9-f769186f77cf
-- title:
--   Mean Eq Mean Const Term
-- statement:
--   Definitions and structural lemmas for Mean Eq Mean Const Term, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeanEqMeanConstTerm.lean

import Mathlib
import Definitions.hex_82.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasConstTermConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
namespace GlobalTheory.ThK.RankRed.MeanConst
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
end GlobalTheory.ThK.RankRed.MeanConst


