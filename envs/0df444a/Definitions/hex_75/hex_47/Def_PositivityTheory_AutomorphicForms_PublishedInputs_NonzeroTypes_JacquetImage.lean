-- Prove2me | Definitions.hex_75.hex_47.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_JacquetImage
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_JacquetImage
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T10:04:02.619772+00:00
-- url     : https://prove2.me/theorems/7547dea5-4d54-5c62-96b2-00edd7d97c71
-- title:
--   Jacquet Image
-- statement:
--   Definitions and structural lemmas for Jacquet Image, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/JacquetImage.lean

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
namespace UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace JacquetImage
variable {n : ℕ} (G : Grp k n)
end JacquetImage
end UpperTheory.TNZ.Grp


