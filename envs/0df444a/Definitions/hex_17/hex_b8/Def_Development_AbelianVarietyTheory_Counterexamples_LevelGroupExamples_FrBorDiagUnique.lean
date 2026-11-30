-- Prove2me | Definitions.hex_17.hex_b8.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_FrBorDiagUnique
-- name    : Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_FrBorDiagUnique
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:30:41.704985+00:00
-- url     : https://prove2.me/theorems/17b8ec49-c4ac-46c0-812a-b74d0cf6c28c
-- title:
--   Fr Bor Diag Unique
-- statement:
--   Definitions and structural lemmas for Fr Bor Diag Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/FrBorDiagUnique.lean

import Mathlib
import Definitions.hex_71.hex_89.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsCombAt
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames
namespace GlobalTheory.FrameRelCheck
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H}
    {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
end GlobalTheory.FrameRelCheck


