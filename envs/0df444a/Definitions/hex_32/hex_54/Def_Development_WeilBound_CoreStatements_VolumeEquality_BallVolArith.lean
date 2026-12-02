-- Prove2me | Definitions.hex_32.hex_54.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolArith
-- name    : Development_WeilBound_CoreStatements_VolumeEquality_BallVolArith
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T18:19:54.318622+00:00
-- url     : https://prove2.me/theorems/325405a2-24e5-5eac-b4ce-963b4dfd7512
-- title:
--   Ball Vol Arith
-- statement:
--   Definitions and structural lemmas for Ball Vol Arith, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BallVolArith.lean

import Definitions.hex_6d.hex_a2.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolDefs
import Definitions.hex_99.hex_de.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_LevelIndexEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace SheetDecomposition
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.CompanionTheory.Ar.Cusp.Dict GlobalTheory.CompanionTheory.Ar.Cmp PositivityTheory.EqVol
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end SheetDecomposition


