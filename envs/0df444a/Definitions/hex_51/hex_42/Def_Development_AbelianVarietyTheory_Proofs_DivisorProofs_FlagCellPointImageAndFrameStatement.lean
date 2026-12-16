-- Prove2me | Definitions.hex_51.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCellPointImageAndFrameStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCellPointImageAndFrameStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T21:20:34.272491+00:00
-- url     : https://prove2.me/theorems/5142425a-8478-5e3c-bd86-75e012c73176
-- title:
--   Flag Cell Point Image And Frame Statement
-- statement:
--   Definitions and structural lemmas for Flag Cell Point Image And Frame Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagCellPointImageAndFrameStatement.lean

import Mathlib
import Definitions.hex_1d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagCellPointImageAndFrame
import Mathlib
import Definitions.hex_f3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSpMapEv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg GlobalTheory.FlagEmb GlobalTheory.ProjSpace GlobalTheory.FlagMod GlobalTheory.FlagMod.FieldFlag
open GlobalTheory.FlagMod.LowRank (ECh Proj str)
open MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv mkT tanM_ext tv_mem actR)
attribute [local instance] Over.cartesianMonoidalCategory


