-- Prove2me | Definitions.hex_98.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareDecompositionDescendsToFiniteExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareDecompositionDescendsToFiniteExtension
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:57:37.534589+00:00
-- url     : https://prove2.me/theorems/98d46d0c-ba2a-5e42-818c-f6f0a305a20b
-- title:
--   Square Decomposition Descends To Finite Extension
-- statement:
--   Definitions and structural lemmas for Square Decomposition Descends To Finite Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareDecompositionDescendsToFiniteExtension.lean

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_03.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareDecompositionDescendsToFinitelyGeneratedStatement
import Definitions.hex_a6.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareDecompositionBaseChangeAlgebraMapStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
namespace GlobalTheory.SqDecFinite
end GlobalTheory.SqDecFinite


