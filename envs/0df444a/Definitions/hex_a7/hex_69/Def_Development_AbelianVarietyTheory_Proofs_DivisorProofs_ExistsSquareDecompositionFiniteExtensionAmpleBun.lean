-- Prove2me | Definitions.hex_a7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquareDecompositionFiniteExtensionAmpleBun
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquareDecompositionFiniteExtensionAmpleBun
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:11:15.615543+00:00
-- url     : https://prove2.me/theorems/a769ea76-3a60-5c34-9b60-506f38cab7e8
-- title:
--   Exists Square Decomposition Finite Extension Ample Bun
-- statement:
--   Definitions and structural lemmas for Exists Square Decomposition Finite Extension Ample Bun, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSquareDecompositionFiniteExtensionAmpleBun.lean

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_5e.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexSymmetricAmpleSquareDecompositionStatement
import Definitions.hex_0b.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyRingHomComplexOfFgStatement
import Definitions.hex_99.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyAmpleBundlesDescendFgSubfieldStatement
import Definitions.hex_6e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianAmpleSymmPreservedFieldBaseChangeStatement
import Definitions.hex_bc.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareDecompositionDescendsToFiniteExtensionStatement
import Definitions.hex_fb.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionCompatibleEmbeddingStatement
import Definitions.hex_49.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportPowerDecompositionFieldExtensionStatement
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


