-- Prove2me | Definitions.hex_61.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSphericallyCompleteEmbedding
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSphericallyCompleteEmbedding
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:07:53.532217+00:00
-- url     : https://prove2.me/theorems/61a3f4d3-29d4-5050-92f5-e101218bc710
-- title:
--   Exists Spherically Complete Embedding
-- statement:
--   Definitions and structural lemmas for Exists Spherically Complete Embedding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSphericallyCompleteEmbedding.lean

import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_c1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsScfEmbeddingDvd
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.Vert GlobalTheory.TriFrame GlobalTheory.FlagCell
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
namespace GlobalTheory.TriFrame
end GlobalTheory.TriFrame


