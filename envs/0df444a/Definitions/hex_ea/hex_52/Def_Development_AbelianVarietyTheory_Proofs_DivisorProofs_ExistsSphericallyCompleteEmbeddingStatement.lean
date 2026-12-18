-- Prove2me | Definitions.hex_ea.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSphericallyCompleteEmbeddingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSphericallyCompleteEmbeddingStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:21:22.372484+00:00
-- url     : https://prove2.me/theorems/ea52fda9-1ce4-51dc-84de-dfadc07c8ec8
-- title:
--   Exists Spherically Complete Embedding Statement
-- statement:
--   Definitions and structural lemmas for Exists Spherically Complete Embedding Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSphericallyCompleteEmbeddingStatement.lean

import Mathlib
import Definitions.hex_61.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSphericallyCompleteEmbedding
import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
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


