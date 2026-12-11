-- Prove2me | Definitions.hex_f0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorSectionsEmbedFunctionFieldRegularStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorSectionsEmbedFunctionFieldRegularStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:26:45.454049+00:00
-- url     : https://prove2.me/theorems/f0482427-6775-5493-a1c5-a2bb49b8cf8c
-- title:
--   Exists Tensor Sections Embed Function Field Regular Statement
-- statement:
--   Definitions and structural lemmas for Exists Tensor Sections Embed Function Field Regular Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTensorSectionsEmbedFunctionFieldRegularStatement.lean

import Mathlib
import Definitions.hex_64.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorSectionsEmbedFunctionFieldRegular
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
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
open TensorProduct


