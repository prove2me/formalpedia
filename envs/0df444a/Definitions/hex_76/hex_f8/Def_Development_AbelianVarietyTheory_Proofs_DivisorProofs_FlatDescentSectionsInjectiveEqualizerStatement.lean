-- Prove2me | Definitions.hex_76.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDescentSectionsInjectiveEqualizerStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDescentSectionsInjectiveEqualizerStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:45:35.502198+00:00
-- url     : https://prove2.me/theorems/76f8e4ff-155f-58eb-aaf3-ad49d2372f58
-- title:
--   Flat Descent Sections Injective Equalizer Statement
-- statement:
--   Definitions and structural lemmas for Flat Descent Sections Injective Equalizer Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatDescentSectionsInjectiveEqualizerStatement.lean

import Mathlib
import Definitions.hex_6f.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatDescentSectionsInjectiveEqualizer
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum


