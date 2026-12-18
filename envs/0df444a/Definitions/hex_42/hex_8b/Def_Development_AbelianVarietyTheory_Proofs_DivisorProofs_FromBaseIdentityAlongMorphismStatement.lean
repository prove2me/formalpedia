-- Prove2me | Definitions.hex_42.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBaseIdentityAlongMorphismStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBaseIdentityAlongMorphismStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T00:26:22.678144+00:00
-- url     : https://prove2.me/theorems/428ba0bc-9a1b-5ef7-9a0f-3c63ba8a8c0d
-- title:
--   From Base Identity Along Morphism Statement
-- statement:
--   Definitions and structural lemmas for From Base Identity Along Morphism Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FromBaseIdentityAlongMorphismStatement.lean

import Mathlib
import Definitions.hex_48.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBaseIdentityAlongMorphism
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


