-- Prove2me | Definitions.hex_d6.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedTraitMovesToFiniteExtensionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedTraitMovesToFiniteExtensionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:08:47.727736+00:00
-- url     : https://prove2.me/theorems/d607570d-50b7-5e20-a4a7-a766f60c8183
-- title:
--   Uniformised Trait Moves To Finite Extension Statement
-- statement:
--   Definitions and structural lemmas for Uniformised Trait Moves To Finite Extension Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedTraitMovesToFiniteExtensionStatement.lean

import Mathlib
import Definitions.hex_fd.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedTraitMovesToFiniteExtension
import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_d3.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniTrait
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


