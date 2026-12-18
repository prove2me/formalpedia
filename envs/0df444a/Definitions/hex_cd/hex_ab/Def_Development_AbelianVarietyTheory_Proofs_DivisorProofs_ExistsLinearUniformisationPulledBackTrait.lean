-- Prove2me | Definitions.hex_cd.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearUniformisationPulledBackTrait
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearUniformisationPulledBackTrait
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-17T23:31:02.668546+00:00
-- url     : https://prove2.me/theorems/cdab3489-bc7c-5a01-8872-e14f69a220a2
-- title:
--   Exists Linear Uniformisation Pulled Back Trait
-- statement:
--   Definitions and structural lemmas for Exists Linear Uniformisation Pulled Back Trait, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinearUniformisationPulledBackTrait.lean

import Mathlib
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_33.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearUniformisationBaseChangeCompleteDvr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open GlobalTheory
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
namespace GlobalTheory.UPoinc.TraitPull
end GlobalTheory.UPoinc.TraitPull


