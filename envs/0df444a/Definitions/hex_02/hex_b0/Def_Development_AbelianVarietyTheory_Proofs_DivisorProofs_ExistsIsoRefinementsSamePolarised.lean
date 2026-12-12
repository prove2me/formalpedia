-- Prove2me | Definitions.hex_02.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoRefinementsSamePolarised
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoRefinementsSamePolarised
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:00:13.784776+00:00
-- url     : https://prove2.me/theorems/02b0fd59-9bfd-5c6c-a694-6ce125de014e
-- title:
--   Exists Iso Refinements Same Polarised
-- statement:
--   Definitions and structural lemmas for Exists Iso Refinements Same Polarised, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsoRefinementsSamePolarised.lean

import Definitions.hex_e7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsAtExpLeB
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
noncomputable section
namespace GlobalTheory.MumCmp.SamePolIso
variable {R : Type} [CommRing R] [IsDomain R]
end GlobalTheory.MumCmp.SamePolIso


