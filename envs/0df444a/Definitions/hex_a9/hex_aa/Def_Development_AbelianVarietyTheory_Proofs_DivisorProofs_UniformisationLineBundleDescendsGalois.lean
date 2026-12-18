-- Prove2me | Definitions.hex_a9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationLineBundleDescendsGalois
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationLineBundleDescendsGalois
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T03:17:15.324137+00:00
-- url     : https://prove2.me/theorems/a9aaec31-b10c-54ad-97f3-3110a0a5fc0f
-- title:
--   Uniformisation Line Bundle Descends Galois
-- statement:
--   Definitions and structural lemmas for Uniformisation Line Bundle Descends Galois, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisationLineBundleDescendsGalois.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_2e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleDescentBijectiveApp
import Definitions.hex_76.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisBaseChangeSemiAbelianInvariantUnitsDescendStatement
import Definitions.hex_96.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGaloisInvariantLocalFramesUniformisationStatement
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
open TopologicalSpace
namespace GlobalTheory.Mum.LBGal
open GlobalTheory.Mum.LBDesc
end GlobalTheory.Mum.LBGal
namespace GlobalTheory.Mum
open GlobalTheory.Mum.LBDesc GlobalTheory.Mum.LBGal
end GlobalTheory.Mum


