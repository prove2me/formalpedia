-- Prove2me | Definitions.hex_53.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationLineBundleDescendsGaloisStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationLineBundleDescendsGaloisStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T03:30:56.743143+00:00
-- url     : https://prove2.me/theorems/537073a0-3a68-556f-ba15-8f680b86f2a5
-- title:
--   Uniformisation Line Bundle Descends Galois Statement
-- statement:
--   Definitions and structural lemmas for Uniformisation Line Bundle Descends Galois Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisationLineBundleDescendsGaloisStatement.lean

import Mathlib
import Definitions.hex_a9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationLineBundleDescendsGalois
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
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


