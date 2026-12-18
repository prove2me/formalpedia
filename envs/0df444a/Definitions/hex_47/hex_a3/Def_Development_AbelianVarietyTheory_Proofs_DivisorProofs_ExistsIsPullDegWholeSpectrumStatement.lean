-- Prove2me | Definitions.hex_47.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullDegWholeSpectrumStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullDegWholeSpectrumStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T00:23:06.246234+00:00
-- url     : https://prove2.me/theorems/47a3e1a0-06be-5026-864c-e82eb6ec5ad7
-- title:
--   Exists Is Pull Deg Whole Spectrum Statement
-- statement:
--   Definitions and structural lemmas for Exists Is Pull Deg Whole Spectrum Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPullDegWholeSpectrumStatement.lean

import Mathlib
import Definitions.hex_3a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullDegWholeSpectrum
import Mathlib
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


