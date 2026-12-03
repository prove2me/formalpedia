-- Prove2me | Definitions.hex_fd.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFreeComplexPrimitiveLineBundleCechFibres
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFreeComplexPrimitiveLineBundleCechFibres
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T09:09:19.261461+00:00
-- url     : https://prove2.me/theorems/fd6c8602-7f46-5f08-8f6e-deb20e85aa87
-- title:
--   Exists Free Complex Primitive Line Bundle Cech Fibres
-- statement:
--   Definitions and structural lemmas for Exists Free Complex Primitive Line Bundle Cech Fibres, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFreeComplexPrimitiveLineBundleCechFibres.lean

import Mathlib
import Definitions.hex_74.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPerfectFreeFiniteComplex
import Definitions.hex_50.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechLBHomologyEquivOfAffineCovers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.AbLaw
end GlobalTheory.AbLaw


