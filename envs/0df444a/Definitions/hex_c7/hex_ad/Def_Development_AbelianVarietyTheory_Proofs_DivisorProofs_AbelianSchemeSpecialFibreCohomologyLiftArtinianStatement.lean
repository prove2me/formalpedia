-- Prove2me | Definitions.hex_c7.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeSpecialFibreCohomologyLiftArtinianStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeSpecialFibreCohomologyLiftArtinianStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:45:48.644825+00:00
-- url     : https://prove2.me/theorems/c7ad7b24-04e7-5a02-85dd-8f7ec841936e
-- title:
--   Abelian Scheme Special Fibre Cohomology Lift Artinian Statement
-- statement:
--   Definitions and structural lemmas for Abelian Scheme Special Fibre Cohomology Lift Artinian Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbelianSchemeSpecialFibreCohomologyLiftArtinianStatement.lean

import Mathlib
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeSpecialFibreCohomologyLiftArtinian
import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory


