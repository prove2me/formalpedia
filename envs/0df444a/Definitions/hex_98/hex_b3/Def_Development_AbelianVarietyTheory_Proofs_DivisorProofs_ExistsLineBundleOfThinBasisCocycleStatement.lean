-- Prove2me | Definitions.hex_98.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleOfThinBasisCocycleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleOfThinBasisCocycleStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:53:34.191127+00:00
-- url     : https://prove2.me/theorems/98b39aee-5b68-57c9-9ab1-37e13ddaf039
-- title:
--   Exists Line Bundle Of Thin Basis Cocycle Statement
-- statement:
--   Definitions and structural lemmas for Exists Line Bundle Of Thin Basis Cocycle Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLineBundleOfThinBasisCocycleStatement.lean

import Mathlib
import Definitions.hex_ff.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLineBundleOfThinBasisCocycle
import Definitions.hex_e5.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsBasOpens
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.LiftSys GlobalTheory.Obs GlobalTheory.LBObs GlobalTheory.AbLaw GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory


