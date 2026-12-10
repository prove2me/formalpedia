-- Prove2me | Definitions.hex_5f.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeDeRhamOnModificationOfFlagCoverStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeDeRhamOnModificationOfFlagCoverStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T06:17:17.670345+00:00
-- url     : https://prove2.me/theorems/5fa772df-68ef-5367-aa02-da5cb580456f
-- title:
--   Hodge De Rham On Modification Of Flag Cover Statement
-- statement:
--   Definitions and structural lemmas for Hodge De Rham On Modification Of Flag Cover Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeDeRhamOnModificationOfFlagCoverStatement.lean

import Mathlib
import Definitions.hex_4d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeDeRhamOnModificationOfFlagCover
import Definitions.hex_20.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKSIffKsRel
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_51.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvRFrMapOfIsReduced
import Definitions.hex_f3.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeSpectrumDualNumberEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.TangentOrigin
open GlobalTheory.FlagMod GlobalTheory.TopForm
open GlobalTheory.FlagTan (dimFlag psiSet TIx HIx VIx IsTanFrame IsDef IsVert KSIso kap)
open GlobalTheory.AllWt (exOf)
open scoped Classical


