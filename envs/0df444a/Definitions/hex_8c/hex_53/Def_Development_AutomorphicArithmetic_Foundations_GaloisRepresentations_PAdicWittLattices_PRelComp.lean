-- Prove2me | Definitions.hex_8c.hex_53.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PRelComp
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PRelComp
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T07:24:34.822203+00:00
-- url     : https://prove2.me/theorems/8c53735b-db8a-5811-9a41-f6c1b25e5283
-- title:
--   PRel Comp
-- statement:
--   Definitions and structural lemmas for PRel Comp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/PRelComp.lean

import Definitions.hex_e5.hex_83.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_TransCancel
import Definitions.hex_81.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForgetIsHeckeOne
import Definitions.hex_01.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericHeckeMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.LKTrip GlobalTheory.LKGeo UpperTheory.Gal.G3
open UpperTheory.Gal.Int.Geo (Lv IsTrans Integ KS Mem FEt KSEx KSNice)
open scoped TensorProduct
universe u


