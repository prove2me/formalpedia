-- Prove2me | Definitions.hex_d2.hex_eb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PTwMem
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PTwMem
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:12:23.04376+00:00
-- url     : https://prove2.me/theorems/d2ebd743-1c88-5057-86be-bf980cc8d68b
-- title:
--   PTw Mem
-- statement:
--   Definitions and structural lemmas for PTw Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/PTwMem.lean

import Definitions.hex_e5.hex_83.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_TransCancel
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
open GlobalTheory.EtC GlobalTheory.GalV GlobalTheory.HodgeCoh
universe u


