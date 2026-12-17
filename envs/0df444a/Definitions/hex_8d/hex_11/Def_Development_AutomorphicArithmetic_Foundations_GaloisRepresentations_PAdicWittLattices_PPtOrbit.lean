-- Prove2me | Definitions.hex_8d.hex_11.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PPtOrbit
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_PPtOrbit
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:03:20.184953+00:00
-- url     : https://prove2.me/theorems/8d1191c9-f234-51fb-becc-9bee285bbbff
-- title:
--   PPt Orbit
-- statement:
--   Definitions and structural lemmas for PPt Orbit, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicWittLattices/PPtOrbit.lean

import Definitions.hex_e5.hex_83.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicWittLattices_TransCancel
import Definitions.hex_11.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenModelHomUnique
import Definitions.hex_8b.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenModelBaseChangeUniv
import Definitions.hex_d6.hex_62.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsLevelObjPullbackOfCharZero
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


