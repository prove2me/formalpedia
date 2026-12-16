-- Prove2me | Definitions.hex_65.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_PSigmaFEt
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_PSigmaFEt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:18:25.406486+00:00
-- url     : https://prove2.me/theorems/65efdf9c-a971-5fff-81ac-65962dc31e92
-- title:
--   PSigma FEt
-- statement:
--   Definitions and structural lemmas for PSigma FEt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/FiniteEtaleModels/PSigmaFEt.lean

import Mathlib
import Definitions.hex_59.hex_65.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_IsQuotTriv
import Definitions.hex_45.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEtaleSurjectiveProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev GlobalTheory.LKTrip GlobalTheory.LKGeo
open UpperTheory.Gal.Int.Geo
open UpperTheory.Gal.G3 (sp)
open UpperTheory.Gal.FiniteEtaleModels


