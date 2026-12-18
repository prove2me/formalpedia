-- Prove2me | Definitions.hex_a1.hex_d7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_ORaise
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_ORaise
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T04:43:32.734314+00:00
-- url     : https://prove2.me/theorems/a1d7f270-3937-52d6-b3ef-1ae20101b93a
-- title:
--   ORaise
-- statement:
--   Definitions and structural lemmas for ORaise, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/FiniteEtaleModels/ORaise.lean

import Definitions.hex_38.hex_2e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_LiftUnit
import Definitions.hex_41.hex_aa.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_FiniteEtaleModels_TExt
import Definitions.hex_79.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorModuliObjectPullback
import Definitions.hex_b5.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenModelEqGenericFibre
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev GlobalTheory.LKTrip GlobalTheory.LKGeo
open UpperTheory.Gal.Int.Geo


