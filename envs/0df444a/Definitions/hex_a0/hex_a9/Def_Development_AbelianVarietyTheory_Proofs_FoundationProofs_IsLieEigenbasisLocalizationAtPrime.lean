-- Prove2me | Definitions.hex_a0.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLieEigenbasisLocalizationAtPrime
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLieEigenbasisLocalizationAtPrime
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:05:57.112732+00:00
-- url     : https://prove2.me/theorems/a0a98a20-fb8a-514a-a4d1-fc4185373313
-- title:
--   Is Lie Eigenbasis Localization At Prime
-- statement:
--   Definitions and structural lemmas for Is Lie Eigenbasis Localization At Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsLieEigenbasisLocalizationAtPrime.lean

import Mathlib
import Definitions.hex_9c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FibreIff
import Definitions.hex_11.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushRProdPtsResP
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.CM GlobalTheory.FlatDegreeCompare Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj GlobalTheory.FlatRow
namespace GlobalTheory.EigBasisPrime
end GlobalTheory.EigBasisPrime


