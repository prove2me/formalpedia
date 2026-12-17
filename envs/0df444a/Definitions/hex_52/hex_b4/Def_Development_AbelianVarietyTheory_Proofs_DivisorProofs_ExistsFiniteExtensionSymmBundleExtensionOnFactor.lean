-- Prove2me | Definitions.hex_52.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionSymmBundleExtensionOnFactor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionSymmBundleExtensionOnFactor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:57:57.572512+00:00
-- url     : https://prove2.me/theorems/52b4b47e-a362-5db9-8c6d-1f02a4b8fdf2
-- title:
--   Exists Finite Extension Symm Bundle Extension On Factor
-- statement:
--   Definitions and structural lemmas for Exists Finite Extension Symm Bundle Extension On Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteExtensionSymmBundleExtensionOnFactor.lean

import Mathlib
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_e2.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricPrincipalPolarisationExtendsSemiAbelianStatement
import Definitions.hex_11.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationGenericFibreEqSiegelFibrePullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum
end GlobalTheory.Mum


