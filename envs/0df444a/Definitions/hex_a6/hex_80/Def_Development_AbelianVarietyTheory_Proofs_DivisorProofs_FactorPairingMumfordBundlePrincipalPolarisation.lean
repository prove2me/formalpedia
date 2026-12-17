-- Prove2me | Definitions.hex_a6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorPairingMumfordBundlePrincipalPolarisation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorPairingMumfordBundlePrincipalPolarisation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:52:21.351484+00:00
-- url     : https://prove2.me/theorems/a680169b-9e9e-52ae-a200-ac7afe07fa1a
-- title:
--   Factor Pairing Mumford Bundle Principal Polarisation
-- statement:
--   Definitions and structural lemmas for Factor Pairing Mumford Bundle Principal Polarisation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FactorPairingMumfordBundlePrincipalPolarisation.lean

import Mathlib
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FacAlg
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_7f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeGeneric
import Definitions.hex_c1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LamPush
import Definitions.hex_b0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorPairingAdd
import Definitions.hex_86.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorPairingDiagRelAmple
import Definitions.hex_4b.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairingKernelTrivial
import Definitions.hex_94.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionMumfordBundlePolarisationStatement
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum
end GlobalTheory.Mum


