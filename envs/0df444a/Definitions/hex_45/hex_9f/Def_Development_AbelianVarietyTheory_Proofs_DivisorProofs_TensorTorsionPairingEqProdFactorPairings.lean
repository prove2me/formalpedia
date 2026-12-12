-- Prove2me | Definitions.hex_45.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorTorsionPairingEqProdFactorPairings
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorTorsionPairingEqProdFactorPairings
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:18:09.634654+00:00
-- url     : https://prove2.me/theorems/459f2cb9-14fd-55b8-85fe-226c165cdddc
-- title:
--   Tensor Torsion Pairing Eq Prod Factor Pairings
-- statement:
--   Definitions and structural lemmas for Tensor Torsion Pairing Eq Prod Factor Pairings, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TensorTorsionPairingEqProdFactorPairings.lean

import Mathlib
import Definitions.hex_0f.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProjOverWeierstrass
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_e7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensFacts
import Definitions.hex_b0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationWeilPairingProperties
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
open GlobalTheory.Ex GlobalTheory.Mum.TensTor
namespace GlobalTheory.Mum.TensTor.PairVal
variable {F : Type} [Field F] {N N' : NumD F} {r : ℕ}
end GlobalTheory.Mum.TensTor.PairVal
namespace GlobalTheory.Mum.TensTor.PairVal
variable {F : Type} [Field F] {N N' : NumD F} {r : ℕ}
end GlobalTheory.Mum.TensTor.PairVal


