-- Prove2me | Definitions.hex_c6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionOfBirigidifiedBundleTrivialOnSlice
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorsionOfBirigidifiedBundleTrivialOnSlice
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:27:22.513488+00:00
-- url     : https://prove2.me/theorems/c63a9ccf-023b-5d78-b669-7adc57d7f4ad
-- title:
--   Is Torsion Of Birigidified Bundle Trivial On Slice
-- statement:
--   Definitions and structural lemmas for Is Torsion Of Birigidified Bundle Trivial On Slice, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTorsionOfBirigidifiedBundleTrivialOnSlice.lean

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_19.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorObjectPullbackBis
import Definitions.hex_99.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedAbelianSchemeDescendsFiniteTypeStatement
import Definitions.hex_4d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowEqOneBirigidifiedSymmetricNoetherianStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev
namespace GlobalTheory.KerTorsion
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Pdiv
end GlobalTheory.KerTorsion


