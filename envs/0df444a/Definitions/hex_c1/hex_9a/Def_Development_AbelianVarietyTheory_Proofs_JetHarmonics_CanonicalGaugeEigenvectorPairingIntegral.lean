-- Prove2me | Definitions.hex_c1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CanonicalGaugeEigenvectorPairingIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_CanonicalGaugeEigenvectorPairingIntegral
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T14:09:44.253181+00:00
-- url     : https://prove2.me/theorems/c19adc6f-7b3d-50eb-9414-d2cfb74f2b1f
-- title:
--   Canonical Gauge Eigenvector Pairing Integral
-- statement:
--   Definitions and structural lemmas for Canonical Gauge Eigenvector Pairing Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CanonicalGaugeEigenvectorPairingIntegral.lean

import Mathlib
import Definitions.hex_3b.hex_02.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BilinPartEigenMemRange
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_88.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ConnectionKillsSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.Pdiv.ChartF ReciprocityTheory.ChartRestriction.G.Pdiv.AvDefs
open GlobalTheory.CharDepth TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.CharDepth
end GlobalTheory.CharDepth


