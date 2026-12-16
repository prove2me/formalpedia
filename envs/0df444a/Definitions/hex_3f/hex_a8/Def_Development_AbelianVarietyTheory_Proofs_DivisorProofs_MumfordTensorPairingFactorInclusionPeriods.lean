-- Prove2me | Definitions.hex_3f.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordTensorPairingFactorInclusionPeriods
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordTensorPairingFactorInclusionPeriods
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:26:41.210253+00:00
-- url     : https://prove2.me/theorems/3fa83e73-31ab-5f58-ab1a-c7b4fd850590
-- title:
--   Mumford Tensor Pairing Factor Inclusion Periods
-- statement:
--   Definitions and structural lemmas for Mumford Tensor Pairing Factor Inclusion Periods, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordTensorPairingFactorInclusionPeriods.lean

import Mathlib
import Definitions.hex_d7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvTranspose
import Definitions.hex_fb.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTensorDataBiextensionPeriodsStatement
import Definitions.hex_ac.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorDataFactorPairingPullbackStatement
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


