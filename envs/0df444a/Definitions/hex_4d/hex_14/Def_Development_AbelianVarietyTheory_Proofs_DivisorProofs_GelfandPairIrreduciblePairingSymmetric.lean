-- Prove2me | Definitions.hex_4d.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GelfandPairIrreduciblePairingSymmetric
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GelfandPairIrreduciblePairingSymmetric
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T17:18:06.390353+00:00
-- url     : https://prove2.me/theorems/4d143acf-217d-5355-9ee7-f606e84acc41
-- title:
--   Gelfand Pair Irreducible Pairing Symmetric
-- statement:
--   Definitions and structural lemmas for Gelfand Pair Irreducible Pairing Symmetric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GelfandPairIrreduciblePairingSymmetric.lean

import Mathlib
import Definitions.hex_dd.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DixmierCommutantScalar
import Definitions.hex_9e.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GelfandPairSphericalVectorUnique
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GelfandLine
open GlobalTheory.PRep (fixed)
namespace GlobalTheory.GelfandCount
variable {G : Type} [Group G]
variable {V : Type} [AddCommGroup V] [Module ℂ V]
end GlobalTheory.GelfandCount


