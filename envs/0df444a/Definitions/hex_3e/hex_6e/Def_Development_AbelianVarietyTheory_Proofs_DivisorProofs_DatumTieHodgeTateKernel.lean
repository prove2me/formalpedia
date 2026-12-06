-- Prove2me | Definitions.hex_3e.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTieHodgeTateKernel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTieHodgeTateKernel
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T03:58:04.633982+00:00
-- url     : https://prove2.me/theorems/3e6e4fee-6757-578d-9ede-8316070b3c0d
-- title:
--   Datum Tie Hodge Tate Kernel
-- statement:
--   Definitions and structural lemmas for Datum Tie Hodge Tate Kernel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DatumTieHodgeTateKernel.lean

import Mathlib
import Definitions.hex_f4.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LieInj
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_eb.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLatBasisHtLatIffSpanEq
import Definitions.hex_3a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTieNumberFieldPoint
import Definitions.hex_cf.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DatumTieLatticeCompatibilityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv GlobalTheory.HTLat GlobalTheory.CompHt GlobalTheory.PDivGroup Matrix TensorProduct NumberField CategoryTheory
namespace GlobalTheory.DetInv.FinrankMapAddFinrankInf
end GlobalTheory.DetInv.FinrankMapAddFinrankInf


