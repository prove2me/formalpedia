-- Prove2me | Definitions.hex_a9.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateKernelAnnihilator
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateKernelAnnihilator
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T23:46:09.729586+00:00
-- url     : https://prove2.me/theorems/a995f8b4-d0ae-5faa-a04b-2c28b78bbdf7
-- title:
--   Hodge Tate Kernel Annihilator
-- statement:
--   Definitions and structural lemmas for Hodge Tate Kernel Annihilator, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeTateKernelAnnihilator.lean

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_1c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HTLat TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.HTLat.AnnKer
end GlobalTheory.HTLat.AnnKer


