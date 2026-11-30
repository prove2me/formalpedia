-- Prove2me | solution 1 for GlobalTheory.UPel.HT.FinLevSim.mem_mulSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T23:29:00.330658+00:00
-- url     : https://prove2.me/submissions/59af610d-5505-4593-a6e2-7d2f22c8a33d

import Mathlib
import Definitions.hex_87.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGPull
import Definitions.hex_26.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtPlace
import Definitions.hex_a8.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjIdempotentModPrimePowStatement
import Definitions.hex_42.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearEquivOfAdjointSkewPairingsStatement
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelPairingEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.UPel.HT.EtLev
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.FinLevSim
namespace GlobalTheory.UPel.HT.FinLevSim
theorem _root_.solution {O L : Type} [Ring O] [AddCommGroup L] [Module O L] {N : ℕ} {x : L} :
    x ∈ mulSub O L N ↔ ∃ y, x = N • y := Iff.rfl
end GlobalTheory.UPel.HT.FinLevSim
