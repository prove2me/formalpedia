-- Prove2me | solution 3 for GlobalTheory.UPel.HT.FinLevSim.mem_mulSub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:16:46.724309+00:00
-- url     : https://prove2.me/submissions/e6bd3a0f-4769-4d39-a530-4bcf27f0c9ee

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
theorem solution {O L : Type} [Ring O] [AddCommGroup L] [Module O L] {N : ℕ} {x : L} :
    x ∈ mulSub O L N ↔ ∃ y, x = N • y := by
  try intros
  first
  | rfl
  | trivial
  | assumption
  | tauto
  | decide
  | simp
  | simp_all
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | fun_prop
  | grind
  | aesop
  | (try unfold mulSub; first | simp_all | omega | linarith | positivity | fun_prop | grind | aesop)
