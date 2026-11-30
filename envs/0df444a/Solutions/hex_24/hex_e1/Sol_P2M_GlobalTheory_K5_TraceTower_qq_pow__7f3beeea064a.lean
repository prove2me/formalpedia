-- Prove2me | solution 1 for P2M_GlobalTheory_K5_TraceTower_qq_pow__7f3beeea064a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:11:48.374978+00:00
-- url     : https://prove2.me/submissions/665b1ef4-83e3-48f8-8a2a-b562ae527dee

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_ae.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingCyclotomicTowerLevel
import Definitions.hex_f9.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TraceTower
import Theorems.hex_10.hex_f4.Thm_GlobalTheory_K5_TraceTower_qq_pow
import Theorems.hex_5f.hex_e1.Thm_GlobalTheory_K5_Basic_qq_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.TraceTower
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.K5.TraceTower
theorem _root_.solution (T : Tower p Ω) {m n : ℕ} (h : m ≤ n) : T.qq n ^ (p ^ (n - m)) = T.qq m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  simpa using qq_pow T m k
end GlobalTheory.K5.TraceTower
