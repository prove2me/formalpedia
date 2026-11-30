-- Prove2me | solution 1 for GlobalTheory.LemY.range_of_frobenius_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:12:09.711654+00:00
-- url     : https://prove2.me/submissions/bf415844-75f0-46f3-adab-ec7a863c8a5c

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_30.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapFrobeniusCharP
import Definitions.hex_09.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffAddPPowMulLt
import Theorems.hex_da.hex_bf.Thm_GlobalTheory_LemY_digits
import Theorems.hex_17.hex_70.Thm_GlobalTheory_LemY_coeff_add_p_pow_mul_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.LemY
namespace GlobalTheory.LemY
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (S K : Type) [CommRing S] [IsDomain S] [ValuationRing S] [CharP S p] [PerfectRing S p] [Field K] [Algebra S K] [IsFractionRing S K] [CharP K p] [PerfectRing K p] (d : ℕ) (U : Matrix (Fin d) (Fin d) (WittVector p S)) (Y : Fin d → WittVector p K), (∀ i, WittVector.frobenius (Y i) = (U.map (WittVector.map (algebraMap S K)) *ᵥ Y) i) → ∀ i, Y i ∈ (WittVector.map (p := p) (algebraMap S K)).range := by
  intro p _ S K _ _ _ _ _ _ _ _ _ _ d U Y hY i
  have hc : ∀ k, ∃ s : S, algebraMap S K s = (Y i).coeff k := by
    intro k
    obtain ⟨B, Z, Yn, h1, -⟩ := digits p S K d U Y hY (k + 1)
    refine ⟨(B i).coeff k, ?_⟩
    rw [h1 i, coeff_add_p_pow_mul_lt p (k + 1) k (Nat.lt_succ_self k), WittVector.map_coeff]
  choose c hc using hc
  refine ⟨WittVector.mk p c, ?_⟩
  ext k
  rw [WittVector.map_coeff]
  exact hc k
end GlobalTheory.LemY
