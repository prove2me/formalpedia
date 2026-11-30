-- Prove2me | solution 1 for Formalism.IrreducibleCountingLemmas.GaloisIrreducibility.prime_to_part_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-24T09:41:40.753503+00:00
-- url     : https://prove2.me/submissions/d6825cc2-df64-45c0-97ab-11a4b1036747

import Definitions.hex_48.hex_7c.Def_Formalism_PadicSubsetSums_CentralIdempotents_GaloisIrreducibility
import Definitions.hex_d8.hex_48.Def_Formalism_PadicSubsetSums_StableGradedCounts_IRRPrimeToPartSpec
import Theorems.hex_64.hex_28.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_pow_eq_pow_of_modEq_orderOf
import Theorems.hex_72.hex_78.Thm_Formalism_IrreducibleCountingLemmas_GaloisIrreducibility_gcd_mul_pow_totient

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IrreducibleCountingLemmas Formalism.IrreducibleCountingLemmas.GaloisIrreducibility
namespace Formalism.IrreducibleCountingLemmas.GaloisIrreducibility
theorem _root_.solution : PrimeToPartSpec := by
  unfold PrimeToPartSpec
  intro M _ l x hl hx
  set n := orderOf x with hn
  set q := l ^ n.factorization l with hq
  have hnpos : 0 < n := hx.orderOf_pos
  have hqd : q ∣ n := Nat.ordProj_dvd n l
  have hqpos : 0 < q := pow_pos hl.pos _
  have hmpos : 0 < n / q := Nat.div_pos (Nat.le_of_dvd hnpos hqd) hqpos
  have hcop : Nat.Coprime q (n / q) :=
    Nat.Coprime.pow_left _ (Nat.coprime_ordCompl hl hnpos.ne')
  have hnqm : n = q * (n / q) := (Nat.mul_div_cancel' hqd).symm
  unfold primeToPart
  refine ⟨?_, ?_⟩
  · have hg : Nat.gcd n (q ^ Nat.totient (n / q)) = q := by
      have h3 := gcd_mul_pow_totient hmpos hcop
      rwa [← hnqm] at h3
    rw [orderOf_pow' x (pow_pos hqpos _).ne', ← hn, hg]
  · refine ⟨n.factorization l, ?_⟩
    rw [← pow_mul]
    apply pow_eq_pow_of_modEq_orderOf
    rw [← hn]
    have h1 : q ^ Nat.totient (n / q) ≡ 1 [MOD n / q] := Nat.ModEq.pow_totient hcop
    have h2 : q * q ^ Nat.totient (n / q) ≡ q * 1 [MOD q * (n / q)] := Nat.ModEq.mul_left' q h1
    rw [← hnqm, mul_one, mul_comm] at h2
    exact h2.symm
end Formalism.IrreducibleCountingLemmas.GaloisIrreducibility
