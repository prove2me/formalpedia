-- Prove2me | solution 1 for ssc_d1_hermite_integer_bound
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:03:35.454079+00:00
-- url     : https://prove2.me/submissions/e6e6d320-8386-48f0-b1c6-ed3061adf2fc

import Definitions.hex_8c.hex_3f.Def_SscIntegerRecovery
import Theorems.hex_59.hex_f2.Thm_ssc_d1_hermite_scaled_subset
import Theorems.hex_7e.hex_46.Thm_ssc_d1_hermite_numeric_envelopes
import Theorems.hex_11.hex_40.Thm_ssc_d1_hermite_accumulator_bits
open Ssc Ssc.D1 Ssc.D1.RationalJet

theorem solution {a : ℕ} (b : Grid a) (u M p : ℕ) (data : ∀ t : Grid a, ℕ → ZMod (2^nodePrecision u M p t))
    (A : Finset (Grid a × Fin (((3*M+u-1)/u)*u))) :
    (subtotal b u M p data A).natAbs ≤ 2^numeratorBound a u M p := by
  let h := (3*M+u-1)/u
  let K := h*u
  let N := 2^(a+1)
  let L := N*K
  let V := p+8*h*2^a+8*M*(a+1)
  let d := (a+1)*N*(L+L*K+K)
  let B := d+(a+1)+K+(a+1)*L+K+V+(2+(a+2)*L)*K
  let q := A.sum (fun x=>gridTerm b u M p data x.1 x.2.val)
  let D := sharedDen a u M
  have den : D≤2^d := by simpa only [D,d,sharedDen,L,N,K,h,pow_one,mul_one] using (ssc_d1_hermite_numeric_envelopes a (L+L*K+K) 1).1
  have num : q.num.natAbs≤2^B := ((ssc_d1_hermite_accumulator_bits b u M p data).1 A).2
  rw [(ssc_d1_hermite_scaled_subset b u M p data A).2]
  change (q.num*(D/q.den:ℕ):ℤ).natAbs≤2^(B+d)
  rw [Int.natAbs_mul,Int.natAbs_natCast,pow_add]
  exact Nat.mul_le_mul num ((Nat.div_le_self ..).trans den)
