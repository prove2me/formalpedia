-- Prove2me | solution 1 for APSCounting893.Main.packed_discrete_log_product
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T06:38:01.886362+00:00
-- url     : https://prove2.me/submissions/d7cb3907-a9e5-4387-80cf-736233bbef29

import Definitions.hex_b4.hex_fa.Def_APSCounting893_Main_SmallPrimeResidueOracles
import Definitions.hex_49.hex_b4.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Words
import Mathlib.Data.ZMod.Basic
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace APSCounting893.Main

lemma product_from_discrete_logs {ι : Type} [Fintype ι] (p g : ℕ) (a e : ι → ℕ)
    (ha : ∀ i,g^(e i)%p=a i%p) :
    (∏ i,a i)%p=g^(∑ i,e i)%p := by
  have hz (i : ι) : (g : ZMod p)^(e i)=(a i : ZMod p) := by
    have hh := (ZMod.natCast_eq_natCast_iff' (g^(e i)) (a i) p).mpr (ha i)
    simpa only [Nat.cast_pow] using hh
  have he : ((∏ i,a i : ℕ) : ZMod p)=(g : ZMod p)^(∑ i,e i) := by
    rw [Nat.cast_prod,←Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl (fun i _ => (hz i).symm)
  exact (ZMod.natCast_eq_natCast_iff' _ _ p).mp (by simpa only [Nat.cast_pow] using he)

end APSCounting893.Main
end Component_0

section Component_1

end Component_1

section Component_2
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main
open Turing.MultiTapeTM

lemma modularPowerStep_bound (p : ℕ) (z : ℕ × ℕ) (b : Bool) :
    (modularPowerStep p z b).1 < max 2 p ∧ (modularPowerStep p z b).2 < max 2 p := by
  have hp : 0 < max 2 p := lt_of_lt_of_le (by decide : 0<2) (le_max_left _ _)
  cases b <;> exact ⟨Nat.mod_lt _ hp,Nat.mod_lt _ hp⟩

lemma modularPowerFold_bound (p : ℕ) (w : List Bool) (z : ℕ × ℕ)
    (hz : z.1 < max 2 p ∧ z.2 < max 2 p) :
    (w.foldl (modularPowerStep p) z).1 < max 2 p ∧
      (w.foldl (modularPowerStep p) z).2 < max 2 p := by
  induction w generalizing z with
  | nil => exact hz
  | cons b w ih => exact ih _ (modularPowerStep_bound p z b)

lemma modularPowerFold_cast (p : ℕ) (w : List Bool) (z : ℕ × ℕ) :
    ((w.foldl (modularPowerStep p) z).1 : ZMod (max 2 p))=
      (z.1 : ZMod (max 2 p))*(z.2 : ZMod (max 2 p))^(ofBits w) := by
  induction w generalizing z with
  | nil => simp [ofBits]
  | cons b w ih =>
    rw [List.foldl_cons,ih]
    cases b with
    | false =>
      simp only [modularPowerStep,Bool.false_eq_true,ite_false,ofBits,List.foldr_cons,Nat.bit_false,
        ZMod.natCast_mod,Nat.cast_mul]
      rw [←pow_two,←pow_mul]
    | true =>
      simp only [modularPowerStep,ite_true,ofBits,List.foldr_cons,Nat.bit_true,
        ZMod.natCast_mod,Nat.cast_mul]
      rw [←pow_two,←pow_mul,pow_succ]
      ring

lemma modularPowerFold_value (p : ℕ) (w : List Bool) (z : ℕ × ℕ) :
    (w.foldl (modularPowerStep p) z).1 % max 2 p=
      (z.1*z.2^(ofBits w))%max 2 p := by
  have hh := modularPowerFold_cast p w z
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp (by simpa only [Nat.cast_mul,Nat.cast_pow] using hh)

lemma modularPower_eq_pow_mod (a e p : ℕ) : modularPower a e p=a^e%max 2 p := by
  have hp : 0 < max 2 p := lt_of_lt_of_le (by decide : 0<2) (le_max_left _ _)
  have hb := (modularPowerFold_bound p e.bits (1%max 2 p,a%max 2 p)
    ⟨Nat.mod_lt _ hp,Nat.mod_lt _ hp⟩).1
  change modularPower a e p < max 2 p at hb
  have hv : (modularPower a e p : ZMod (max 2 p))=(a : ZMod (max 2 p))^e := by
    simpa only [modularPower,ofBits,Nat.foldr_bit_bits,ZMod.natCast_mod,Nat.cast_one,one_mul]
      using modularPowerFold_cast p e.bits (1%max 2 p,a%max 2 p)
  have hh := (ZMod.natCast_eq_natCast_iff' (modularPower a e p) (a^e) (max 2 p)).mp
    (by simpa only [Nat.cast_pow] using hv)
  rwa [Nat.mod_eq_of_lt hb] at hh

end APSCounting893.Main
end Component_2

section Component_3
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace APSCounting893.Main

lemma packed_log_sum_lt_flag {ι : Type} [Fintype ι] (r p : ℕ) (e : ι → ℕ)
    (hcard : Fintype.card ι ≤ 2^r) (he : ∀ i,e i ≤ p) :
    ∑ i,e i < 2^(r+p.bits.length+1) := by
  have hp : p < 2^p.bits.length := by
    simpa only [Nat.foldr_bit_bits] using Nat.foldr_bit_lt p.bits
  have hs : ∑ i,e i ≤ Fintype.card ι*p := by
    simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id] using
      Finset.sum_le_sum (s:=Finset.univ) (fun i _ => he i)
  apply hs.trans_lt
  have hc : Fintype.card ι*p ≤ 2^r*p := Nat.mul_le_mul_right p hcard
  apply hc.trans_lt
  have hh : 2^r*p < 2^r*2^p.bits.length :=
    Nat.mul_lt_mul_of_pos_left hp (by positivity)
  apply hh.trans_le
  rw [←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

lemma packed_log_product {ι : Type} [Fintype ι] (r p g : ℕ) (v e : ι → ℕ)
    (hp : 2 ≤ p) (hcard : Fintype.card ι ≤ 2^r)
    (he : ∀ i,(v i=0 ↔ e i=2^(r+p.bits.length+1)) ∧
      (v i≠0 → e i < p-1 ∧ g^(e i)%p=v i)) :
    (∏ i,v i)%p =
      if 2^(r+p.bits.length+1) ≤ ∑ i,e i then 0
      else modularPower g (∑ i,e i) p := by
  classical
  by_cases hz : ∃ i,v i=0
  · obtain ⟨i,hi⟩ := hz
    have hsum : 2^(r+p.bits.length+1) ≤ ∑ j,e j := by
      rw [←(he i).1.mp hi]
      exact Finset.single_le_sum (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i)
    have hprod : ∏ j,v j=0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
    simp only [hprod,Nat.zero_mod,if_pos hsum]
  · have hn : ∀ i,v i≠0 := by simpa only [not_exists] using hz
    have hsum : ∑ i,e i < 2^(r+p.bits.length+1) :=
      packed_log_sum_lt_flag r p e hcard (fun i => by have hh := (he i).2 (hn i);omega)
    rw [if_neg (Nat.not_le_of_lt hsum),modularPower_eq_pow_mod,max_eq_right hp]
    apply product_from_discrete_logs p g v e
    intro i
    have hv := (he i).2 (hn i)
    have hvp : v i < p := by
      rw [←hv.2]
      exact Nat.mod_lt _ (by omega)
    simpa only [Nat.mod_eq_of_lt hvp] using hv.2

end APSCounting893.Main
end Component_3

open APSCounting893.Main
theorem solution
    {ι : Type} [Fintype ι] (r p g : ℕ) (v e : ι → ℕ)
    (hp : 2 ≤ p) (hcard : Fintype.card ι ≤ 2^r)
    (he : ∀ i,(v i=0 ↔ e i=2^(r+p.bits.length+1)) ∧
      (v i≠0 → e i < p-1 ∧ g^(e i)%p=v i)) :
    (∏ i,v i)%p =
      if 2^(r+p.bits.length+1) ≤ ∑ i,e i then 0
      else modularPower g (∑ i,e i) p := by
  exact packed_log_product r p g v e hp hcard he
