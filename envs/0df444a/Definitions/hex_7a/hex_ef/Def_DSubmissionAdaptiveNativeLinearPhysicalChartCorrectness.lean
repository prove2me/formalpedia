-- Prove2me | Definitions.hex_7a.hex_ef.Def_DSubmissionAdaptiveNativeLinearPhysicalChartCorrectness
-- name    : DSubmissionAdaptiveNativeLinearPhysicalChartCorrectness
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T18:55:19.003739+00:00
-- url     : https://prove2.me/theorems/7aefdf61-902b-543a-bba9-c0728e8391a9
-- title:
--   D module Submission.AdaptiveNative.LinearPhysicalChartCorrectness
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_a2.hex_cb.Def_DSubmissionAdaptiveNativeLinearPhysicalRouteRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The physical free endpoint representative and its Walsh phase

The packed endpoint is read in canonical order. The packed covector has one
bit per surviving outside-prefix column, in ascending order with the pivot
removed. These two masks determine the canonical image of every adapted
representative, including its low-frequency sign.
-/

namespace AdaptiveDFT.LinearPhysicalChartCorrectness
open AdaptiveLabelFrames (Bit unit)
open LinearPhysicalChartsRAM (Layout insertZero scalar representative align)
open MiddleGaugeTableRAM (parity)
open Finset
noncomputable section

def bit (w j : ℕ) : Bit := if w.testBit j then 1 else 0
theorem first (w : ℕ) : bit w 0=((w%2:ℕ):Bit) := by
  rcases Nat.mod_two_eq_zero_or_one w with h|h <;> simp [bit,Nat.testBit_eq_decide_div_mod_eq,h]
theorem next (w j : ℕ) : bit w (j+1)=bit (w/2) j := by simp [bit,Nat.testBit_div_two]
theorem bit_xor (w z j : ℕ) : bit (w ^^^ z) j=bit w j+bit z j := by
  cases h : w.testBit j <;> cases k : z.testBit j <;> simp [bit,h,k,CharTwo.add_self_eq_zero]

theorem parity_eq_dot (n x y : ℕ) (hx : x<2^n) : (parity x y:Bit) = ∑ j : Fin n, bit x j * bit y j := by
  induction n generalizing x y with
  | zero => have hz : x=0 := by simpa using hx
            simp [hz,parity]
  | succ n ih =>
    have hx' : x/2<2^n := by rw [pow_succ] at hx; omega
    rw [MiddleGaugeTableRAM.parity_step,ZMod.natCast_mod,Nat.cast_add,Nat.cast_mul,
      ih (x/2) (y/2) hx',Fin.sum_univ_succ]
    simp only [Fin.val_zero,first,Fin.val_succ,next,add_comm]

def pivot (l : Layout) : Fin l.d := ⟨l.h+l.r,by dsimp [Layout.d]; omega⟩
def slotN (l : Layout) (j : ℕ) := l.h + if j<l.r then j else j+1

def slot (l : Layout) (j : Fin (l.r+l.tailBits)) : Fin l.d := ⟨slotN l j,by
  dsimp [slotN,Layout.d]; split <;> have := j.isLt <;> omega⟩
theorem slot_inj (l : Layout) : Function.Injective (slot l) := by
  intro j k h
  have he := congrArg Fin.val h
  change slotN l j=slotN l k at he
  dsimp [slotN] at he
  split at he <;> split at he <;> apply Fin.ext <;> omega

def spine (l : Layout) (q : ℕ) := l.F*insertZero l.R q
theorem spine_bit (l : Layout) (q i : ℕ) :
    bit (spine l q) i = if i<l.h then 0 else if i<l.h+l.r then bit q (i-l.h)
      else if i=l.h+l.r then 0 else bit q (i-l.h-1) := by
  dsimp only [bit,spine,Layout.F,Layout.R,insertZero]
  rw [Nat.testBit_two_pow_mul]
  by_cases h1 : i<l.h
  · simp [h1,show ¬ l.h ≤ i by omega]
  simp only [if_neg h1,show i≥l.h by omega,decide_true,Bool.true_and]
  rw [Nat.add_comm,Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
  by_cases h2 : i<l.h+l.r
  · simp [h2,show i-l.h<l.r by omega]
  simp only [if_neg h2,if_neg (show ¬ i-l.h<l.r by omega)]
  rw [show 2*(q/2^l.r) = 2^1*(q/2^l.r) by simp,Nat.testBit_two_pow_mul,Nat.testBit_div_two_pow]
  by_cases h3 : i=l.h+l.r
  · simp [h3]
  · simp [h3,show i-l.h-l.r≥1 by omega,show i-l.h-l.r-1+l.r=i-l.h-1 by omega]

theorem spine_slot (l : Layout) (q : ℕ) (j : Fin (l.r+l.tailBits)) : bit (spine l q) (slot l j)=bit q j := by
  rw [spine_bit]
  dsimp only [slot,slotN]
  by_cases hj : (j:ℕ)<l.r <;> simp only [hj,ite_true,ite_false]
  all_goals split_ifs <;> congr 1 <;> omega

/-- Reinsert the unused prefix and pivot as zeros, in physical canonical order. -/
def survivor (l : Layout) (q : ℕ) : LinearAdaptedPivot.Rest (pivot l) :=
  ⟨fun j => bit (spine l q) j, by change bit (spine l q) (l.h+l.r)=0; simp [spine_bit]⟩

theorem survivor_sum (l : Layout) (q : ℕ) :
    (survivor l q).val = ∑ j : Fin (l.r+l.tailBits), bit q j • unit (slot l j) := by
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,unit,mul_ite,mul_one,mul_zero]
  change bit (spine l q) i = _
  by_cases hh : ∃ j, slot l j=i
  · obtain ⟨j,rfl⟩ := hh
    rw [spine_slot]; simp [Function.Injective.eq_iff (slot_inj l)]
  · have hz (j : Fin (l.r+l.tailBits)) : i≠slot l j := fun e => hh ⟨j,e.symm⟩
    simp only [if_neg (hz _),sum_const_zero]
    rw [spine_bit]
    split_ifs with h1 h2 h3
    · rfl
    · exfalso
      let j : Fin (l.r+l.tailBits) := ⟨i-l.h,by omega⟩
      apply hh ⟨j,Fin.ext ?_⟩
      dsimp [j,slot,slotN]; split <;> omega
    · rfl
    · exfalso
      have hi := i.isLt
      dsimp [Layout.d] at hi
      let j : Fin (l.r+l.tailBits) := ⟨i-l.h-1,by omega⟩
      apply hh ⟨j,Fin.ext ?_⟩
      dsimp [j,slot,slotN]; split <;> omega

variable {E : Type*} [AddCommGroup E] [Module Bit E]

/-- The two masks contain only canonical endpoint coefficients and the endpoint
covector evaluated on the surviving canonical columns. -/
structure Encodes (l : Layout) (B : (Fin l.d → Bit) ≃ₗ[Bit] E) (v : E) (c : E →ₗ[Bit] Bit) : Prop where
  endpoint : ∀ j : Fin l.d, bit l.endpoint j = B.symm v j
  covector : ∀ j : Fin (l.r+l.tailBits), bit l.covector j = c (B (unit (slot l j)))

/-- Read the synthesised adapted representative in canonical coordinates. The
physical XOR word has exactly those coordinates, for every occupied input. -/
theorem representative_eq {l : Layout} (B : (Fin l.d → Bit) ≃ₗ[Bit] E) (v : E) (c : E →ₗ[Bit] Bit)
    (e : Encodes l B v c) {i : ℕ} (hi : i<l.N) :
    let q := i/2/l.F
    let z := survivor l q
    (fun j : Fin l.d => bit (representative l.F l.R l.endpoint l.covector i) j) =
      B.symm (LinearAdaptedPivot.synth B v c (pivot l) (((i%2:ℕ):Bit),z)) := by
  intro q z
  have hq : q<2^(l.r+l.tailBits) := by
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos l.h)).mpr
    apply (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr
    simpa [Layout.size_formula,pow_add,Layout.R,Layout.F,mul_assoc,mul_comm,mul_left_comm] using hi
  have hc : (parity q l.covector:Bit)=c (B z.val) := by
    rw [parity_eq_dot _ q _ hq]
    change _=c (B (survivor l q).val)
    rw [survivor_sum,map_sum,map_sum]
    simp only [map_smul,smul_eq_mul,e.covector]
  let s := scalar l.F l.covector i
  have hs : (s:Bit)=((i%2:ℕ):Bit)+c (B z.val) := by
    change (((i%2+parity q l.covector)%2:ℕ):Bit)=_
    rw [ZMod.natCast_mod,Nat.cast_add,hc]
  rw [LinearPhysicalChartsRAM.canonical_representative]
  funext j
  change bit (spine l q ^^^ s*l.endpoint) j=bit (spine l q) j+ _
  rw [bit_xor,←hs]
  have h01 := Nat.mod_two_eq_zero_or_one (i%2+parity q l.covector)
  change s=0 ∨ s=1 at h01
  rcases h01 with h|h
  · simp [h,bit]
  · simp [h,e.endpoint]

/-- The sign of the materialized half-row is the additive Walsh character
at the true representative, restricted to the transformed frequency prefix. -/
theorem phase_eq {l : Layout} (B : (Fin l.d → Bit) ≃ₗ[Bit] E) (v : E) (c : E →ₗ[Bit] Bit)
    (e : Encodes l B v c) {i : ℕ} (hi : i<l.N) :
    let C := B.symm (LinearAdaptedPivot.synth B v c (pivot l) (((i%2:ℕ):Bit),survivor l (i/2/l.F)))
    ((align l.F l.R l.endpoint l.covector i).2 : Bit) =
      ∑ j : Fin l.h, bit (i/2%l.F) j * C ⟨j,by have := j.isLt; dsimp [Layout.d]; omega⟩ := by
  intro C
  rw [show (align l.F l.R l.endpoint l.covector i).2 = parity (i/2%l.F) ((representative l.F l.R l.endpoint l.covector i)%l.F) from rfl,
    parity_eq_dot l.h (i/2%l.F) _ (show i/2%l.F<2^l.h from Nat.mod_lt _ (Nat.two_pow_pos l.h))]
  apply sum_congr rfl
  intro j _
  congr 1
  let t : Fin l.d := ⟨j,by have := j.isLt; dsimp [Layout.d]; omega⟩
  have h := congrFun (representative_eq B v c e hi) t
  change bit ((representative l.F l.R l.endpoint l.covector i)%l.F) j=C t
  calc
    _ = bit (representative l.F l.R l.endpoint l.covector i) j  := by
      unfold bit
      have hz : ((representative l.F l.R l.endpoint l.covector i)%l.F).testBit j = (representative l.F l.R l.endpoint l.covector i).testBit j := by
        exact (Nat.testBit_mod_two_pow _ _ _).trans (by simp [j.isLt])
      rw [hz]
    _ = C t := h

/-- Abstract Walsh exponent for the prefix frequency of one adapted input. -/
def shiftPhase (l : Layout) (B : (Fin l.d → Bit) ≃ₗ[Bit] E) (v : E) (c : E →ₗ[Bit] Bit) (a : ℕ) : Bit :=
  let z := survivor l (a/2/l.F)
  let C := B.symm (LinearAdaptedPivot.synth B v c (pivot l) (((a%2:ℕ):Bit),z))
  ∑ j : Fin l.h, bit (a/2%l.F) j * C ⟨j,by have := j.isLt; dsimp [Layout.d]; omega⟩

open LinearPhysicalRouteRAM OAI.PowerSaving.RAM in
/-- The executable physical digit uses the sum of both representative phases
and the head-bit pairing, with the two spectator words left in their own halves. -/
theorem compiled_digit_phase (s : Shape) (hv : s.chart.Valid) (B : (Fin s.chart.d → Bit) ≃ₗ[Bit] E)
    (v : E) (c : E →ₗ[Bit] Bit) (e : Encodes s.chart B v c) {x y : ℕ} (hx : x<s.span) (hy : y<s.span) :
    (((run compileDigit (s.words,s.chart.words)).val.look (join s.span x y) (0,0)).2 : Bit) =
      shiftPhase s.chart B v c (active s.J s.K x) + shiftPhase s.chart B v c (active s.J s.K y) +
        ((x/s.J%2:ℕ):Bit)*((y/s.J%2:ℕ):Bit) := by
  have hx' := phase_eq B v c e (active_lt s hx)
  have hy' := phase_eq B v c e (active_lt s hy)
  rw [compileDigit_at s hv hx hy,ZMod.natCast_mod,Nat.cast_add,Nat.cast_add,Nat.cast_mul]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) hx' hy') rfl

end
end AdaptiveDFT.LinearPhysicalChartCorrectness


