-- Prove2me | solution 1 for SensitivityCampaign.paleyBounds
-- status  : ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-11-29T10:45:21.153796+00:00
-- url     : https://prove2.me/submissions/d81c2135-7e35-4969-a95c-1f3ea70b3bff

import Mathlib.Data.Nat.BitIndices
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 6000
set_option maxHeartbeats 0


-- Source module: Graph144Bits
/-! A small executable kernel for finite-set cardinalities encoded by binary masks. -/
namespace Lean214.Graph144

open scoped BigOperators

def bitsCountSlow (n b : Nat) : Nat :=
  ∑ i ∈ Finset.range n, (b.testBit i).toNat

private def byteCountTable : Array Nat :=
  #[0, 1, 1, 2, 1, 2, 2, 3, 1, 2, 2, 3, 2, 3, 3, 4, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 3, 4, 4, 5, 4, 5, 5, 6, 4, 5, 5, 6, 5, 6, 6, 7, 1, 2, 2, 3, 2, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 5, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 3, 4, 4, 5, 4, 5, 5, 6, 4, 5, 5, 6, 5, 6, 6, 7, 2, 3, 3, 4, 3, 4, 4, 5, 3, 4, 4, 5, 4, 5, 5, 6, 3, 4, 4, 5, 4, 5, 5, 6, 4, 5, 5, 6, 5, 6, 6, 7, 3, 4, 4, 5, 4, 5, 5, 6, 4, 5, 5, 6, 5, 6, 6, 7, 4, 5, 5, 6, 5, 6, 6, 7, 5, 6, 6, 7, 6, 7, 7, 8]

def byteCount (b : Nat) : Nat := byteCountTable[b % 256]!

private theorem byteCount_small : ∀ i : Fin 256,
    byteCount i.val = bitsCountSlow 8 i.val := by decide +kernel

theorem byteCount_correct (b : Nat) : byteCount b = bitsCountSlow 8 b := by
  suffices bitsCountSlow 8 (b % 256) = bitsCountSlow 8 b by
    rw [← this, ← byteCount_small ⟨b % 256,Nat.mod_lt _ (by decide)⟩]
    simp [byteCount, Nat.mod_mod]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < 8 := Finset.mem_range.mp hi
  change ((b % 2^8).testBit i).toNat = _
  rw [Nat.testBit_mod_two_pow]
  simp [hi']

def countBytes : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, b => byteCount b + countBytes k (b >>> 8)

theorem countBytes_correct (n b : Nat) : countBytes n b = bitsCountSlow (8*n) b := by
  induction n generalizing b with
  | zero => simp [countBytes, bitsCountSlow]
  | succ n ih =>
    rw [countBytes, ih, byteCount_correct]
    unfold bitsCountSlow
    have h : 8 * (n+1) = 8 + 8*n := by omega
    rw [h, Finset.sum_range_add]
    simp [Nat.testBit_shiftRight]

theorem bitsCountSlow_card (n b : Nat) :
    (Finset.filter (fun i : Nat => b.testBit i = true) (Finset.range n)).card =
      bitsCountSlow n b := by
  rw [Finset.card_filter, bitsCountSlow]
  apply Finset.sum_congr rfl
  intro i _
  cases b.testBit i <;> simp

theorem bitsCountSlow_extend (n m b : Nat) (h : b < 2^n) :
    bitsCountSlow (n+m) b = bitsCountSlow n b := by
  rw [bitsCountSlow, Finset.sum_range_add, bitsCountSlow]
  suffices (∑ i ∈ Finset.range m, (b.testBit (n+i)).toNat) = 0 by omega
  apply Finset.sum_eq_zero
  intro i _
  rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  rfl

end Lean214.Graph144


-- Source module: Graph144PaleyBase
/-! The affine symmetries and finite encodings of the Paley tournament. -/
namespace Lean214.Graph144

set_option maxRecDepth 10000
set_option maxHeartbeats 0

abbrev Paley := ZMod 2659

def squareMask : Nat := 0x30af6610c6d3a8fa4fd31db4626a05229b011ce1bd0831de87e68322afd9b3b23835aefda95f06a8754cba6eb1bc49573b9153977fe0f3b23741596934b461b7e57fb08d2246000c76789940eec6326fc0d9db0e7172d20321b8300b9a798d84f4352cf898f179d4d40012eb15e130a7a481deec8d39d32ca08a20ced2ec7495468dd01430bf7a59a6e78ac7faeabe5a9497c13e3d388aaf02171e83a5a283045baf4c2d4970af16d4bcd0a25df3eba5a3e8717bf0aaee343837c16d6a582a8a01cae189a65a102f3d7f44e9d56d1c8b48cfbaefacb34634ec8847eda1af3785728b7ffd4d46170e6e0cb53d0de4e61a62ff3e27b3fb4b1718f2464fc09b39c88fd66e191cfff9dbb4ef201581279d2d369657d13b230f80116357623156dc27289a2cd51ea9f056a408a53e3b232640abb3e981e8473ef4278c77f26bb5fa9b9d247340da0ea349cf7990af2

private def zfastPow (a : Paley) (n : Nat) : Paley :=
  Nat.binaryRec 1 (fun b _ a_n => if b then a_n * a_n * a else a_n * a_n) n

private theorem zfastPow_eq (a : Paley) (n : Nat) : zfastPow a n = a ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [zfastPow]
  | bit b n ih =>
    rw [zfastPow, Nat.binaryRec_eq _ _ (.inl (by simp)), ← zfastPow, ih]
    cases b
    · simp [Nat.bit_false, two_mul, pow_add]
    · simp [Nat.bit_true, two_mul, pow_add]

private theorem squareMask_pow_array :
    (List.range 2659).all (fun i =>
      squareMask.testBit i == decide (zfastPow (i : Paley) 1329 = 1)) = true := by
  decide +kernel

private theorem squareMask_iff (a : Paley) :
    squareMask.testBit a.val = true ↔ a ^ 1329 = 1 := by
  have h := (List.all_eq_true.mp squareMask_pow_array) a.val (List.mem_range.mpr (ZMod.val_lt a))
  simp only [ZMod.natCast_zmod_val, zfastPow_eq, beq_iff_eq] at h
  rw [h, decide_eq_true_eq]

private theorem squareMask_zero : squareMask.testBit 0 = false := by decide +kernel

private theorem squareMask_one : squareMask.testBit 1 = true := by decide +kernel

private theorem squareMask_opposite :
    (List.range 2659).all (fun i => i == 0 ||
      squareMask.testBit i != squareMask.testBit (2659-i)) = true := by
  decide +kernel

private def paleyEdge (x y : Paley) : Prop := squareMask.testBit (y-x).val = true

private instance : DecidableRel paleyEdge :=
  fun x y => inferInstanceAs (Decidable (squareMask.testBit (y-x).val = true))

def paleyOut (x : Paley) : Finset Paley := Finset.univ.filter (paleyEdge x)

private theorem mem_pOut (x y : Paley) : y ∈ paleyOut x ↔ paleyEdge x y := by
  simp [paleyOut]

theorem paleyOut_loopless (x : Paley) : x ∉ paleyOut x := by
  rw [mem_pOut]
  change ¬squareMask.testBit (x-x).val = true
  rw [sub_self, ZMod.val_zero, squareMask_zero]
  decide

theorem paleyTournament (x y : Paley) (h : x ≠ y) :
    y ∈ paleyOut x ↔ x ∉ paleyOut y := by
  let a := y-x
  have ha : a ≠ 0 := sub_ne_zero.mpr h.symm
  have hv := (ZMod.val_ne_zero a).2 ha
  have ht := (List.all_eq_true.mp squareMask_opposite) a.val (List.mem_range.mpr (ZMod.val_lt a))
  have hh : x-y = -a := by dsimp [a]; ring
  haveI : NeZero a := ⟨ha⟩
  simp only [mem_pOut, paleyEdge, ← show a = y-x from rfl, hh, ZMod.val_neg_of_ne_zero] 
  simp [hv] at ht
  cases l : squareMask.testBit a.val <;> cases r : squareMask.testBit (2659 - a.val) <;>
    simp_all

private theorem translate_edge (d x y : Paley) :
    paleyEdge (x-d) (y-d) ↔ paleyEdge x y := by
  unfold paleyEdge
  rw [show (y-d)-(x-d) = y-x by ring]

private theorem prime2659 : Nat.Prime 2659 := by decide +kernel

private def paleyUnit (a : Paley) (ha : a ≠ 0) : Paleyˣ :=
  ZMod.unitOfCoprime a.val ((prime2659.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt ((ZMod.val_pos (a := a)).2 ha) (ZMod.val_lt a))).symm)

private theorem paleyUnit_val (a : Paley) (ha : a ≠ 0) :
    (paleyUnit a ha : Paley) = a := by
  rw [paleyUnit, ZMod.coe_unitOfCoprime, ZMod.natCast_zmod_val]

def normEdge (x y : Paley) (h : x ≠ y) : Paley ≃ Paley :=
  (Equiv.subRight x).trans (Units.mulLeft (paleyUnit (y-x) (sub_ne_zero.mpr h.symm))⁻¹)

theorem normEdge_x (x y : Paley) (h : x ≠ y) : normEdge x y h x = 0 := by
  change ((paleyUnit (y-x) _ )⁻¹ : Paleyˣ).val * (x-x) = 0
  rw [sub_self,mul_zero]

theorem normEdge_y (x y : Paley) (h : x ≠ y) : normEdge x y h y = 1 := by
  change ((paleyUnit (y-x) _ )⁻¹ : Paleyˣ).val * (y-x) = 1
  conv_lhs => congr; rfl; rw [← paleyUnit_val (y-x) (sub_ne_zero.mpr h.symm)]
  exact Units.inv_mul _

theorem normEdge_mem (x y : Paley) (hn : x ≠ y) (h : y ∈ paleyOut x)
    (a b : Paley) :
    normEdge x y hn b ∈ paleyOut (normEdge x y hn a) ↔ b ∈ paleyOut a := by
  let u := paleyUnit (y-x) (sub_ne_zero.mpr hn.symm)
  have hp : (u : Paley)^1329 = 1 := by
    simpa only [u, paleyUnit_val] using
      (squareMask_iff (y-x)).mp ((mem_pOut x y).mp h)
  have hi : (↑(u⁻¹) : Paley)^1329 = 1 := by
    have hmul := congrArg (fun t : Paley => t^1329) (Units.inv_mul u)
    rwa [mul_pow, hp, mul_one, one_pow] at hmul
  simp only [mem_pOut, paleyEdge, squareMask_iff]
  change (((↑(u⁻¹) : Paley) * (b-x)) - ((↑(u⁻¹) : Paley) * (a-x)))^1329 = 1 ↔
      (b-a)^1329 = 1
  rw [show (↑(u⁻¹) : Paley) * (b-x) - (↑(u⁻¹) : Paley) * (a-x)
      = (↑(u⁻¹) : Paley) * (b-a) by ring, mul_pow, hi, one_mul]

def rotateMask (b k : Nat) : Nat :=
  ((b <<< k) ||| (b >>> (2659-k))) % 2^2659

def outMask (x : Paley) : Nat := rotateMask squareMask x.val

private theorem sqMask_lt : squareMask < 2^2659 := by decide +kernel

private theorem val_sub_reverse (x y : Paley) (h : y.val < x.val) :
    (y-x).val = 2659 - x.val + y.val := by
  have hne : x-y ≠ 0 := sub_ne_zero.mpr (fun he => by subst x; omega)
  haveI : NeZero (x-y) := ⟨hne⟩
  rw [show y-x = -(x-y) by ring, ZMod.val_neg_of_ne_zero, ZMod.val_sub (Nat.le_of_lt h)]
  have hlt := ZMod.val_lt x
  omega

private theorem testBit_outMask (x y : Paley) :
    (outMask x).testBit y.val = squareMask.testBit (y-x).val := by
  rw [outMask, rotateMask, Nat.testBit_mod_two_pow]
  simp only [ZMod.val_lt y, decide_true, Bool.true_and, Nat.testBit_or,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight]
  by_cases h : x.val ≤ y.val
  · rw [ZMod.val_sub h]
    have hh : 2659 ≤ 2659 - x.val + y.val := by omega
    have hzero := Nat.testBit_lt_two_pow (sqMask_lt.trans_le (Nat.pow_le_pow_right (by decide) hh))
    simp [h, hzero]
  · rw [val_sub_reverse x y (by omega)]
    simp [h]

theorem mem_outMask (x y : Paley) :
    y ∈ paleyOut x ↔ (outMask x).testBit y.val = true := by
  rw [testBit_outMask, mem_pOut]
  rfl

private theorem sqMask_eq_outMask_zero : outMask 0 = squareMask := by decide +kernel

theorem outMask_lt (x : Paley) : outMask x < 2^2659 := by
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem maskCount_card (s : Finset Paley) (b : Nat) (hb : b < 2^2659)
    (h : ∀ x, x ∈ s ↔ b.testBit x.val = true) :
    s.card = countBytes 333 b := by
  rw [countBytes_correct]
  change s.card = bitsCountSlow (2659+5) b
  rw [bitsCountSlow_extend 2659 5 _ hb, ← bitsCountSlow_card]
  refine Finset.card_bij (fun x _ => x.val) ?_ ?_ ?_
  · intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt a), (h a).mp ha⟩
  · intro a ha c hc hac
    exact ZMod.val_injective _ hac
  · intro i hi
    obtain ⟨hi, hm⟩ := Finset.mem_filter.mp hi
    have hv : (i : Paley).val = i := ZMod.val_cast_of_lt (Finset.mem_range.mp hi)
    exact ⟨(i : Paley), (h _).mpr (by rwa [hv]), hv⟩

theorem paleyOut_card (x : Paley) : (paleyOut x).card = 1329 := by
  calc
    _ = (paleyOut 0).card := by
      apply Finset.card_equiv (Equiv.subRight x)
      intro i
      have h := translate_edge x x i
      simpa only [Equiv.subRight_apply, sub_self, mem_pOut] using h.symm
    _ = countBytes 333 squareMask := by
      rw [← sqMask_eq_outMask_zero]
      exact maskCount_card _ _ (outMask_lt _) (mem_outMask _)
    _ = 1329 := by decide +kernel

end Lean214.Graph144


-- Source module: Graph144Caps
/-! Explicit numerical bounds for outneighborhood moments in the Paley tournament. -/
namespace Lean214.Graph144

def paleyMoment (k : Nat) : Nat :=
  match k with
  | 0 => 2659
  | 1 => 1329
  | 2 => 664
  | _ => 344

def paleyCycleCap : Nat := 1352

def momentCap (h q k : Nat) : Nat :=
  if k ≤ h-q then h.choose k * paleyMoment k / (h-q).choose k else 2659

def directCap (h q : Nat) : Nat :=
  min (2659-h) (min (momentCap h q 1) (min (momentCap h q 2) (momentCap h q 3)))

def paleyCap : Nat → Nat → Nat
  | 0, q => directCap 0 q
  | h+1, q => min (directCap (h+1) q) (paleyCap h q)

end Lean214.Graph144


-- Source module: Graph144FastBits
/-! Count large binary masks by summing their columns in base 4096.
Each column's digit sum is below 4095, so reduction modulo 4095 is exact. -/
namespace Lean214.Graph144

open scoped BigOperators

set_option maxRecDepth 12000
set_option maxHeartbeats 0

private def columnMask : Nat := 0x1001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001001

private theorem columnMask_lt : columnMask < 2^2659 := by decide +kernel

private theorem columnMask_array :
    (List.range 2659).all (fun i => columnMask.testBit i == (i % 12 == 0)) = true := by
  decide +kernel

private theorem columnMask_spec (i : Nat) :
    columnMask.testBit i = true ↔ i < 2659 ∧ i % 12 = 0 := by
  by_cases h : i < 2659
  · have htest := (List.all_eq_true.mp columnMask_array) i (List.mem_range.mpr h)
    simp [h, eq_of_beq htest]
  · have hz := Nat.testBit_lt_two_pow (columnMask_lt.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega : 2659 ≤ i)))
    simp [h,hz]

private def extractColumn (b j : Nat) : Nat := (b >>> j) &&& columnMask

def columnCount (b j : Nat) : Nat := extractColumn b j % 4095

def countColumns (b : Nat) : Nat := ∑ j ∈ Finset.range 12, columnCount b j

private theorem sum_mod_eq_card (S : Finset Nat) (h : ∀ i ∈ S, i % 12 = 0) :
    (∑ i ∈ S, 2^i) ≡ S.card [MOD 4095] := by
  induction S using Finset.induction_on with
  | empty => simp [Nat.ModEq]
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, add_comm S.card 1]
    obtain ⟨k,hk⟩ := (Nat.dvd_iff_mod_eq_zero.mpr (h a (Finset.mem_insert_self _ _)) : 12 ∣ a)
    have ha' : 2^a ≡ 1 [MOD 4095] := by
      rw [hk,pow_mul, ← one_pow k (M := Nat)]
      exact (show 2^12 ≡ 1 [MOD 4095] by decide).pow k
    exact ha'.add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private def bitPositions (b : Nat) : Finset Nat :=
  (Finset.range 2659).filter (fun i => b.testBit i = true)

@[simp] private theorem mem_bitPositions (b i : Nat) :
    i ∈ bitPositions b ↔ i < 2659 ∧ b.testBit i = true := by
  simp [bitPositions]

private theorem columnCount_spec (b j : Nat) (hb : b < 2^2659) (hj : j < 12) :
    columnCount b j = ((bitPositions b).filter (fun i => i % 12 = j)).card := by
  let c := extractColumn b j
  let S := c.bitIndices.toFinset
  have hs : ∀ i, i ∈ S ↔
      i < 2659 ∧ i % 12 = 0 ∧ b.testBit (j+i) = true := by
    intro i
    simp only [S, List.mem_toFinset, Nat.mem_bitIndices, c, extractColumn, Nat.testBit_and,
      Bool.and_eq_true, Nat.testBit_shiftRight, columnMask_spec]
    tauto
  have hscard : S.card ≤ 2659 := by
    have hsub : S ⊆ Finset.range 2659 :=
      fun i hi => Finset.mem_range.mpr ((hs i).mp hi).1
    simpa using Finset.card_le_card hsub
  have hm := sum_mod_eq_card S (fun i hi => ((hs i).mp hi).2.1)
  have htot : (∑ i ∈ S, 2^i) = c := by
    dsimp [S]
    rw [List.sum_toFinset _ Nat.bitIndices_nodup, Nat.sum_map_two_pow_bitIndices]
  rw [htot] at hm
  have hcnt : columnCount b j = S.card := by
    simpa [columnCount, c, Nat.ModEq, Nat.mod_eq_of_lt (show S.card < 4095 by omega)] using hm
  rw [hcnt]
  refine Finset.card_bij (fun i _ => j+i) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi,hm,ht⟩ := (hs i).mp hi
    have hji : j+i < 2659 := by
      by_contra! hji
      have hh := Nat.testBit_lt_two_pow (hb.trans_le (Nat.pow_le_pow_right (by decide) hji))
      simp_all
    exact Finset.mem_filter.mpr ⟨(mem_bitPositions _ _).mpr ⟨hji,ht⟩,by omega⟩
  · intro i hi t ht h
    omega
  · intro i hi
    obtain ⟨⟨hin,ht⟩,hm⟩ := Finset.mem_filter.mp hi |>.imp (mem_bitPositions _ _).mp id
    exact ⟨i-j,(hs _).mpr ⟨by omega,by omega,by simpa [show j+(i-j)=i by omega]⟩,by omega⟩

theorem countColumns_correct (b : Nat) (hb : b < 2^2659) :
    countColumns b = bitsCountSlow 2659 b := by
  rw [← bitsCountSlow_card]
  change (∑ j ∈ Finset.range 12, columnCount b j) = (bitPositions b).card
  have he : (∑ j ∈ Finset.range 12, columnCount b j) =
      ∑ j ∈ Finset.range 12, ((bitPositions b).filter (fun i => i % 12 = j)).card :=
    Finset.sum_congr rfl (fun j hj => columnCount_spec b j hb (Finset.mem_range.mp hj))
  rw [he]
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm, Finset.card_eq_sum_ones]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_eq_single (i%12)]
  · simp
  · intro j hj hne
    simp [Ne.symm hne]
  · intro hn
    exact (hn (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))).elim

end Lean214.Graph144


-- Source module: Graph144PaleyRaw
/-! Exact checks for normalized pairs and triples. -/
namespace Lean214.Graph144

set_option maxRecDepth 10000
set_option maxHeartbeats 0

def majorityMask (a b c : Nat) : Nat := a &&& b ||| a &&& c ||| b &&& c

private def checkTriple (i : Nat) : Bool :=
  let a := rotateMask squareMask 0
  let b := rotateMask squareMask 1
  let c := rotateMask squareMask i
  decide (countColumns (a &&& b &&& c) ≤ 344) &&
    (!b.testBit i || !c.testBit 0 ||
      decide (countColumns (majorityMask a b c) ≤ paleyCycleCap))

private def checkBlock (start size : Nat) : Bool :=
  (List.range size).all fun i => checkTriple (start+i)

private theorem checked0 : ((List.range 254).all fun i => checkTriple (2+i)) = true := by decide +kernel
private theorem checked1 : checkBlock 256 256 = true := by decide +kernel
private theorem checked2 : checkBlock 512 256 = true := by decide +kernel
private theorem checked3 : checkBlock 768 256 = true := by decide +kernel
private theorem checked4 : checkBlock 1024 256 = true := by decide +kernel
private theorem checked5 : checkBlock 1280 256 = true := by decide +kernel
private theorem checked6 : checkBlock 1536 256 = true := by decide +kernel
private theorem checked7 : checkBlock 1792 256 = true := by decide +kernel
private theorem checked8 : checkBlock 2048 256 = true := by decide +kernel
private theorem checked9 : checkBlock 2304 256 = true := by decide +kernel
private theorem checked10 : checkBlock 2560 99 = true := by decide +kernel

private theorem checkTriple_true {i : Nat} (hi : 2 ≤ i) (hlt : i < 2659) :
    checkTriple i = true := by
  by_cases h0 : i < 256
  · simpa only [show 2+(i-2)=i by omega] using
      (List.all_eq_true.mp checked0) (i-2) (List.mem_range.mpr (by omega))
  by_cases h1 : i < 512
  · simpa only [show 256+(i-256)=i by omega] using
      (List.all_eq_true.mp checked1) (i-256) (List.mem_range.mpr (by omega))
  by_cases h2 : i < 768
  · simpa only [show 512+(i-512)=i by omega] using
      (List.all_eq_true.mp checked2) (i-512) (List.mem_range.mpr (by omega))
  by_cases h3 : i < 1024
  · simpa only [show 768+(i-768)=i by omega] using
      (List.all_eq_true.mp checked3) (i-768) (List.mem_range.mpr (by omega))
  by_cases h4 : i < 1280
  · simpa only [show 1024+(i-1024)=i by omega] using
      (List.all_eq_true.mp checked4) (i-1024) (List.mem_range.mpr (by omega))
  by_cases h5 : i < 1536
  · simpa only [show 1280+(i-1280)=i by omega] using
      (List.all_eq_true.mp checked5) (i-1280) (List.mem_range.mpr (by omega))
  by_cases h6 : i < 1792
  · simpa only [show 1536+(i-1536)=i by omega] using
      (List.all_eq_true.mp checked6) (i-1536) (List.mem_range.mpr (by omega))
  by_cases h7 : i < 2048
  · simpa only [show 1792+(i-1792)=i by omega] using
      (List.all_eq_true.mp checked7) (i-1792) (List.mem_range.mpr (by omega))
  by_cases h8 : i < 2304
  · simpa only [show 2048+(i-2048)=i by omega] using
      (List.all_eq_true.mp checked8) (i-2048) (List.mem_range.mpr (by omega))
  by_cases h9 : i < 2560
  · simpa only [show 2304+(i-2304)=i by omega] using
      (List.all_eq_true.mp checked9) (i-2304) (List.mem_range.mpr (by omega))
  simpa only [show 2560+(i-2560)=i by omega] using
      (List.all_eq_true.mp checked10) (i-2560) (List.mem_range.mpr (by omega))

theorem pair_count_check : countColumns (outMask 0 &&& outMask 1) = 664 := by
  decide +kernel

theorem normalized_triples (z : Paley) (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    countColumns (outMask 0 &&& outMask 1 &&& outMask z) ≤ 344 ∧
      (z ∈ paleyOut 1 → 0 ∈ paleyOut z →
        countColumns (majorityMask (outMask 0) (outMask 1) (outMask z)) ≤ paleyCycleCap) := by
  have h0 : z.val ≠ 0 := (ZMod.val_ne_zero z).mpr hz0
  have h1 : z.val ≠ 1 := fun h => hz1 ((ZMod.val_eq_one (by decide) z).mp h)
  have ht := checkTriple_true (i := z.val) (by omega) (ZMod.val_lt z)
  have hv1 : (1 : Paley).val = 1 := ZMod.val_one_eq_one_mod 2659
  change (decide (countColumns (rotateMask squareMask 0 &&& rotateMask squareMask 1
      &&& rotateMask squareMask z.val) ≤ 344) &&
    (!((rotateMask squareMask 1).testBit z.val) || !((rotateMask squareMask z.val).testBit 0) ||
       decide (countColumns (majorityMask (rotateMask squareMask 0) (rotateMask squareMask 1)
        (rotateMask squareMask z.val)) ≤ paleyCycleCap))) = true at ht
  rw [Bool.and_eq_true] at ht
  constructor
  · simpa only [outMask, ZMod.val_zero, hv1, decide_eq_true_eq] using ht.1
  · intro ha hb
    have ha := (mem_outMask _ _).mp ha
    have hb := (mem_outMask _ _).mp hb
    simp only [outMask, ZMod.val_zero, hv1] at ha hb
    simpa only [outMask, ZMod.val_zero, hv1, ha, hb, Bool.not_true, Bool.false_or,
      decide_eq_true_eq] using ht.2

end Lean214.Graph144


-- Source module: Graph144PaleyMoments
/-! Double counting bounds the rows that point at few elements of a fixed set. -/
namespace Lean214.Graph144

open scoped BigOperators

def commonOut (H : Finset Paley) : Finset Paley :=
  Finset.univ.filter fun v => ∀ w ∈ H, v ∈ paleyOut w

@[simp] theorem mem_commonOut (v : Paley) (H : Finset Paley) :
    v ∈ commonOut H ↔ ∀ w ∈ H, v ∈ paleyOut w := by
  simp [commonOut]

def prefixRows (H : Finset Paley) (q : Nat) : Finset Paley :=
  Finset.univ.filter fun v => v ∉ H ∧ (paleyOut v ∩ H).card ≤ q

@[simp] theorem mem_prefixRows (v : Paley) (H : Finset Paley) (q : Nat) :
    v ∈ prefixRows H q ↔ v ∉ H ∧ (paleyOut v ∩ H).card ≤ q := by
  simp [prefixRows]

def inFrom (H : Finset Paley) (v : Paley) : Finset Paley :=
  H.filter fun w => v ∈ paleyOut w

theorem inFrom_count (H : Finset Paley) {v : Paley} (hv : v ∉ H) :
    (inFrom H v).card + (paleyOut v ∩ H).card = H.card := by
  have he : (H.filter fun w => ¬v ∈ paleyOut w) = paleyOut v ∩ H := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_inter]
    constructor
    · intro h
      have hn : v ≠ w := fun he => hv (he ▸ h.1)
      exact ⟨(paleyTournament v w hn).mpr h.2,h.1⟩
    · intro h
      have hn : v ≠ w := fun he => hv (he ▸ h.2)
      exact ⟨h.2,(paleyTournament v w hn).mp h.1⟩
  rw [inFrom, ← he, Finset.card_filter_add_card_filter_not]

private theorem prefixRows_moment (H : Finset Paley) (q k : Nat)
    (hm : ∀ U : Finset Paley, U.card = k → (commonOut U).card ≤ paleyMoment k) :
    (prefixRows H q).card * (H.card-q).choose k ≤ H.card.choose k * paleyMoment k := by
  let V := prefixRows H q
  let T := H.powersetCard k
  have hsets (v : Paley) :
      (inFrom H v).powersetCard k = T.filter (fun U => ∀ w ∈ U, v ∈ paleyOut w) := by
    ext U
    simp only [T, Finset.mem_powersetCard, Finset.mem_filter, inFrom]
    constructor
    · rintro ⟨hs,hk⟩
      exact ⟨⟨fun w hw => (Finset.mem_filter.mp (hs hw)).1,hk⟩,
        fun w hw => (Finset.mem_filter.mp (hs hw)).2⟩
    · rintro ⟨⟨hs,hk⟩, hv⟩
      exact ⟨fun w hw => Finset.mem_filter.mpr ⟨hs hw,hv w hw⟩,hk⟩
  calc
    (prefixRows H q).card * (H.card-q).choose k =
      ∑ _ ∈ V, (H.card-q).choose k := by simp [V]
    _ ≤ ∑ v ∈ V, (inFrom H v).card.choose k := by
      apply Finset.sum_le_sum
      intro v hv
      obtain ⟨ho,hq⟩ := (mem_prefixRows v H q).mp hv
      have hc := inFrom_count H ho
      exact Nat.choose_le_choose k (by omega)
    _ ≤ ∑ v : Paley, (inFrom H v).card.choose k :=
      Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = ∑ v : Paley, ∑ U ∈ T, if ∀ w ∈ U, v ∈ paleyOut w then 1 else 0 := by
      simp_rw [← Finset.card_powersetCard, hsets, Finset.card_filter]
    _ = ∑ U ∈ T, (commonOut U).card := by
      rw [Finset.sum_comm]
      simp only [commonOut, Finset.card_filter]
    _ ≤ ∑ _ ∈ T, paleyMoment k :=
      Finset.sum_le_sum fun U hU => hm U (Finset.mem_powersetCard.mp hU).2
    _ = H.card.choose k * paleyMoment k := by
      simp [T, Finset.card_powersetCard]

private theorem prefixRows_complement (H : Finset Paley) (q : Nat) :
    (prefixRows H q).card ≤ 2659-H.card := by
  have hs : prefixRows H q ⊆ (Finset.univ : Finset Paley) \ H := by
    intro v hv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ((mem_prefixRows v H q).mp hv).1⟩
  simpa [Finset.card_sdiff_of_subset (Finset.subset_univ H), ZMod.card] using Finset.card_le_card hs

private theorem prefixRows_direct (H : Finset Paley) (q : Nat)
    (hm : ∀ U : Finset Paley, U.card ≤ 3 → (commonOut U).card ≤ paleyMoment U.card) :
    (prefixRows H q).card ≤ directCap H.card q := by
  have each (k : Nat) (hk : k ≤ 3) :
      (prefixRows H q).card ≤ momentCap H.card q k := by
    unfold momentCap
    split
    · rename_i hi
      apply (Nat.le_div_iff_mul_le (Nat.choose_pos hi)).mpr
      exact prefixRows_moment H q k (fun U e => e ▸ hm U (e.symm ▸ hk))
    · exact (prefixRows_complement H q).trans (Nat.sub_le _ _)
  exact le_min (prefixRows_complement H q)
    (le_min (each 1 (by decide)) (le_min (each 2 (by decide)) (each 3 (by decide))))

theorem prefixRows_mono {S H : Finset Paley} (h : S ⊆ H) (q : Nat) :
    prefixRows H q ⊆ prefixRows S q := by
  intro v hv
  obtain ⟨ho,hq⟩ := (mem_prefixRows v H q).mp hv
  apply (mem_prefixRows v S q).mpr
  refine ⟨fun hs => ho (h hs),?_⟩
  apply le_trans (Finset.card_le_card _) hq
  intro w hw
  exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,h (Finset.mem_inter.mp hw).2⟩

theorem prefixRows_bound_of_moments (H : Finset Paley) (q : Nat)
    (hm : ∀ U : Finset Paley, U.card ≤ 3 → (commonOut U).card ≤ paleyMoment U.card) :
    (prefixRows H q).card ≤ paleyCap H.card q := by
  generalize hh : H.card = n
  induction n generalizing H with
  | zero =>
    have h := prefixRows_direct H q hm
    simpa [hh,paleyCap] using h
  | succ k ih =>
    obtain ⟨S, hs, hsc⟩ := Finset.exists_subset_card_eq (show k ≤ H.card by omega)
    have h1 := prefixRows_direct H q hm
    rw [hh] at h1
    exact le_min h1 ((Finset.card_le_card (prefixRows_mono hs q)).trans (ih S hsc))

end Lean214.Graph144


-- Source module: Graph144Paley
/-! Neighborhood bounds for the order-2659 Paley tournament. -/
namespace Lean214.Graph144

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem maskCount_columns (s : Finset Paley) (b : Nat) (hb : b < 2^2659)
    (h : ∀ x, x ∈ s ↔ b.testBit x.val = true) : s.card = countColumns b := by
  rw [countColumns_correct _ hb, maskCount_card s b hb h, countBytes_correct]
  exact bitsCountSlow_extend 2659 5 b hb

private theorem twoMasks_count (x y : Paley) :
    (paleyOut x ∩ paleyOut y).card = countColumns (outMask x &&& outMask y) := by
  apply maskCount_columns _ _ (Nat.and_lt_two_pow _ (outMask_lt _))
  intro i
  simp [Finset.mem_inter, mem_outMask x i, mem_outMask y i]

private theorem threeMasks_count (x y z : Paley) :
    ((paleyOut x ∩ paleyOut y) ∩ paleyOut z).card =
      countColumns (outMask x &&& outMask y &&& outMask z) := by
  apply maskCount_columns _ _ (Nat.and_lt_two_pow _ (outMask_lt _))
  intro i
  simp [Finset.mem_inter, mem_outMask x i, mem_outMask y i, mem_outMask z i, and_assoc]

private theorem orient {x y : Paley} (h : x ≠ y) :
    y ∈ paleyOut x ∨ x ∈ paleyOut y := by
  by_cases hs : y ∈ paleyOut x
  · exact Or.inl hs
  · exact Or.inr (Classical.not_not.mp (fun hn => hs ((paleyTournament x y h).mpr hn)))

theorem paleyPair_common (x y : Paley) (h : x ≠ y) :
    (paleyOut x ∩ paleyOut y).card = 664 := by
  have step (a b : Paley) (hn : a ≠ b) (hab : b ∈ paleyOut a) :
      (paleyOut a ∩ paleyOut b).card = 664 := by
    calc
      _ = (paleyOut 0 ∩ paleyOut 1).card := by
        apply Finset.card_equiv (normEdge a b hn)
        intro i
        simp only [Finset.mem_inter, ← normEdge_x a b hn, ← normEdge_y a b hn,
          normEdge_mem a b hn hab]
      _ = _ := by rw [twoMasks_count, pair_count_check]
  rcases orient h with hxy|hyx
  · exact step x y h hxy
  · simpa [Finset.inter_comm] using step y x h.symm hyx

theorem paleyTriple_common (x y z : Paley) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ((paleyOut x ∩ paleyOut y) ∩ paleyOut z).card ≤ 344 := by
  have step (a b : Paley) (hn : a ≠ b) (ha : a ≠ z) (hb : b ≠ z)
      (hab : b ∈ paleyOut a) :
      ((paleyOut a ∩ paleyOut b) ∩ paleyOut z).card ≤ 344 := by
    let e := normEdge a b hn
    have nz0 : e z ≠ 0 := fun h => ha.symm (e.injective (h.trans (normEdge_x a b hn).symm))
    have nz1 : e z ≠ 1 := fun h => hb.symm (e.injective (h.trans (normEdge_y a b hn).symm))
    calc
      _ = ((paleyOut 0 ∩ paleyOut 1) ∩ paleyOut (e z)).card := by
        apply Finset.card_equiv e
        intro i
        simp only [Finset.mem_inter, e, ← normEdge_x a b hn, ← normEdge_y a b hn,
          normEdge_mem a b hn hab]
      _ ≤ _ := by rw [threeMasks_count]; exact (normalized_triples (e z) nz0 nz1).1
  rcases orient hxy with ha|hb
  · exact step x y hxy hxz hyz ha
  · simpa [Finset.inter_comm (s₁ := paleyOut y) (s₂ := paleyOut x)] using
      step y x hxy.symm hyz hxz hb

theorem commonOut_moments (H : Finset Paley) (h : H.card ≤ 3) :
    (commonOut H).card ≤ paleyMoment H.card := by
  have hc : H.card = 0 ∨ H.card = 1 ∨ H.card = 2 ∨ H.card = 3 := by omega
  rcases hc with hz|h1|h2|h3
  · rw [Finset.card_eq_zero.mp hz]
    simp [commonOut, paleyMoment, ZMod.card]
  · obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp h1
    have he : commonOut {x} = paleyOut x := by ext i; simp
    rw [he, paleyOut_card, h1]
    rfl
  · obtain ⟨x,y,hxy,rfl⟩ := Finset.card_eq_two.mp h2
    have he : commonOut {x,y} = paleyOut x ∩ paleyOut y := by ext i; simp
    rw [he, paleyPair_common x y hxy, h2]
    rfl
  · obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp h3
    have he : commonOut {x,y,z} = (paleyOut x ∩ paleyOut y) ∩ paleyOut z := by
      ext i
      simp [and_assoc]
    rw [he, h3]
    exact paleyTriple_common x y z hxy hxz hyz

theorem paleyPrefixCap_bound (H : Finset Paley) (q : Nat) :
    (prefixRows H q).card ≤ paleyCap H.card q :=
  prefixRows_bound_of_moments H q commonOut_moments

private def majority (x y z : Paley) : Finset Paley :=
  (paleyOut x ∩ paleyOut y) ∪ (paleyOut x ∩ paleyOut z) ∪ (paleyOut y ∩ paleyOut z)

private theorem maskMajority_count (x y z : Paley) :
    (majority x y z).card = countColumns (majorityMask (outMask x) (outMask y) (outMask z)) := by
  apply maskCount_columns
  · exact Nat.or_lt_two_pow
      (Nat.or_lt_two_pow (Nat.and_lt_two_pow _ (outMask_lt _)) (Nat.and_lt_two_pow _ (outMask_lt _)))
      (Nat.and_lt_two_pow _ (outMask_lt _))
  · intro i
    simp [majority, majorityMask, mem_outMask x i, mem_outMask y i, mem_outMask z i, or_assoc]

private theorem cycle_majority (x y z : Paley) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (ha : y ∈ paleyOut x) (hb : z ∈ paleyOut y) (hc : x ∈ paleyOut z) :
    (majority x y z).card ≤ paleyCycleCap := by
  let e := normEdge x y hxy
  have nz0 : e z ≠ 0 := fun h => hxz.symm (e.injective (h.trans (normEdge_x x y hxy).symm))
  have nz1 : e z ≠ 1 := fun h => hyz.symm (e.injective (h.trans (normEdge_y x y hxy).symm))
  have hb' : e z ∈ paleyOut 1 := by
    rw [← normEdge_y x y hxy]
    exact (normEdge_mem x y hxy ha y z).mpr hb
  have hc' : 0 ∈ paleyOut (e z) := by
    rw [← normEdge_x x y hxy]
    exact (normEdge_mem x y hxy ha z x).mpr hc
  calc
    _ = (majority 0 1 (e z)).card := by
      apply Finset.card_equiv e
      intro i
      simp only [majority, Finset.mem_inter, Finset.mem_union, e, ← normEdge_x x y hxy,
        ← normEdge_y x y hxy, normEdge_mem x y hxy ha]
    _ ≤ _ := by rw [maskMajority_count]; exact (normalized_triples (e z) nz0 nz1).2 hb' hc'

private theorem prefix_three_subset_majority (x y z : Paley) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    prefixRows {x,y,z} 1 ⊆ majority x y z := by
  intro v hv
  have hc : ({x,y,z} : Finset Paley).card = 3 :=
    Finset.card_eq_three.mpr ⟨x,y,z,hxy,hxz,hyz,rfl⟩
  obtain ⟨ho,hq⟩ := (mem_prefixRows _ _ _).mp hv
  have he := inFrom_count {x,y,z} ho
  rw [hc] at he
  obtain ⟨a,ha,b,hb,hn⟩ := Finset.one_lt_card.mp
    (show 1 < (inFrom {x,y,z} v).card by omega)
  simp only [inFrom, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at ha hb
  simp only [majority, Finset.mem_union, Finset.mem_inter]
  rcases ha.1 with rfl|rfl|rfl <;> rcases hb.1 with rfl|rfl|rfl
  · exact (hn rfl).elim
  · exact Or.inl (Or.inl ⟨ha.2,hb.2⟩)
  · exact Or.inl (Or.inr ⟨ha.2,hb.2⟩)
  · exact Or.inl (Or.inl ⟨hb.2,ha.2⟩)
  · exact (hn rfl).elim
  · exact Or.inr ⟨ha.2,hb.2⟩
  · exact Or.inl (Or.inr ⟨hb.2,ha.2⟩)
  · exact Or.inr ⟨hb.2,ha.2⟩
  · exact (hn rfl).elim

theorem paleyCycleCap_bound (H : Finset Paley) (hc : H.card = 3)
    (hout : ∀ v ∈ H, (paleyOut v ∩ H).card ≤ 1) :
    (prefixRows H 1).card ≤ paleyCycleCap := by
  obtain ⟨x,y,z,hxy,hxz,hyz,rfl⟩ := Finset.card_eq_three.mp hc
  have step (x y z : Paley) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
      (hout : ∀ v ∈ ({x,y,z} : Finset Paley), (paleyOut v ∩ {x,y,z}).card ≤ 1)
      (ha : y ∈ paleyOut x) : (prefixRows {x,y,z} 1).card ≤ paleyCycleCap := by
    have hnot1 : z ∉ paleyOut x := by
      intro hz
      apply hyz
      apply (Finset.card_le_one.mp (hout x (by simp))) y (Finset.mem_inter.mpr ⟨ha, by simp⟩) z
      exact Finset.mem_inter.mpr ⟨hz, by simp⟩
    have hcz : x ∈ paleyOut z := (paleyTournament z x hxz.symm).mpr hnot1
    have hnot2 : y ∉ paleyOut z := by
      intro hy
      apply hxy
      apply (Finset.card_le_one.mp (hout z (by simp))) x (Finset.mem_inter.mpr ⟨hcz, by simp⟩) y
      exact Finset.mem_inter.mpr ⟨hy, by simp⟩
    have hb : z ∈ paleyOut y := (paleyTournament y z hyz).mpr hnot2
    exact (Finset.card_le_card (prefix_three_subset_majority x y z hxy hxz hyz)).trans
      (cycle_majority x y z hxy hxz hyz ha hb hcz)
  rcases orient hxy with ha|hb
  · exact step x y z hxy hxz hyz hout ha
  · rw [Finset.insert_comm] at hout ⊢
    exact step y x z hxy.symm hyz hxz hout hb

end Lean214.Graph144


-- Source module: AuxPaleyBounds
open Lean214.Graph144

theorem solution
    (out : ZMod 2659 → Finset (ZMod 2659))
    (given : ∀ x y, y ∈ out x ↔
      (0x30af6610c6d3a8fa4fd31db4626a05229b011ce1bd0831de87e68322afd9b3b23835aefda95f06a8754cba6eb1bc49573b9153977fe0f3b23741596934b461b7e57fb08d2246000c76789940eec6326fc0d9db0e7172d20321b8300b9a798d84f4352cf898f179d4d40012eb15e130a7a481deec8d39d32ca08a20ced2ec7495468dd01430bf7a59a6e78ac7faeabe5a9497c13e3d388aaf02171e83a5a283045baf4c2d4970af16d4bcd0a25df3eba5a3e8717bf0aaee343837c16d6a582a8a01cae189a65a102f3d7f44e9d56d1c8b48cfbaefacb34634ec8847eda1af3785728b7ffd4d46170e6e0cb53d0de4e61a62ff3e27b3fb4b1718f2464fc09b39c88fd66e191cfff9dbb4ef201581279d2d369657d13b230f80116357623156dc27289a2cd51ea9f056a408a53e3b232640abb3e981e8473ef4278c77f26bb5fa9b9d247340da0ea349cf7990af2 : Nat).testBit (y-x).val = true) :
    (∀ v, v ∉ out v) ∧
    (∀ v, (out v).card = 1329) ∧
    (∀ x y, x ≠ y → (y ∈ out x ↔ x ∉ out y)) ∧
    (∀ H : Finset (ZMod 2659), H.card ≤ 3 →
      (Finset.univ.filter (fun v => ∀ w ∈ H, v ∈ out w)).card ≤
        (match H.card with | 0 => 2659 | 1 => 1329 | 2 => 664 | _ => 344)) ∧
    (∀ H : Finset (ZMod 2659), H.card = 3 →
      (∀ v ∈ H, (out v ∩ H).card ≤ 1) →
      (Finset.univ.filter (fun v => v ∉ H ∧ (out v ∩ H).card ≤ 1)).card ≤ 1352) := by
  have he : out = paleyOut := by
    funext x
    ext y
    apply (given x y).trans
    unfold paleyOut
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  subst out
  exact ⟨paleyOut_loopless, paleyOut_card, paleyTournament,
    commonOut_moments, paleyCycleCap_bound⟩


#print axioms solution
