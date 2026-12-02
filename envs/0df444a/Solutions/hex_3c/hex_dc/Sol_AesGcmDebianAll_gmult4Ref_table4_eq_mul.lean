-- Prove2me | solution 1 for AesGcmDebianAll.gmult4Ref_table4_eq_mul
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:38:18.606371+00:00
-- url     : https://prove2.me/submissions/42e3c3c2-099e-4943-a4ee-05f98f73cf69

import Definitions.hex_6f.hex_9e.Def_AesGcmDebianAll_Math
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Conv
import Mathlib.Data.List.Induction

section
section
set_option autoImplicit false
namespace AesGcmDebianAll
open AesGcmDebian Sp80038D

/-- one halving step of `X • Y` -/
def mulx (v : BitVec 128) : BitVec 128 := if v.getLsbD 0 then (v >>> 1) ^^^ R else v >>> 1

theorem xl {w : Nat} (a b c : BitVec w) : a ^^^ (b ^^^ c) = b ^^^ (a ^^^ c) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm a b, BitVec.xor_assoc]

theorem mulx_xor (a b : BitVec 128) : mulx (a ^^^ b) = mulx a ^^^ mulx b := by
  unfold mulx
  have : ((a ^^^ b) >>> 1) = (a >>> 1) ^^^ (b >>> 1) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_ushiftRight]
  rw [this]
  simp only [BitVec.getLsbD_xor]
  have key : ∀ (c d : Bool) (x y : BitVec 128), (if c ^^ d then x ^^^ y ^^^ R else x ^^^ y) =
      ((if c then x ^^^ R else x) ^^^ (if d then y ^^^ R else y)) := by
    intro c d x y
    apply (fun h => h)
    cases c <;> cases d <;> simp <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_xor];
     cases R.getLsbD i <;> cases x.getLsbD i <;> cases y.getLsbD i <;> rfl)
  exact key _ _ _ _

theorem mulx_zero : mulx 0 = 0 := by simp [mulx]

theorem mulx_iter_xor (n : Nat) (a b : BitVec 128) :
    mulx^[n] (a ^^^ b) = mulx^[n] a ^^^ mulx^[n] b := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, mulx_xor, ih]

theorem mulx_iter_zero (n : Nat) : mulx^[n] 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, mulx_zero, ih]

/-- partial sums of `X • Y` -/
def Asum (X Y : BitVec 128) : Nat → BitVec 128
  | 0 => 0
  | n + 1 => Asum X Y n ^^^ (if X.getMsbD n then mulx^[n] Y else 0)

theorem mul_fold (X : BitVec 128) (n : Nat) (z v : BitVec 128) :
    (List.foldl (fun (zv : BitVec 128 × BitVec 128) i =>
      (if X.getMsbD i then zv.1 ^^^ zv.2 else zv.1,
       if zv.2.getLsbD 0 then (zv.2 >>> 1) ^^^ R else zv.2 >>> 1)) (z, v) (List.range n))
    = (z ^^^ (Asum X v n), mulx^[n] v) := by
  induction n generalizing z v with
  | zero => simp [Asum]
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, Function.iterate_succ_apply', Asum]
    refine Prod.ext ?_ rfl
    show (if X.getMsbD n = true then z ^^^ Asum X v n ^^^ mulx^[n] v else z ^^^ Asum X v n) = _
    split <;> simp [BitVec.xor_assoc]

theorem mul_eq_Asum (X Y : BitVec 128) : mul X Y = Asum X Y 128 := by
  unfold mul
  rw [mul_fold]
  simp

theorem Asum_xor (X X' Y : BitVec 128) (n : Nat) : Asum (X ^^^ X') Y n = Asum X Y n ^^^ Asum X' Y n := by
  induction n with
  | zero => simp [Asum]
  | succ n ih =>
    simp only [Asum, ih, BitVec.getMsbD_xor]
    cases X.getMsbD n <;> cases X'.getMsbD n <;> simp [BitVec.xor_assoc, xl, BitVec.xor_comm]

theorem Asum_succ (X Y : BitVec 128) (n : Nat) :
    Asum X Y (n + 1) = Asum X Y n ^^^ (if X.getMsbD n then mulx^[n] Y else 0) := rfl

theorem Asum_shift4 (W Y : BitVec 128) (n : Nat) (hn : n + 4 ≤ 128) :
    Asum (W >>> 4) Y (n + 4) = mulx^[4] (Asum W Y n) := by
  induction n with
  | zero =>
    have h : ∀ j, j < 4 → (W >>> 4).getMsbD j = false := by
      intro j hj
      simp [BitVec.getMsbD_ushiftRight]; omega
    have h0 : Asum W Y 0 = 0 := rfl
    rw [h0, mulx_iter_zero]
    show Asum (W >>> 4) Y (((0 + 1) + 1 + 1) + 1) = 0
    simp only [Asum_succ, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]
    simp [Asum]
  | succ n ih =>
    have ih := ih (by omega)
    rw [show n + 1 + 4 = (n + 4) + 1 by omega]
    rw [Asum_succ, ih, Asum_succ]
    have h : (W >>> 4).getMsbD (n + 4) = W.getMsbD n := by
      have : n + 4 < 128 := by omega
      simp [BitVec.getMsbD_ushiftRight, this]
    rw [h]
    split
    · rw [mulx_iter_xor, show n + 4 = 4 + n by omega, Function.iterate_add_apply]
    · rw [mulx_iter_xor, mulx_iter_zero]

end AesGcmDebianAll

end
end

section
section
set_option autoImplicit false
namespace AesGcmDebianAll
open AesGcmDebian Sp80038D

theorem mulx_of_lsb (v : BitVec 128) (h : v.getLsbD 0 = false) : mulx v = v >>> 1 := by
  unfold mulx; rw [h]; rfl

theorem mulx4_low (v : Nat) (hv : v < 16) :
    mulx^[4] (BitVec.ofNat 128 v) = (rem4bit.getD v 0 ++ 0#64 : BitVec 128) := by
  have : ∀ v : Fin 16, mulx^[4] (BitVec.ofNat 128 v.val) = (rem4bit.getD v.val 0 ++ 0#64 : BitVec 128) := by
    unfold mulx rem4bit R
    decide +kernel
  exact this ⟨v, hv⟩

theorem ush (z : BitVec 128) (a b : Nat) : (z >>> a) >>> b = z >>> (a + b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_ushiftRight]
  rw [show a + (b + i) = a + b + i by omega]

theorem mulx4_high (z : BitVec 128) (h : (z &&& 15#128) = 0) : mulx^[4] z = z >>> 4 := by
  have b : ∀ k, k < 4 → z.getLsbD k = false := by
    intro k hk
    have := congrArg (fun x => x.getLsbD k) h
    simp only [BitVec.getLsbD_and] at this
    interval_cases k <;> simpa [BitVec.getLsbD_ofNat] using this
  have e1 : mulx z = z >>> 1 := mulx_of_lsb z (b 0 (by omega))
  have e2 : mulx (z >>> 1) = z >>> 2 := by
    rw [mulx_of_lsb _ (by simpa [BitVec.getLsbD_ushiftRight] using b 1 (by omega))]
    rw [ush]
  have e3 : mulx (z >>> 2) = z >>> 3 := by
    rw [mulx_of_lsb _ (by simpa [BitVec.getLsbD_ushiftRight] using b 2 (by omega))]
    rw [ush]
  have e4 : mulx (z >>> 3) = z >>> 4 := by
    rw [mulx_of_lsb _ (by simpa [BitVec.getLsbD_ushiftRight] using b 3 (by omega))]
    rw [ush]
  simp only [Function.iterate_succ_apply, Function.iterate_zero, id, e1, e2, e3, e4]

theorem mulx4_eq (z : BitVec 128) :
    mulx^[4] z = (z >>> 4) ^^^ (rem4bit.getD (z &&& 15#128).toNat 0 ++ 0#64 : BitVec 128) := by
  have hz : z = (z &&& ~~~15#128) ^^^ (z &&& 15#128) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
    cases z.getLsbD i <;> cases (15#128).getLsbD i <;> simp
  have hlow : (z &&& 15#128) = BitVec.ofNat 128 (z &&& 15#128).toNat := by simp
  have hlt : (z &&& 15#128).toNat < 16 := by
    have := BitVec.toNat_and z 15#128
    have h2 : (z.toNat &&& 15) ≤ 15 := Nat.and_le_right
    simp [this]; omega
  have hhi : ((z &&& ~~~15#128) &&& 15#128) = 0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and, BitVec.getLsbD_zero]
    cases z.getLsbD i <;> cases (15#128).getLsbD i <;> simp
  conv_lhs => rw [hz]
  rw [mulx_iter_xor, mulx4_high _ hhi]
  have e := mulx4_low _ hlt
  rw [← hlow] at e
  have hs : (z &&& ~~~15#128) >>> 4 = z >>> 4 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and, BitVec.getLsbD_not]
    by_cases h : 4 + i < 128
    · simp [h]
      intro _
      have : (15#128).getLsbD (4 + i) = false := by
        have : (15 : Nat) < 2 ^ (4 + i) := by
          calc (15 : Nat) < 2 ^ 4 := by norm_num
            _ ≤ 2 ^ (4 + i) := Nat.pow_le_pow_right (by norm_num) (by omega)
        rw [BitVec.getLsbD_ofNat]
        have := Nat.testBit_lt_two_pow this
        simp [this]
      rw [← BitVec.getLsbD_eq_getElem h]; exact this
    · simp [h]; exact BitVec.getLsbD_of_ge z (4 + i) (by omega)
  rw [e, hs]

end AesGcmDebianAll

end
end

section
section
set_option autoImplicit false
namespace AesGcmDebianAll
open AesGcmDebian Sp80038D

def pack (Z : BitVec 64 × BitVec 64) : BitVec 128 := Z.1 ++ Z.2

theorem app_xor {n m : Nat} (a a' : BitVec n) (b b' : BitVec m) :
    (a ^^^ a') ++ (b ^^^ b') = (a ++ b) ^^^ (a' ++ b') := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_xor]
  split <;> rfl

theorem pack_shift (hi lo : BitVec 64) :
    ((hi >>> 4) ++ ((hi <<< 60) ||| (lo >>> 4)) : BitVec 128) = (hi ++ lo) >>> 4 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft]
  by_cases h1 : i < 64
  · by_cases h2 : 4 + i < 64
    · simp only [h1, h2, if_true]
      have : ¬ (60 ≤ i) := by omega
      simp [this, h1]
    · have e1 : lo.getLsbD (4 + i) = false := BitVec.getLsbD_of_ge lo _ (by omega)
      have e2 : i - 60 = 4 + i - 64 := by omega
      have : ¬ (i < 60) := by omega
      simp [h1, h2, e1, e2, this]
  · have : ¬ (4 + i < 64) := by omega
    have e : 4 + (i - 64) = 4 + i - 64 := by omega
    simp [h1, this, e]

theorem pack_step (T : Nat → BitVec 64 × BitVec 64) (Z : BitVec 64 × BitVec 64) (n : Nat) :
    pack (shoupStep T Z n) = mulx^[4] (pack Z) ^^^ pack (T n) := by
  unfold shoupStep pack
  simp only
  rw [mulx4_eq]
  have hr : ((Z.1 ++ Z.2 : BitVec 128) &&& 15#128).toNat = (Z.2 &&& 0xf#64).toNat := by
    have : ((Z.1 ++ Z.2 : BitVec 128) &&& 15#128) = (0#64 ++ (Z.2 &&& 0xf#64) : BitVec 128) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_append]
      by_cases h : i < 64
      · simp only [h, if_true, BitVec.getLsbD_and]
        rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
        have h' : i < 128 := by omega
        simp [h, h']
      · have : (15#128).getLsbD i = false := by
          rw [BitVec.getLsbD_ofNat]
          have : (15 : Nat) < 2 ^ i := by
            calc (15 : Nat) < 2 ^ 4 := by norm_num
              _ ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
          have := Nat.testBit_lt_two_pow this
          simp [this]
        simp [h, this]
    rw [this, BitVec.toNat_append]; simp
  rw [hr, ← pack_shift]
  have e : ∀ (x r : BitVec 64) (l : BitVec 64), (x ^^^ r) ++ l = (x ++ l) ^^^ (r ++ 0#64 : BitVec 128) := by
    intro x r l
    have := app_xor x r l 0#64
    rwa [BitVec.xor_zero] at this
  rw [app_xor (Z.1 >>> 4 ^^^ rem4bit.getD (Z.2 &&& 0xf#64).toNat 0) (T n).1, e, BitVec.xor_assoc]

end AesGcmDebianAll

end
end

section
section
set_option autoImplicit false
namespace AesGcmDebianAll
open AesGcmDebian Sp80038D

theorem Asum_zero (Y : BitVec 128) (n : Nat) : Asum 0 Y n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Asum_succ, ih]; simp

theorem mul_zero_left (Y : BitVec 128) : mul 0 Y = 0 := by
  rw [mul_eq_Asum, Asum_zero]

theorem mul_xor_left (X X' Y : BitVec 128) : mul (X ^^^ X') Y = mul X Y ^^^ mul X' Y := by
  simp only [mul_eq_Asum, Asum_xor]

/-- the 128-bit block `T[n]` -/
theorem pack_table4 (H : BitVec 128) (n : Nat) :
    pack (table4 H n) = mul (BitVec.ofNat 128 n <<< 124) H := by
  unfold pack table4
  simp only
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp [h]
  · have e : 64 + (i - 64) = i := by omega
    have e2 : i - 64 < 64 := by omega
    simp [h, e, e2]

/-- appending a nibble on the Horner side -/
def nibStep (W : BitVec 128) (n : Nat) : BitVec 128 := (W >>> 4) ^^^ (BitVec.ofNat 128 n <<< 124)

def comb (ns : List Nat) : BitVec 128 := ns.foldl nibStep 0

theorem comb_low (ns : List Nat) (hn : ∀ n ∈ ns, n < 16) :
    ∀ i, i + 4 * ns.length < 128 → (comb ns).getLsbD i = false := by
  induction ns using List.reverseRecOn with
  | nil => intro i _; simp [comb]
  | append_singleton ns n ih =>
    intro i hi
    have hn' : ∀ m ∈ ns, m < 16 := fun m hm => hn m (by simp [hm])
    have hnn : n < 16 := hn n (by simp)
    simp only [comb, List.foldl_append, List.foldl_cons, List.foldl_nil, nibStep,
      BitVec.getLsbD_xor, BitVec.getLsbD_ushiftRight] at *
    simp at hi
    have h1 := ih hn' (i + 4) (by omega)
    have e : 4 + i = i + 4 := by omega
    have h2 : (BitVec.ofNat 128 n <<< 124).getLsbD i = false := by
      simp only [BitVec.getLsbD_shiftLeft]
      have : ¬ (124 ≤ i) := by omega
      simp [this]
    rw [e, h1, h2]; rfl

theorem mulx4_mul (W H : BitVec 128) (hW : ∀ i, i < 4 → W.getLsbD i = false) :
    mulx^[4] (mul W H) = mul (W >>> 4) H := by
  have hm : ∀ j, j < 4 → W.getMsbD (124 + j) = false := by
    intro j hj
    rw [BitVec.getMsbD_eq_getLsbD]
    have e : 128 - 1 - (124 + j) = 3 - j := by omega
    simp [e, hW (3 - j) (by omega)]
  rw [mul_eq_Asum, mul_eq_Asum, Asum_shift4 W H 124 (by omega)]
  have s127 := Asum_succ W H 127
  have s126 := Asum_succ W H 126
  have s125 := Asum_succ W H 125
  have s124 := Asum_succ W H 124
  have m3 := hm 3 (by omega)
  have m2 := hm 2 (by omega)
  have m1 := hm 1 (by omega)
  have m0 := hm 0 (by omega)
  have e128 : Asum W H 128 = Asum W H 124 := by
    simp only [show 124 + 3 = 127 from rfl, show 124 + 2 = 126 from rfl, show 124 + 1 = 125 from rfl,
      show 124 + 0 = 124 from rfl] at m3 m2 m1 m0
    show Asum W H (127 + 1) = _
    rw [s127, m3, s126, m2, s125, m1, s124, m0]
    simp
  rw [e128]

theorem horner (H : BitVec 128) (ns : List Nat) (hn : ∀ n ∈ ns, n < 16) (hl : ns.length ≤ 32) :
    pack (ns.foldl (shoupStep (table4 H)) (0, 0)) = mul (comb ns) H := by
  induction ns using List.reverseRecOn with
  | nil =>
    simp [comb, pack]
    exact (mul_zero_left H).symm
  | append_singleton ns n ih =>
    have hn' : ∀ m ∈ ns, m < 16 := fun m hm => hn m (by simp [hm])
    have hnn : n < 16 := hn n (by simp)
    simp only [List.length_append, List.length_cons, List.length_nil] at hl
    have ih := ih hn' (by omega)
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, pack_step, ih, pack_table4]
    have hlow := comb_low ns hn'
    unfold comb at *
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    show _ = mul (nibStep (List.foldl nibStep 0 ns) n) H
    unfold nibStep
    rw [mul_xor_left, mulx4_mul]
    intro i hi
    exact hlow i (by omega)

end AesGcmDebianAll

end
end

section
section
set_option autoImplicit false
namespace AesGcmDebianAll
open AesGcmDebian Sp80038D
theorem hiN (b : BitVec 8) (k : Nat) (hk : k < 128) :
    (BitVec.ofNat 128 (b.toNat / 16))[k] = b.getLsbD (k + 4) := by
  rw [← BitVec.getLsbD_eq_getElem hk, BitVec.getLsbD_ofNat]
  have : b.toNat / 16 = b.toNat / 2 ^ 4 := by norm_num
  rw [this, Nat.testBit_div_two_pow]
  simp [BitVec.getLsbD, hk, Nat.add_comm]
theorem loN (b : BitVec 8) (k : Nat) (hk : k < 128) :
    (BitVec.ofNat 128 (b.toNat % 16))[k] = (decide (k < 4) && b.getLsbD k) := by
  rw [← BitVec.getLsbD_eq_getElem hk, BitVec.getLsbD_ofNat]
  have : b.toNat % 16 = b.toNat % 2 ^ 4 := by norm_num
  rw [this, Nat.testBit_mod_two_pow]
  simp [BitVec.getLsbD, hk]

def nsOf (xi : List (BitVec 8)) : List Nat :=
  (List.range 16).reverse.flatMap fun i => [(xi.getD i 0).toNat % 16, (xi.getD i 0).toNat / 16]

set_option maxHeartbeats 4000000 in
theorem comb_bytes (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 : BitVec 8) :
    comb (nsOf [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15]) = blockOfBytes [x0,x1,x2,x3,x4,x5,x6,x7,x8,x9,x10,x11,x12,x13,x14,x15] := by
  simp [nsOf, comb, nibStep, blockOfBytes, List.range, List.range.loop]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  interval_cases i <;>
  simp [BitVec.getLsbD_ofNat, BitVec.getLsbD_or, BitVec.getLsbD_setWidth, hiN, loN]

theorem ss0 (T : Nat → BitVec 64 × BitVec 64) (n : Nat) : shoupStep T (0, 0) n = T n := by
  have h0 : rem4bit.getD 0 0 = 0 := by decide
  have e : ((0 : BitVec 64) &&& 0xf#64).toNat = 0 := by simp
  unfold shoupStep
  simp only [e, h0]
  simp

theorem nsOf_length (xi : List (BitVec 8)) : (nsOf xi).length = 32 := by
  simp [nsOf, List.length_flatMap]
  decide

theorem nsOf_lt (xi : List (BitVec 8)) : ∀ n ∈ nsOf xi, n < 16 := by
  intro n hn
  simp only [nsOf, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hn
  obtain ⟨i, _, h⟩ := hn
  have := (xi.getD i 0).isLt
  rcases h with h | h <;> omega

theorem gmult_eq_pack (T : Nat → BitVec 64 × BitVec 64) (xi : List (BitVec 8)) :
    gmult4Ref T xi = pack ((nsOf xi).foldl (shoupStep T) (0, 0)) := by
  have hl := nsOf_length xi
  have e : gmult4Ref T xi = (((nsOf xi).drop 1).foldl (shoupStep T) (T ((nsOf xi).headD 0))).1 ++
      (((nsOf xi).drop 1).foldl (shoupStep T) (T ((nsOf xi).headD 0))).2 := rfl
  rw [e]
  unfold pack
  generalize nsOf xi = ns at hl
  rcases ns with _ | ⟨n0, rest⟩
  · simp at hl
  · simp only [List.drop_succ_cons, List.drop_zero, List.headD_cons, List.foldl_cons, ss0]

theorem gmult4Ref_table4_eq_mul_dev (H : BitVec 128) (xi : List (BitVec 8)) (hxi : xi.length = 16) :
    gmult4Ref (table4 H) xi = mul (blockOfBytes xi) H := by
  rw [gmult_eq_pack, horner H _ (nsOf_lt xi) (by rw [nsOf_length])]
  congr 1
  rcases xi with _ | ⟨x0, xi⟩
  · simp at hxi
  rcases xi with _ | ⟨x1, xi⟩
  · simp at hxi
  rcases xi with _ | ⟨x2, xi⟩
  · simp at hxi
  rcases xi with _ | ⟨x3, xi⟩
  · simp at hxi
  rcases xi with _ | ⟨x4, xi⟩
  · simp at hxi
  rcases xi with _ | ⟨x5, xi⟩
  · simp at hxi
  rcases xi with _ | ⟨x6, xi⟩
  · simp at hxi
  rcases xi with _ | ⟨x7, xi⟩
  · simp at hxi
  rcases xi with _ | ⟨x8, xi⟩
  · simp at hxi
  rcases xi with _ | ⟨x9, xi⟩
  · simp at hxi
  rcases xi with _ | ⟨x10, xi⟩
  · simp at hxi
  rcases xi with _ | ⟨x11, xi⟩
  · simp at hxi
  rcases xi with _ | ⟨x12, xi⟩
  · simp at hxi
  rcases xi with _ | ⟨x13, xi⟩
  · simp at hxi
  rcases xi with _ | ⟨x14, xi⟩
  · simp at hxi
  rcases xi with _ | ⟨x15, xi⟩
  · simp at hxi
  have : xi = [] := List.length_eq_zero_iff.mp (by simpa using hxi)
  subst this
  exact comb_bytes x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15

end AesGcmDebianAll

end
end

section
open AesGcmDebianAll

theorem solution (H : BitVec 128) (xi : List (BitVec 8)) (hxi : xi.length = 16) :
    gmult4Ref (table4 H) xi = AesGcmDebian.Sp80038D.mul (AesGcmDebian.Sp80038D.blockOfBytes xi) H := by
  apply AesGcmDebianAll.gmult4Ref_table4_eq_mul_dev <;> assumption

end
