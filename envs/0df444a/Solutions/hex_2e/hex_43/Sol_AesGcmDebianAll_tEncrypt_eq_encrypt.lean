-- Prove2me | solution 1 for AesGcmDebianAll.tEncrypt_eq_encrypt
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:24:35.635183+00:00
-- url     : https://prove2.me/submissions/398f3969-2375-4c96-a154-0fe1a684d167

import Definitions.hex_6f.hex_9e.Def_AesGcmDebianAll_Math
import Mathlib.Tactic.IntervalCases
import Definitions.hex_76.hex_0a.Def_AesGcmDebian_Ref

section
section
set_option autoImplicit false
namespace AesGcmDebianAll
open AesGcmDebian Fips197

theorem word4_xor (a b c d a' b' c' d' : BitVec 8) :
    word4 a b c d ^^^ word4 a' b' c' d' = word4 (a ^^^ a') (b ^^^ b') (c ^^^ c') (d ^^^ d') := by
  unfold word4
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_append]
  interval_cases i <;> simp

theorem word4_and0 (a b c d : BitVec 8) :
    word4 a b c d &&& 0xff000000#32 = word4 a 0 0 0 := by
  unfold word4
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_append]
  interval_cases i <;> simp

theorem extract24 (a b c d : BitVec 8) : (word4 a b c d).extractLsb' 24 8 = a := by
  unfold word4
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  interval_cases i <;> simp

theorem extract16 (a b c d : BitVec 8) : (word4 a b c d).extractLsb' 16 8 = b := by
  unfold word4
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  interval_cases i <;> simp

theorem extract8 (a b c d : BitVec 8) : (word4 a b c d).extractLsb' 8 8 = c := by
  unfold word4
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  interval_cases i <;> simp

theorem extract0 (a b c d : BitVec 8) : (word4 a b c d).extractLsb' 0 8 = d := by
  unfold word4
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
  interval_cases i <;> simp

theorem byteOf_eq (w : BitVec 32) (k : Nat) : byteOf w k = (w.extractLsb' (24 - 8 * k) 8).toNat := by
  unfold byteOf
  simp [BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight]

theorem word4_and1 (a b c d : BitVec 8) :
    word4 a b c d &&& 0x00ff0000#32 = word4 0 b 0 0 := by
  unfold word4
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_append]
  interval_cases i <;> simp

theorem word4_and2 (a b c d : BitVec 8) :
    word4 a b c d &&& 0x0000ff00#32 = word4 0 0 c 0 := by
  unfold word4
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_append]
  interval_cases i <;> simp

theorem word4_and3 (a b c d : BitVec 8) :
    word4 a b c d &&& 0x000000ff#32 = word4 0 0 0 d := by
  unfold word4
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_append]
  interval_cases i <;> simp

end AesGcmDebianAll

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AesGcmDebianAll
open AesGcmDebian Fips197

def wordsOf (S : List (BitVec 8)) : List (BitVec 32) :=
  (List.range 4).map fun j =>
    word4 (S.getD (4 * j) 0) (S.getD (4 * j + 1) 0) (S.getD (4 * j + 2) 0) (S.getD (4 * j + 3) 0)

theorem getD_xorBytes (a b : List (BitVec 8)) (i : Nat) (ha : i < a.length) (hb : i < b.length) :
    (xorBytes a b).getD i 0 = a.getD i 0 ^^^ b.getD i 0 := by
  simp [xorBytes, List.getD_eq_getElem?_getD, ha, hb]


theorem word4_congr {a b c d a' b' c' d' : BitVec 8} (h1 : a = a') (h2 : b = b') (h3 : c = c')
    (h4 : d = d') : word4 a b c d = word4 a' b' c' d' := by subst h1 h2 h3 h4; rfl

theorem wordsOf_getD (S : List (BitVec 8)) (j : Nat) (hj : j < 4) :
    (wordsOf S).getD j 0 = word4 (S.getD (4 * j) 0) (S.getD (4 * j + 1) 0) (S.getD (4 * j + 2) 0)
      (S.getD (4 * j + 3) 0) := by
  simp [wordsOf, List.getD_eq_getElem?_getD, hj]

theorem tRound_wordsOf (S R : List (BitVec 8)) (hS : S.length = 16) (hR : R.length = 16)
    (k : Nat → BitVec 32)
    (hk : ∀ j, j < 4 → k j = word4 (R.getD (4 * j) 0) (R.getD (4 * j + 1) 0) (R.getD (4 * j + 2) 0)
      (R.getD (4 * j + 3) 0)) :
    tRound (wordsOf S) k = wordsOf (xorBytes (mixColumns (shiftRows (subBytes S))) R) := by
  unfold tRound
  have hm : ∀ i, i < 16 → (xorBytes (mixColumns (shiftRows (subBytes S))) R).getD i 0 =
      (mixColumns (shiftRows (subBytes S))).getD i 0 ^^^ R.getD i 0 := by
    intro i hi
    exact getD_xorBytes _ _ i (by simp [mixColumns]; omega) (by omega)
  have hmix : ∀ i, i < 16 → (mixColumns (shiftRows (subBytes S))).getD i 0 =
      (let a (k : Nat) : BitVec 8 := (shiftRows (subBytes S)).getD (4 * (i / 4) + (i % 4 + k) % 4) 0
       xtimes (a 0) ^^^ (xtimes (a 1) ^^^ a 1) ^^^ a 2 ^^^ a 3) := by
    intro i hi
    simp [mixColumns, List.getD_eq_getElem?_getD, hi]
  have hsr : ∀ i, i < 16 → (shiftRows (subBytes S)).getD i 0 = sbox (S.getD (i % 4 + 4 * ((i / 4 + i % 4) % 4)) 0) := by
    intro i hi
    have h2 : i % 4 + 4 * ((i / 4 + i % 4) % 4) < S.length := by omega
    have e1 : (shiftRows (subBytes S)).getD i 0 = (subBytes S).getD (i % 4 + 4 * ((i / 4 + i % 4) % 4)) 0 := by
      unfold shiftRows
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
      rfl
    rw [e1]
    unfold subBytes
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem h2]
    simp
  have hm' : ∀ i, i < 16 → (xorBytes (mixColumns (shiftRows (subBytes S))) R)[i]?.getD 0#8 =
      (mixColumns (shiftRows (subBytes S)))[i]?.getD 0#8 ^^^ R[i]?.getD 0#8 := by
    intro i hi; simpa [List.getD_eq_getElem?_getD] using hm i hi
  have hmix' : ∀ i, i < 16 → (mixColumns (shiftRows (subBytes S)))[i]?.getD 0#8 =
      (let a (k : Nat) : BitVec 8 := (shiftRows (subBytes S))[4 * (i / 4) + (i % 4 + k) % 4]?.getD 0#8
       xtimes (a 0) ^^^ (xtimes (a 1) ^^^ a 1) ^^^ a 2 ^^^ a 3) := by
    intro i hi; simpa [List.getD_eq_getElem?_getD] using hmix i hi
  have hsr' : ∀ i, i < 16 → (shiftRows (subBytes S))[i]?.getD 0#8 =
      sbox (S[i % 4 + 4 * ((i / 4 + i % 4) % 4)]?.getD 0#8) := by
    intro i hi; simpa [List.getD_eq_getElem?_getD] using hsr i hi
  apply List.ext_getElem
  · simp [wordsOf]
  intro j h1 h2
  have hj : j < 4 := by simpa [wordsOf] using h2
  simp only [wordsOf, List.getElem_map, List.getElem_range]
  rw [hk j hj, hm (4 * j) (by omega), hm (4 * j + 1) (by omega), hm (4 * j + 2) (by omega),
    hm (4 * j + 3) (by omega), hmix (4 * j) (by omega), hmix (4 * j + 1) (by omega),
    hmix (4 * j + 2) (by omega), hmix (4 * j + 3) (by omega)]
  interval_cases j
  all_goals
    simp [byteOf_eq, extract24, extract16, extract8, extract0, te0, te1, te2, te3,
      word4_xor, hsr', hm', hmix']
  all_goals (refine word4_congr ?_ ?_ ?_ ?_ <;> ac_rfl)


theorem tLast_wordsOf (S R : List (BitVec 8)) (hS : S.length = 16) (hR : R.length = 16)
    (k : Nat → BitVec 32)
    (hk : ∀ j, j < 4 → k j = word4 (R.getD (4 * j) 0) (R.getD (4 * j + 1) 0) (R.getD (4 * j + 2) 0)
      (R.getD (4 * j + 3) 0)) :
    tLast (wordsOf S) k = wordsOf (xorBytes (shiftRows (subBytes S)) R) := by
  unfold tLast
  have hm : ∀ i, i < 16 → (xorBytes (shiftRows (subBytes S)) R).getD i 0 =
      (shiftRows (subBytes S)).getD i 0 ^^^ R.getD i 0 := by
    intro i hi
    exact getD_xorBytes _ _ i (by simp [shiftRows]; omega) (by omega)
  have hsr : ∀ i, i < 16 → (shiftRows (subBytes S)).getD i 0 = sbox (S.getD (i % 4 + 4 * ((i / 4 + i % 4) % 4)) 0) := by
    intro i hi
    have h2 : i % 4 + 4 * ((i / 4 + i % 4) % 4) < S.length := by omega
    have e1 : (shiftRows (subBytes S)).getD i 0 = (subBytes S).getD (i % 4 + 4 * ((i / 4 + i % 4) % 4)) 0 := by
      unfold shiftRows
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
      rfl
    rw [e1]
    unfold subBytes
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem h2]
    simp
  have hsr' : ∀ i, i < 16 → (shiftRows (subBytes S))[i]?.getD 0#8 =
      sbox (S[i % 4 + 4 * ((i / 4 + i % 4) % 4)]?.getD 0#8) := by
    intro i hi; simpa [List.getD_eq_getElem?_getD] using hsr i hi
  apply List.ext_getElem
  · simp [wordsOf]
  intro j h1 h2
  have hj : j < 4 := by simpa [wordsOf] using h2
  simp only [wordsOf, List.getElem_map, List.getElem_range]
  rw [hk j hj, hm (4 * j) (by omega), hm (4 * j + 1) (by omega), hm (4 * j + 2) (by omega),
    hm (4 * j + 3) (by omega)]
  interval_cases j
  all_goals
    simp [byteOf_eq, extract24, extract16, extract8, extract0, te0, te1, te2, te3,
      word4_xor, word4_and0, word4_and1, word4_and2, word4_and3, wordsOf_getD, hsr']


theorem list16_eq (T : List (BitVec 8)) (hT : T.length = 16) :
    T = (List.range 16).map (fun i => T.getD i 0) := by
  apply List.ext_getElem
  · simp [hT]
  intro i h1 h2
  simp [List.getD_eq_getElem?_getD, h1]

theorem unwords (T : List (BitVec 8)) (hT : T.length = 16) :
    (wordsOf T).flatMap (fun w => [w.extractLsb' 24 8, w.extractLsb' 16 8, w.extractLsb' 8 8,
      w.extractLsb' 0 8]) = T := by
  conv_rhs => rw [list16_eq T hT]
  simp [wordsOf, List.range_succ, extract24, extract16, extract8, extract0]

end AesGcmDebianAll

end
end

section
section
/-! # AES key expansion: FIPS 197 `KEYEXPANSION` word by word, and OpenSSL's register steps -/

set_option autoImplicit false
set_option maxRecDepth 20000

namespace AesGcmDebianAll.CaesKey

open AesGcmDebian.Fips197

abbrev Word := List (BitVec 8)

/-- The temporary word of Algorithm 2 for index `i`. -/
def temp (nk i : Nat) (prev : Word) : Word :=
  if i % nk = 0 then xorBytes (subWord (rotWord prev)) (rcon (i / nk))
  else if 6 < nk ∧ i % nk = 4 then subWord prev
  else prev

def kstep (nk : Nat) (w : List Word) (k : Nat) : List Word :=
  w ++ [xorBytes (w.getD (nk + k - nk) []) (temp nk (nk + k) (w.getLastD []))]

def kw0 (key : List (BitVec 8)) : List Word :=
  (List.range (key.length / 4)).map fun i => (key.drop (4 * i)).take 4

def kfold (key : List (BitVec 8)) (n : Nat) : List Word :=
  (List.range n).foldl (kstep (key.length / 4)) (kw0 key)

theorem keyExpansion_eq (key : List (BitVec 8)) :
    keyExpansion key = kfold key (4 * (key.length / 4 + 6) + 4 - key.length / 4) := rfl

theorem kfold_succ (key : List (BitVec 8)) (n : Nat) :
    kfold key (n + 1) = kstep (key.length / 4) (kfold key n) n := by
  simp [kfold, List.range_succ, List.foldl_append]

theorem kw0_length (key : List (BitVec 8)) : (kw0 key).length = key.length / 4 := by simp [kw0]

theorem kfold_length (key : List (BitVec 8)) (n : Nat) :
    (kfold key n).length = key.length / 4 + n := by
  induction n with
  | zero => simp [kfold, kw0_length]
  | succ n ih => rw [kfold_succ]; simp [kstep, ih]; omega

/-- Word `i` of the expanded key (independent of how far the fold has run). -/
def W (key : List (BitVec 8)) (i : Nat) : Word := (kfold key i).getD i []

theorem kfold_getD (key : List (BitVec 8)) (i n : Nat) (hk : 0 < key.length / 4)
    (h : i < key.length / 4 + n) :
    (kfold key n).getD i [] = W key i := by
  have stab : ∀ n m, i < key.length / 4 + n → n ≤ m →
      (kfold key m).getD i [] = (kfold key n).getD i [] := by
    intro n m hn hm
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [kfold_succ, kstep, List.getD_eq_getElem?_getD,
        List.getElem?_append_left (by rw [kfold_length]; omega), ← List.getD_eq_getElem?_getD, ih]
  unfold W
  by_cases hi : n ≤ i
  · exact (stab n i h hi).symm
  · exact stab i n (by omega) (by omega)

theorem W_init (key : List (BitVec 8)) (i : Nat) (h : i < key.length / 4) :
    W key i = (key.drop (4 * i)).take 4 := by
  rw [← kfold_getD key i 0 (by omega) (by omega)]
  simp [kfold, kw0, h]

theorem W_rec (key : List (BitVec 8)) (i : Nat) (hk : 0 < key.length / 4) (h : key.length / 4 ≤ i) :
    W key i = xorBytes (W key (i - key.length / 4)) (temp (key.length / 4) i (W key (i - 1))) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = key.length / 4 + n := ⟨i - key.length / 4, by omega⟩
  rw [← kfold_getD key (key.length / 4 + n) (n + 1) hk (by omega), kfold_succ, kstep,
    List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [kfold_length]),
    kfold_length]
  simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  have h1 : key.length / 4 + n - key.length / 4 = n := by omega
  rw [h1, kfold_getD key n n hk (by omega)]
  congr 2
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, kfold_length,
    ← List.getD_eq_getElem?_getD, kfold_getD key _ n hk (by omega)]

theorem keyExpansion_eq_map (key : List (BitVec 8)) (hk : 0 < key.length / 4) :
    keyExpansion key = (List.range (4 * (key.length / 4 + 7 - 1) + 4)).map (W key) ∨
      4 * (key.length / 4 + 6) + 4 < key.length / 4 := by
  by_cases h : key.length / 4 ≤ 4 * (key.length / 4 + 6) + 4
  · left
    apply List.ext_getElem
    · rw [keyExpansion_eq, kfold_length]; simp; omega
    · intro i h1 h2
      rw [List.getElem_map, List.getElem_range, ← kfold_getD key i
        (4 * (key.length / 4 + 6) + 4 - key.length / 4) hk
        (by rw [keyExpansion_eq, kfold_length] at h1; omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [← keyExpansion_eq]; exact h1)]
      rfl
  · right; omega

theorem W_length (key : List (BitVec 8)) (hk : KeyLenOk key.length) (i : Nat)
    (hi : i < 4 * (key.length / 4 + 6) + 4) : (W key i).length = 4 := by
  have hk0 : 4 ≤ key.length / 4 ∧ key.length % 4 = 0 := by
    rcases hk with h | h | h <;> omega
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases h : i < key.length / 4
    · rw [W_init key i h]; simp; omega
    · rw [W_rec key i (by omega) (by omega)]
      have a := ih (i - key.length / 4) (by omega) (by omega)
      have b := ih (i - 1) (by omega) (by omega)
      have t : (temp (key.length / 4) i (W key (i - 1))).length = 4 := by
        unfold temp
        split
        · simp [xorBytes, subWord, rotWord, rcon, b]
        · split
          · simp [subWord, b]
          · exact b
      simp [xorBytes, a, t]

theorem flatten_map_range_length (f : Nat → Word) (n : Nat) (h : ∀ i < n, (f i).length = 4) :
    ((List.range n).map f).flatten.length = 4 * n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append,
      ih (fun i hi => h i (by omega))]
    simp [h n (by omega)]; omega

theorem expandedKey_eq (key : List (BitVec 8)) (hk : KeyLenOk key.length) :
    expandedKey key = ((List.range (4 * (key.length / 4 + 6) + 4)).map (W key)).flatten := by
  have hk0 : 4 ≤ key.length / 4 := by rcases hk with h | h | h <;> omega
  unfold expandedKey
  rcases keyExpansion_eq_map key (by omega) with h | h
  · rw [h, show 4 * (key.length / 4 + 7 - 1) + 4 = 4 * (key.length / 4 + 6) + 4 by omega]
  · omega

theorem expandedKey_length (key : List (BitVec 8)) (hk : KeyLenOk key.length) :
    (expandedKey key).length = 16 * (key.length / 4 + 7) := by
  rw [expandedKey_eq key hk, flatten_map_range_length _ _ (fun i hi => W_length key hk i hi)]
  omega

end AesGcmDebianAll.CaesKey

end
end

section
section
set_option autoImplicit false
set_option maxRecDepth 100000
namespace AesGcmDebianAll
open AesGcmDebian Fips197

theorem getD_take_drop (l : List (BitVec 8)) (n i : Nat) (hi : i < 16) :
    ((l.drop n).take 16).getD i 0 = l.getD (n + i) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hi]

theorem tEncrypt_eq_encrypt_dev (key inp : List (BitVec 8)) (hkey : KeyLenOk key.length)
    (hinp : inp.length = 16) : tEncrypt key inp = encrypt key inp := by
  have hek : (expandedKey key).length = 16 * (key.length / 4 + 7) :=
    AesGcmDebianAll.CaesKey.expandedKey_length key hkey
  have hnr : rounds key.length = key.length / 4 + 6 := rfl
  set ek := expandedKey key with hek_def
  let rkb : Nat → List (BitVec 8) := fun j => (ek.drop (16 * j)).take 16
  have hrkb : ∀ j, j ≤ rounds key.length → (rkb j).length = 16 := by
    intro j hj; rw [hnr] at hj; simp only [rkb, List.length_take, List.length_drop, hek]; omega
  have hrk : ∀ j, j ≤ rounds key.length → ∀ m, m < 4 →
      rkWord key (4 * j + m) = word4 ((rkb j).getD (4 * m) 0) ((rkb j).getD (4 * m + 1) 0)
        ((rkb j).getD (4 * m + 2) 0) ((rkb j).getD (4 * m + 3) 0) := by
    intro j hj m hm
    simp only [rkWord, rkb, hek_def.symm]
    rw [getD_take_drop _ _ _ (by omega), getD_take_drop _ _ _ (by omega),
      getD_take_drop _ _ _ (by omega), getD_take_drop _ _ _ (by omega)]
    have e0 : 4 * (4 * j + m) = 16 * j + 4 * m := by omega
    simp only [e0, show 16 * j + 4 * m + 1 = 16 * j + (4 * m + 1) by omega,
      show 16 * j + 4 * m + 2 = 16 * j + (4 * m + 2) by omega,
      show 16 * j + 4 * m + 3 = 16 * j + (4 * m + 3) by omega]
  have hnr0 : rounds key.length - 1 + 1 = rounds key.length := by omega
  have hrk' : ∀ j, j ≤ rounds key.length → ∀ m, m < 4 → rkWord key (4 * j + m) =
      word4 ((rkb j).getD (4 * m) 0) ((rkb j).getD (4 * m + 1) 0)
        ((rkb j).getD (4 * m + 2) 0) ((rkb j).getD (4 * m + 3) 0) := hrk
  have h0 : (List.range 4).map (fun j => word4 (inp.getD (4 * j) 0) (inp.getD (4 * j + 1) 0)
      (inp.getD (4 * j + 2) 0) (inp.getD (4 * j + 3) 0) ^^^ rkWord key j) =
      wordsOf (xorBytes inp (rkb 0)) := by
    unfold wordsOf
    apply List.map_congr_left
    intro j hj
    have hj4 : j < 4 := by simpa using hj
    have := hrk' 0 (Nat.zero_le _) j hj4
    rw [Nat.mul_zero, Nat.zero_add] at this
    rw [this, word4_xor]
    have hr := hrkb 0 (Nat.zero_le _)
    rw [getD_xorBytes _ _ _ (by omega) (by omega), getD_xorBytes _ _ _ (by omega) (by omega),
      getD_xorBytes _ _ _ (by omega) (by omega), getD_xorBytes _ _ _ (by omega) (by omega)]
  have hxl : ∀ a b : List (BitVec 8), a.length = 16 → b.length = 16 → (xorBytes a b).length = 16 := by
    intro a b ha hb; simp [xorBytes, ha, hb]
  have hfold : ∀ n, n ≤ rounds key.length - 1 →
      (List.foldl (fun s r => tRound s fun j => rkWord key (4 * (r + 1) + j))
        ((List.range 4).map (fun j => word4 (inp.getD (4 * j) 0) (inp.getD (4 * j + 1) 0)
          (inp.getD (4 * j + 2) 0) (inp.getD (4 * j + 3) 0) ^^^ rkWord key j)) (List.range n)) =
        wordsOf (List.foldl (fun s j => xorBytes (mixColumns (shiftRows (subBytes s))) (rkb (j + 1)))
          (xorBytes inp (rkb 0)) (List.range n)) ∧
      (List.foldl (fun s j => xorBytes (mixColumns (shiftRows (subBytes s))) (rkb (j + 1)))
          (xorBytes inp (rkb 0)) (List.range n)).length = 16 := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨by simpa using h0, hxl _ _ hinp (hrkb 0 (Nat.zero_le _))⟩
    | succ n ih =>
      intro hn
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      rw [show List.range (n + 1) = List.range n ++ [n] from List.range_succ, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_cons, List.foldl_nil, ih1]
      refine ⟨?_, ?_⟩
      · refine tRound_wordsOf _ _ ih2 (hrkb (n + 1) (by omega)) _ ?_
        intro j hj
        exact hrk' (n + 1) (by omega) j hj
      · apply hxl _ _ _ (hrkb (n + 1) (by omega))
        simp [mixColumns]
  obtain ⟨hf1, hf2⟩ := hfold _ (Nat.le_refl _)
  unfold tEncrypt encrypt cipher
  simp only []
  rw [hf1, tLast_wordsOf _ (rkb (rounds key.length)) hf2
    (hrkb _ (Nat.le_refl _)) _ (fun j hj => hrk' _ (Nat.le_refl _) j hj)]
  apply unwords
  apply hxl _ _ (by simp [shiftRows]) (hrkb _ (Nat.le_refl _))

end AesGcmDebianAll

end
end

section
open AesGcmDebianAll

theorem solution (key inp : List (BitVec 8)) (hkey : AesGcmDebian.Fips197.KeyLenOk key.length)
    (hinp : inp.length = 16) :
    tEncrypt key inp = AesGcmDebian.Fips197.encrypt key inp := by
  apply AesGcmDebianAll.tEncrypt_eq_encrypt_dev <;> assumption

end
