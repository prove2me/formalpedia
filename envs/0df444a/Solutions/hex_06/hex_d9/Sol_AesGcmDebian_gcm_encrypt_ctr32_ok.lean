-- Prove2me | solution 1 for AesGcmDebian.gcm_encrypt_ctr32_ok
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T00:49:11.540961+00:00
-- url     : https://prove2.me/submissions/68a9ad8e-1c4e-4866-bca7-5119ac426bc2

import Definitions.hex_4a.hex_3d.Def_AesGcmDebian_GcmRep
import Definitions.hex_ea.hex_e0.Def_AesGcmDebian_PlacedObj
import Definitions.hex_76.hex_0a.Def_AesGcmDebian_Ref
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Theorems.hex_f6.hex_6f.Thm_AesGcmDebian_publicOk_aes_v8_encrypt
import Theorems.hex_ad.hex_fd.Thm_AesGcmDebian_publicOk_gcm_gmult_v8
import Theorems.hex_d4.hex_97.Thm_AesGcmDebian_publicOk_gcm_ghash_v8
import Theorems.hex_18.hex_8d.Thm_AesGcmDebian_publicOk_aes_v8_ctr32_encrypt_blocks
import Theorems.hex_6b.hex_af.Thm_AesGcmDebian_publicOk_aes_v8_ctr32_encrypt_blocks_unroll12_eor3

section
section
/-! Byte-string GHASH facts used by the representation `gcmRep`. -/

namespace AesGcm128

open AesGcmDebian Sp80038D Fips197

theorem chunks16_append (a b : List (BitVec 8)) (n : Nat) (ha : a.length = 16 * n) :
    chunks16 (a ++ b) = chunks16 a ++ chunks16 b := by
  unfold chunks16
  have h1 : ((a ++ b).length + 15) / 16 = n + (b.length + 15) / 16 := by
    simp [ha]; omega
  have h2 : (a.length + 15) / 16 = n := by omega
  rw [h1, h2, List.range_add, List.map_append, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro i hi
    have hi : i < n := List.mem_range.mp hi
    rw [List.drop_append_of_le_length (by omega), List.take_append_of_le_length]
    simp [ha]; omega
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp]
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append]
    congr 2
    omega

theorem blockOfBytes_bytesOfBlock (y : BitVec 128) : blockOfBytes (bytesOfBlock y) = y := by
  have h : bytesOfBlock y = [y.extractLsb' 120 8, y.extractLsb' 112 8, y.extractLsb' 104 8,
      y.extractLsb' 96 8, y.extractLsb' 88 8, y.extractLsb' 80 8, y.extractLsb' 72 8,
      y.extractLsb' 64 8, y.extractLsb' 56 8, y.extractLsb' 48 8, y.extractLsb' 40 8,
      y.extractLsb' 32 8, y.extractLsb' 24 8, y.extractLsb' 16 8, y.extractLsb' 8 8,
      y.extractLsb' 0 8] := rfl
  rw [h]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [blockOfBytes, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

/-- Continuing GHASH from the hash of whole blocks `P` over `t` is the hash of `P ++ t`. -/
theorem ghashFrom_ghashBytes (H : BitVec 128) (P t : List (BitVec 8)) (hP : P.length % 16 = 0) :
    ghashFrom H (bytesOfBlock (ghashBytes H P)) t = bytesOfBlock (ghashBytes H (P ++ t)) := by
  have e : ghashFrom H (bytesOfBlock (ghashBytes H P)) t =
      bytesOfBlock (((chunks16 t).map blockOfBytes).foldl (fun Y c => Sp80038D.mul (Y ^^^ c) H)
        (blockOfBytes (bytesOfBlock (ghashBytes H P)))) := rfl
  rw [e, blockOfBytes_bytesOfBlock]
  unfold ghashBytes ghash
  rw [chunks16_append P t (P.length / 16) (by omega), List.map_append, List.foldl_append]

theorem zeroPad16_length_mod (A : List (BitVec 8)) : (zeroPad16 A).length % 16 = 0 := by
  simp only [zeroPad16, List.length_append, List.length_replicate]; omega

end AesGcm128

end
end

section
section
/-! # The AAD accumulator `aadXi`, byte by byte -/

set_option autoImplicit false

namespace AesGcm128.A

open AesGcmDebian Sp80038D Fips197

theorem bytesOfBlock_length (v : BitVec 128) : (bytesOfBlock v).length = 16 := by
  simp [bytesOfBlock]

theorem aadXi_length (H : BitVec 128) (A : List (BitVec 8)) : (aadXi H A).length = 16 := by
  simp only [aadXi, Fips197.xorBytes, List.length_zipWith, bytesOfBlock_length, List.length_append,
    List.length_drop, List.length_take, List.length_replicate]
  omega

/-- `aadXi` of whole blocks `P` followed by fewer than 16 bytes `t`. -/
theorem aadXi_split (H : BitVec 128) (P t : List (BitVec 8)) (hP : P.length % 16 = 0)
    (ht : t.length < 16) :
    aadXi H (P ++ t) = Fips197.xorBytes (bytesOfBlock (ghashBytes H P))
      (t ++ List.replicate (16 - t.length) 0) := by
  have e1 : 16 * ((P ++ t).length / 16) = P.length := by
    rw [List.length_append]; omega
  have e2 : (P ++ t).length % 16 = t.length := by rw [List.length_append]; omega
  unfold aadXi
  rw [e1, e2, List.take_left, List.drop_left]

theorem aadXi_aligned (H : BitVec 128) (A : List (BitVec 8)) (h : A.length % 16 = 0) :
    aadXi H A = bytesOfBlock (ghashBytes H A) := by
  have := aadXi_split H A [] h (by simp)
  rw [List.append_nil] at this
  rw [this]
  apply List.ext_getElem
  · simp [Fips197.xorBytes, bytesOfBlock_length]
  · intro i h1 h2
    simp only [Fips197.xorBytes, List.getElem_zipWith, List.nil_append]
    rw [List.getElem_replicate]
    exact BitVec.xor_zero

theorem blockOfBytes_xor (a b : List (BitVec 8)) (h : a.length = b.length) :
    blockOfBytes (Fips197.xorBytes a b) = blockOfBytes a ^^^ blockOfBytes b := by
  have step : ∀ (x y : BitVec 128) (u w : BitVec 8),
      ((x ^^^ y) <<< 8) ||| (u ^^^ w).setWidth 128 =
        ((x <<< 8) ||| u.setWidth 128) ^^^ ((y <<< 8) ||| w.setWidth 128) := by
    intro x y u w
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_or, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft,
      BitVec.getLsbD_setWidth]
    by_cases h8 : i < 8
    · simp [h8, hi]
    · simp [h8, hi, BitVec.getLsbD_of_ge u i (by omega), BitVec.getLsbD_of_ge w i (by omega)]
  have gen : ∀ (a b : List (BitVec 8)), a.length = b.length → ∀ x y : BitVec 128,
      (Fips197.xorBytes a b).foldl (fun (acc : BitVec 128) (b : BitVec 8) => (acc <<< 8) ||| b.setWidth 128)
          (x ^^^ y) =
        a.foldl (fun (acc : BitVec 128) (b : BitVec 8) => (acc <<< 8) ||| b.setWidth 128) x ^^^
          b.foldl (fun (acc : BitVec 128) (b : BitVec 8) => (acc <<< 8) ||| b.setWidth 128) y := by
    intro a
    induction a with
    | nil =>
      intro b h x y
      cases b with
      | nil => rfl
      | cons _ _ => simp at h
    | cons u a ih =>
      intro b h x y
      cases b with
      | nil => simp at h
      | cons w b =>
        simp only [Fips197.xorBytes, List.zipWith_cons_cons, List.foldl_cons] at ih ⊢
        rw [step]
        exact ih b (by simpa using h) _ _
  have := gen a b h 0 0
  rwa [BitVec.xor_self] at this

end AesGcm128.A

end
end

section
section
/-! # How `MsgRep` evolves when message bytes are processed

Machine-independent facts for `CRYPTO_gcm128_{en,de}crypt[_ctr32]`.

* `Pend H xi buf P`: the GHASH state: accumulator `xi` (`Xi`) with the not-yet-hashed bytes `buf`
  (the first `mres` bytes of `Xn`) stands for the byte string `P` (`pad(A) ‖ C`).
  `Pend.append` (bytes put into `Xn`), `Pend.flush` (`gcm_ghash_v8` over `Xn`), `Pend.absorb`
  (`gcm_ghash_v8` over whole blocks of the message), `pend_aad_whole`/`pend_aad_part` (the first
  call after the AAD), `Pend.whole` (at a block boundary `Xi` is the GHASH value).
* `ctrBytes`: `ctrBytes_get` (byte by byte), `ctrBytes_slice`, `ctrBytes_append`,
  `ctrBytes_gctr` (a block-aligned piece is what `ctr32` produces).
* counters: `incN_add`, `incN_lo` (the register that holds the counter), `splice_counter`.
* `CtOk`: the context bytes of a state with a ciphertext; `msgRep_of` and `msgRep_cases`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcm128.C

open AesGcmDebian Sp80038D Fips197

/-! ## Lengths -/

theorem bytesOfBlock_length (y : BitVec 128) : (bytesOfBlock y).length = 16 := by
  simp [bytesOfBlock]

theorem encrypt_length (key ks p : List (BitVec 8)) (h : KeySchedOk key ks) :
    (Fips197.encrypt key p).length = 16 := by
  have hk : (expandedKey key).length = 16 * (rounds key.length + 1) := by
    obtain ⟨hk, hl, ht, _⟩ := h
    rw [← ht, List.length_take, hl]
    unfold KeyLenOk at hk
    unfold rounds
    omega
  unfold Fips197.encrypt cipher xorBytes
  simp only [List.length_zipWith, List.length_take, List.length_drop, hk]
  have : (shiftRows (subBytes (List.foldl
      (fun s j => List.zipWith (· ^^^ ·) (mixColumns (shiftRows (subBytes s)))
        (List.take 16 (List.drop (16 * (j + 1)) (expandedKey key))))
      (List.zipWith (· ^^^ ·) p (List.take 16 (List.drop (16 * 0) (expandedKey key))))
      (List.range (rounds key.length - 1))))).length = 16 := by simp [shiftRows]
  rw [this]; omega

theorem bytesOfBlock_blockOfBytes (bs : List (BitVec 8)) (h : bs.length = 16) :
    bytesOfBlock (blockOfBytes bs) = bs := by
  match bs, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15], _ =>
    have e : bytesOfBlock (blockOfBytes [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12,
        a13, a14, a15]) =
        (List.range 16).map fun i => (blockOfBytes [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10,
          a11, a12, a13, a14, a15]).extractLsb' (8 * (15 - i)) 8 := rfl
    rw [e]
    simp only [List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [blockOfBytes, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_extractLsb',
        BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
      interval_cases i <;> simp

/-! ## The GHASH state -/

/-- `Xi = xi` with the buffered, not yet hashed bytes `buf` stands for the byte string `P`. -/
def Pend (H : BitVec 128) (xi buf P : List (BitVec 8)) : Prop :=
  ∀ t : List (BitVec 8), (buf.length + t.length) % 16 = 0 →
    ghashFrom H xi (buf ++ t) = bytesOfBlock (ghashBytes H (P ++ t))

theorem ghashFrom_length (H : BitVec 128) (a b : List (BitVec 8)) : (ghashFrom H a b).length = 16 :=
  bytesOfBlock_length _

theorem ghashFrom_append (H : BitVec 128) (xi a b : List (BitVec 8)) (ha : a.length % 16 = 0) :
    ghashFrom H (ghashFrom H xi a) b = ghashFrom H xi (a ++ b) := by
  have e : ∀ x m : List (BitVec 8), ghashFrom H x m =
      bytesOfBlock (((chunks16 m).map blockOfBytes).foldl (fun Y c => Sp80038D.mul (Y ^^^ c) H)
        (blockOfBytes x)) := fun _ _ => rfl
  rw [e (ghashFrom H xi a), e xi a, e xi (a ++ b), AesGcm128.blockOfBytes_bytesOfBlock,
    AesGcm128.chunks16_append a b (a.length / 16) (by omega), List.map_append, List.foldl_append]

theorem Pend.append {H : BitVec 128} {xi buf P : List (BitVec 8)} (h : Pend H xi buf P)
    (c : List (BitVec 8)) : Pend H xi (buf ++ c) (P ++ c) := by
  intro t ht
  rw [List.append_assoc, List.append_assoc]
  exact h (c ++ t) (by simp only [List.length_append] at ht ⊢; omega)

theorem Pend.flush {H : BitVec 128} {xi buf P : List (BitVec 8)} (h : Pend H xi buf P)
    (hb : buf.length % 16 = 0) : Pend H (ghashFrom H xi buf) [] P := by
  intro t ht
  rw [List.nil_append, ghashFrom_append H xi buf t hb]
  exact h t (by simp only [List.length_nil] at ht; omega)

theorem Pend.absorb {H : BitVec 128} {xi P : List (BitVec 8)} (h : Pend H xi [] P)
    (w : List (BitVec 8)) (hw : w.length % 16 = 0) : Pend H (ghashFrom H xi w) [] (P ++ w) := by
  have := (h.append w).flush (by simpa using hw)
  simpa using this

theorem Pend.whole {H : BitVec 128} {xi P : List (BitVec 8)} (h : Pend H xi [] P)
    (hx : xi.length = 16) : xi = bytesOfBlock (ghashBytes H P) := by
  have := h [] rfl
  rw [List.append_nil, List.append_nil] at this
  rw [← this]
  exact (bytesOfBlock_blockOfBytes xi hx).symm

theorem pend_aad_whole (H : BitVec 128) (A : List (BitVec 8)) (h : A.length % 16 = 0) :
    Pend H (aadXi H A) [] (zeroPad16 A) := by
  intro t _
  have e1 : aadXi H A = bytesOfBlock (ghashBytes H A) := AesGcm128.A.aadXi_aligned H A h
  have e2 : zeroPad16 A = A := by simp [zeroPad16, h]
  rw [List.nil_append, e1, e2, AesGcm128.ghashFrom_ghashBytes H A t h]

theorem ghashFrom_zero_block (H : BitVec 128) (b : List (BitVec 8)) (hb : b.length = 16) :
    ghashFrom H (bytesOfBlock 0#128) b = bytesOfBlock (Sp80038D.mul (blockOfBytes b) H) := by
  have e : ∀ x m : List (BitVec 8), ghashFrom H x m =
      bytesOfBlock (((chunks16 m).map blockOfBytes).foldl (fun Y c => Sp80038D.mul (Y ^^^ c) H)
        (blockOfBytes x)) := fun _ _ => rfl
  have c : chunks16 b = [b] := by
    unfold chunks16
    rw [hb]
    simp [List.range_succ, List.take_of_length_le (show b.length ≤ 16 by omega)]
  rw [e, c, AesGcm128.blockOfBytes_bytesOfBlock]
  simp

theorem aad_mul (H : BitVec 128) (A : List (BitVec 8)) (h : A.length % 16 ≠ 0) :
    Sp80038D.mul (blockOfBytes (aadXi H A)) H = ghashBytes H (zeroPad16 A) := by
  have hP : (A.take (16 * (A.length / 16))).length % 16 = 0 := by simp; omega
  have hr : (A.drop (16 * (A.length / 16)) ++ List.replicate (16 - A.length % 16) 0).length = 16 := by
    simp; omega
  have e : zeroPad16 A = A.take (16 * (A.length / 16)) ++
      (A.drop (16 * (A.length / 16)) ++ List.replicate (16 - A.length % 16) 0) := by
    rw [← List.append_assoc, List.take_append_drop]
    unfold zeroPad16
    rw [show (16 - A.length % 16) % 16 = 16 - A.length % 16 by omega]
  have c : ∀ b : List (BitVec 8), b.length = 16 → chunks16 b = [b] := by
    intro b hb
    unfold chunks16
    rw [hb]
    simp [List.range_succ, List.take_of_length_le (show b.length ≤ 16 by omega)]
  have snoc : ∀ P t : List (BitVec 8), P.length % 16 = 0 → t.length = 16 →
      ghashBytes H (P ++ t) = Sp80038D.mul (ghashBytes H P ^^^ blockOfBytes t) H := by
    intro P t hP ht
    unfold ghashBytes ghash
    rw [AesGcm128.chunks16_append P t (P.length / 16) (by omega), List.map_append,
      List.foldl_append, c t ht]
    rfl
  rw [e, snoc _ _ hP hr]
  congr 1
  unfold aadXi
  rw [AesGcm128.A.blockOfBytes_xor _ _ (by rw [bytesOfBlock_length, hr]),
    AesGcm128.blockOfBytes_bytesOfBlock]

/-- The first call after a partial AAD block: `Xi` moves to `Xn` and is replaced by zeros. -/
theorem pend_aad_part (H : BitVec 128) (A : List (BitVec 8)) (h : A.length % 16 ≠ 0) :
    Pend H (bytesOfBlock 0#128) (aadXi H A) (zeroPad16 A) := by
  intro t _
  have hl : (aadXi H A).length = 16 := AesGcm128.A.aadXi_length H A
  rw [← ghashFrom_append H _ (aadXi H A) t (by rw [hl]), ghashFrom_zero_block H _ hl, aad_mul H A h,
    AesGcm128.ghashFrom_ghashBytes H _ t (AesGcm128.zeroPad16_length_mod A)]

/-! ## Counters -/

theorem incN_succ' (n : Nat) (X : BitVec 128) : incN (n + 1) X = inc32 (incN n X) := by
  induction n generalizing X with
  | zero => rfl
  | succ n ih =>
    show incN (n + 1) (inc32 X) = inc32 (incN n (inc32 X))
    exact ih (inc32 X)

theorem incN_add (a b : Nat) (X : BitVec 128) : incN a (incN b X) = incN (a + b) X := by
  induction b generalizing X with
  | zero => rfl
  | succ b ih =>
    show incN a (incN b (inc32 X)) = incN (a + b + 1) X
    rw [ih]; rfl

theorem inc32_lo (J : BitVec 128) : (inc32 J).extractLsb' 0 32 = J.extractLsb' 0 32 + 1#32 := by
  unfold inc32
  have e : (J + 1#128).extractLsb' 0 32 = J.extractLsb' 0 32 + 1#32 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.extractLsb'_toNat, BitVec.toNat_add]
  rw [← e]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not]
  interval_cases i <;> simp

theorem inc32_hi (J : BitVec 128) (k : Nat) (hk : 32 ≤ k) (hk2 : k + 8 ≤ 128) :
    (inc32 J).extractLsb' k 8 = J.extractLsb' k 8 := by
  unfold inc32
  have m : ∀ i, 32 ≤ i → (0xffffffff#128 : BitVec 128).getLsbD i = false := by
    intro i hi
    rw [show (0xffffffff#128 : BitVec 128) = (BitVec.allOnes 32).setWidth 128 from rfl,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_of_ge (BitVec.allOnes 32) i hi, Bool.and_false]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not]
  rw [m (k + i) (by omega)]
  simp [hi, show k + i < 128 by omega]

/-- The low 32 bits of `inc_32^n(J)`: the value of the counter register. -/
theorem incN_lo (n : Nat) (J : BitVec 128) :
    (incN n J).extractLsb' 0 32 = J.extractLsb' 0 32 + BitVec.ofNat 32 n := by
  induction n with
  | zero => simp [incN]
  | succ n ih =>
    rw [incN_succ', inc32_lo, ih, BitVec.add_assoc]
    congr 1
    apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

theorem incN_hi (n : Nat) (J : BitVec 128) (k : Nat) (hk : 32 ≤ k) (hk2 : k + 8 ≤ 128) :
    (incN n J).extractLsb' k 8 = J.extractLsb' k 8 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [incN_succ', inc32_hi _ k hk hk2, ih]

/-- The four counter bytes `w` (big-endian) replace those of `Yi`. -/
theorem splice_counter (a b : Nat) (J : BitVec 128) :
    (bytesOfBlock (incN a J)).take 12 ++
      [((incN b J).extractLsb' 0 32).extractLsb' 24 8,
       ((incN b J).extractLsb' 0 32).extractLsb' 16 8,
       ((incN b J).extractLsb' 0 32).extractLsb' 8 8,
       ((incN b J).extractLsb' 0 32).extractLsb' 0 8] = bytesOfBlock (incN b J) := by
  have e : ∀ y : BitVec 128, bytesOfBlock y = [y.extractLsb' 120 8, y.extractLsb' 112 8,
      y.extractLsb' 104 8, y.extractLsb' 96 8, y.extractLsb' 88 8, y.extractLsb' 80 8,
      y.extractLsb' 72 8, y.extractLsb' 64 8, y.extractLsb' 56 8, y.extractLsb' 48 8,
      y.extractLsb' 40 8, y.extractLsb' 32 8, y.extractLsb' 24 8, y.extractLsb' 16 8,
      y.extractLsb' 8 8, y.extractLsb' 0 8] := fun _ => rfl
  have l : ∀ (Y : BitVec 128) k, k + 8 ≤ 32 → (Y.extractLsb' 0 32).extractLsb' k 8 =
      Y.extractLsb' k 8 := by
    intro Y k hk
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [BitVec.getLsbD_extractLsb', hi, show k + i < 32 by omega]
  have h : ∀ k, 32 ≤ k → k + 8 ≤ 128 → (incN a J).extractLsb' k 8 = (incN b J).extractLsb' k 8 :=
    fun k h1 h2 => by rw [incN_hi a J k h1 h2, incN_hi b J k h1 h2]
  rw [l _ 24 (by omega), l _ 16 (by omega), l _ 8 (by omega), l _ 0 (by omega), e (incN a J),
    e (incN b J)]
  rw [h 120 (by omega) (by omega), h 112 (by omega) (by omega),
    h 104 (by omega) (by omega), h 96 (by omega) (by omega),
    h 88 (by omega) (by omega), h 80 (by omega) (by omega),
    h 72 (by omega) (by omega), h 64 (by omega) (by omega),
    h 56 (by omega) (by omega), h 48 (by omega) (by omega),
    h 40 (by omega) (by omega), h 32 (by omega) (by omega)]
  rfl

/-! ## The key stream -/

theorem chunks16_cons (x : List (BitVec 8)) (h : x ≠ []) :
    chunks16 x = x.take 16 :: chunks16 (x.drop 16) := by
  have hl : 0 < x.length := List.length_pos_iff.mpr h
  unfold chunks16
  rw [show (x.length + 15) / 16 = ((x.drop 16).length + 15) / 16 + 1 by simp; omega,
    List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, List.drop_drop]
  congr 2
  omega

theorem gctr_cons (key : List (BitVec 8)) (icb : BitVec 128) (x : List (BitVec 8)) (h : x ≠ []) :
    gctr key icb x = xorBytes (x.take 16) (Fips197.encrypt key (bytesOfBlock icb)) ++
      gctr key (inc32 icb) (x.drop 16) := by
  have gen : ∀ (l : List (List (BitVec 8))) (a : List (BitVec 8)) (c : BitVec 128),
      (l.foldl (fun (acc : List (BitVec 8) × BitVec 128) Xi =>
        (acc.1 ++ Fips197.xorBytes Xi (Fips197.encrypt key (bytesOfBlock acc.2)), inc32 acc.2))
        (a, c)).1 = a ++ (l.foldl (fun (acc : List (BitVec 8) × BitVec 128) Xi =>
        (acc.1 ++ Fips197.xorBytes Xi (Fips197.encrypt key (bytesOfBlock acc.2)), inc32 acc.2))
        ([], c)).1 := by
    intro l
    induction l with
    | nil => intro a c; simp
    | cons y l ih =>
      intro a c
      simp only [List.foldl_cons, List.nil_append]
      rw [ih, ih (Fips197.xorBytes y _), List.append_assoc]
  unfold gctr
  rw [chunks16_cons x h, List.foldl_cons, List.nil_append, gen]

theorem gctr_get (key ks : List (BitVec 8)) (hk : KeySchedOk key ks) :
    ∀ (n : Nat) (icb : BitVec 128) (x : List (BitVec 8)), x.length = n →
      (gctr key icb x).length = n ∧ ∀ i, i < n → (gctr key icb x).getD i 0 =
        x.getD i 0 ^^^ (Fips197.encrypt key (bytesOfBlock (incN (i / 16) icb))).getD (i % 16) 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro icb x hx
    by_cases h : x = []
    · subst h
      simp only [List.length_nil] at hx
      subst hx
      exact ⟨rfl, fun i hi => absurd hi (by omega)⟩
    have hl : 0 < x.length := List.length_pos_iff.mpr h
    have hE := encrypt_length key ks (bytesOfBlock icb) hk
    obtain ⟨ih1, ih2⟩ := ih (n - 16) (by omega) (inc32 icb) (x.drop 16) (by simp; omega)
    have h1 : (xorBytes (x.take 16) (Fips197.encrypt key (bytesOfBlock icb))).length =
        min 16 n := by
      simp only [xorBytes, List.length_zipWith, List.length_take, hE]; omega
    rw [gctr_cons key icb x h]
    refine ⟨by rw [List.length_append, h1, ih1]; omega, fun i hi => ?_⟩
    simp only [List.getD_eq_getElem?_getD]
    by_cases h16 : i < 16
    · rw [List.getElem?_append_left (by omega), show i / 16 = 0 by omega,
        show i % 16 = i by omega]
      show ((List.zipWith _ _ _)[i]?).getD 0 = _
      rw [List.getElem?_zipWith, List.getElem?_take, if_pos h16,
        List.getElem?_eq_getElem (show i < x.length by omega),
        List.getElem?_eq_getElem (show i < (Fips197.encrypt key (bytesOfBlock icb)).length by omega)]
      show _ = x[i] ^^^ ((Fips197.encrypt key (bytesOfBlock icb))[i]?).getD 0
      rw [List.getElem?_eq_getElem (show i < (Fips197.encrypt key (bytesOfBlock icb)).length by omega)]
      rfl
    · have h2 := ih2 (i - 16) (by omega)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop] at h2
      rw [List.getElem?_append_right (by omega), h1, show min 16 n = 16 by omega, h2,
        show 16 + (i - 16) = i by omega, show (i - 16) % 16 = i % 16 by omega]
      have : incN ((i - 16) / 16) (inc32 icb) = incN (i / 16) icb := by
        rw [show i / 16 = (i - 16) / 16 + 1 by omega]; rfl
      rw [this]

/-- Byte `i` of the key stream of a message under pre-counter block `J`. -/
def kbyte (key : List (BitVec 8)) (J : BitVec 128) (i : Nat) : BitVec 8 :=
  (Fips197.encrypt key (bytesOfBlock (incN (i / 16 + 1) J))).getD (i % 16) 0

section
variable {key ks : List (BitVec 8)} (hk : KeySchedOk key ks) (iv : List (BitVec 8))
include hk

theorem ctrBytes_len (off : Nat) (x : List (BitVec 8)) :
    (ctrBytes key iv off x).length = x.length := by
  have := (gctr_get key ks hk _ (inc32 (preCounter key iv))
    (List.replicate (off + x.length) 0) (List.length_replicate ..)).1
  unfold ctrBytes xorBytes
  rw [List.length_zipWith, List.length_drop, this]
  omega

theorem ctrBytes_get (off : Nat) (x : List (BitVec 8)) (i : Nat) (hi : i < x.length) :
    (ctrBytes key iv off x).getD i 0 = x.getD i 0 ^^^ kbyte key (preCounter key iv) (off + i) := by
  obtain ⟨h1, h2⟩ := gctr_get key ks hk _ (inc32 (preCounter key iv))
    (List.replicate (off + x.length) 0) (List.length_replicate ..)
  have h3 := h2 (off + i) (by omega)
  have z : (List.replicate (off + x.length) (0 : BitVec 8)).getD (off + i) 0 = 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos (by omega)]; rfl
  rw [z] at h3
  replace h3 := h3.trans BitVec.zero_xor
  have e : incN ((off + i) / 16) (inc32 (preCounter key iv)) =
      incN ((off + i) / 16 + 1) (preCounter key iv) := rfl
  rw [e] at h3
  unfold kbyte
  rw [← h3]
  unfold ctrBytes xorBytes
  simp only [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_drop,
    List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (show off + i < (gctr key (inc32 (preCounter key iv))
      (List.replicate (off + x.length) 0)).length by omega), Option.getD_some]

omit hk in
/-- Two lists agreeing under `getD` below a common length are equal. -/
theorem ext_getD {a b : List (BitVec 8)} (hl : a.length = b.length)
    (h : ∀ i, i < a.length → a.getD i 0 = b.getD i 0) : a = b := by
  apply List.ext_getElem hl
  intro i h1 h2
  have := h i h1
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
    using this

theorem ctrBytes_slice (off : Nat) (x : List (BitVec 8)) (k n : Nat) (h : k + n ≤ x.length) :
    ((ctrBytes key iv off x).drop k).take n = ctrBytes key iv (off + k) ((x.drop k).take n) := by
  have l1 := ctrBytes_len hk iv off x
  have l2 := ctrBytes_len hk iv (off + k) ((x.drop k).take n)
  have l3 : ((x.drop k).take n).length = n := by simp; omega
  apply ext_getD (by simp [l1, l2, l3]; omega)
  intro i hi
  have hi : i < n := by simp [l1] at hi; omega
  have g : ∀ l : List (BitVec 8), ((l.drop k).take n).getD i 0 = l.getD (k + i) 0 := by
    intro l
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, if_pos hi, List.getElem?_drop]
  rw [g, ctrBytes_get hk iv off x (k + i) (by omega),
    ctrBytes_get hk iv (off + k) _ i (by omega), g, Nat.add_assoc]

/-- A block-aligned piece of the message is `GCTR` from the counter block at its position: what a
`ctr32` routine computes. -/
theorem ctrBytes_gctr (off : Nat) (x : List (BitVec 8)) (h : off % 16 = 0) :
    gctr key (incN (off / 16 + 1) (preCounter key iv)) x = ctrBytes key iv off x := by
  obtain ⟨h1, h2⟩ := gctr_get key ks hk _ (incN (off / 16 + 1) (preCounter key iv)) x rfl
  apply ext_getD (by rw [h1, ctrBytes_len hk])
  intro i hi
  rw [h2 i (by omega), ctrBytes_get hk iv off x i (by omega)]
  unfold kbyte
  rw [incN_add, show (off + i) / 16 + 1 = i / 16 + (off / 16 + 1) by omega,
    show (off + i) % 16 = i % 16 by omega]

end

/-! ## Slices -/

theorem take_add_slice (l : List (BitVec 8)) (k n : Nat) :
    l.take (k + n) = l.take k ++ (l.drop k).take n := List.take_add

/-- `y.take (k + 1)` from `y.take k`. -/
theorem take_succ_getD (l : List (BitVec 8)) (k : Nat) (h : k < l.length) :
    l.take (k + 1) = l.take k ++ [l.getD k 0] := by
  rw [List.take_succ_eq_append_getElem h, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h,
    Option.getD_some]

/-! ## The representation -/

/-- The context bytes `cb` of a message with ciphertext `C` (`MsgRep … (some C)` unfolded). -/
structure CtOk (cb key iv A C : List (BitVec 8)) : Prop where
  ek0 : (cb.drop 32).take 16 = Fips197.encrypt key (bytesOfBlock (preCounter key iv))
  alen : uAt 8 cb 48 = A.length
  clen : uAt 8 cb 56 = C.length
  yi : cb.take 16 = bytesOfBlock (incN (1 + (C.length + 15) / 16) (preCounter key iv))
  eki : C.length % 16 ≠ 0 → (cb.drop 16).take 16 =
    Fips197.encrypt key (bytesOfBlock (incN ((C.length + 15) / 16) (preCounter key iv)))
  mlt : uAt 4 cb 376 < 32
  mmod : uAt 4 cb 376 % 16 = C.length % 16
  mzero : C.length % 16 = 0 → uAt 4 cb 376 = 0
  ares : uAt 4 cb 380 = 0
  pend : Pend (hashKey key) ((cb.drop 64).take 16) ((cb.drop 400).take (uAt 4 cb 376))
    (zeroPad16 A ++ C)

theorem xn_length {cb : List (BitVec 8)} (hcb : cb.length = 448) {m : Nat} (hm : m < 32) :
    ((cb.drop 400).take m).length = m := by
  simp [hcb]; omega

theorem msgRep_of {cb key iv A C : List (BitVec 8)} (hcb : cb.length = 448)
    (h : CtOk cb key iv A C) : MsgRep cb key iv A (some C) := by
  refine ⟨h.ek0, h.alen, h.clen, h.yi, h.eki, h.mlt, h.mmod, h.mzero, h.ares, fun t ht => ?_⟩
  exact h.pend t (by rw [xn_length hcb h.mlt]; exact ht)

/-- What every represented state with an IV gives at the start of a call. -/
structure MsgIn (cb key iv A : List (BitVec 8)) (ct : Option (List (BitVec 8))) : Prop where
  ek0 : (cb.drop 32).take 16 = Fips197.encrypt key (bytesOfBlock (preCounter key iv))
  alen : uAt 8 cb 48 = A.length
  clen : uAt 8 cb 56 = (ct.getD []).length
  yi : cb.take 16 =
    bytesOfBlock (incN (1 + ((ct.getD []).length + 15) / 16) (preCounter key iv))
  eki : (ct.getD []).length % 16 ≠ 0 → (cb.drop 16).take 16 =
    Fips197.encrypt key
      (bytesOfBlock (incN (((ct.getD []).length + 15) / 16) (preCounter key iv)))
  mlt : uAt 4 cb 376 < 32
  mmod : uAt 4 cb 376 % 16 = (ct.getD []).length % 16
  mzero : (ct.getD []).length % 16 = 0 → uAt 4 cb 376 = 0
  /-- either the AAD ends in a partial block still to be hashed (`ares ≠ 0`, first call) or the
  GHASH state stands for `pad(A) ‖ C` -/
  state : (uAt 4 cb 380 ≠ 0 ∧ ct = none ∧ uAt 4 cb 376 = 0 ∧
      Pend (hashKey key) (bytesOfBlock 0#128) ((cb.drop 64).take 16) (zeroPad16 A)) ∨
    (uAt 4 cb 380 = 0 ∧ Pend (hashKey key) ((cb.drop 64).take 16)
      ((cb.drop 400).take (uAt 4 cb 376)) (zeroPad16 A ++ ct.getD []))

theorem msgRep_cases {cb key iv A : List (BitVec 8)} {ct : Option (List (BitVec 8))}
    (hcb : cb.length = 448) (h : MsgRep cb key iv A ct) : MsgIn cb key iv A ct := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  cases ct with
  | none =>
    obtain ⟨ha, hx⟩ := h9
    have hm : uAt 4 cb 376 = 0 := h8 rfl
    by_cases e : A.length % 16 = 0
    · right
      refine ⟨by omega, ?_⟩
      rw [hm, hx, List.take_zero]
      simpa using pend_aad_whole (hashKey key) A e
    · left
      refine ⟨by omega, rfl, hm, ?_⟩
      rw [hx]
      exact pend_aad_part (hashKey key) A e
  | some C =>
    obtain ⟨ha, hp⟩ := h9
    refine Or.inr ⟨ha, fun t ht => hp t ?_⟩
    rwa [xn_length hcb h6] at ht

end AesGcm128.C

end
end

section
section
/-! # Separation-logic heap algebra

Ported from google-deepmind/code-verification @ 8c8d371f (Apache-2.0),
`arm64-semantics/ProofLib/CoreLemmas.lean` and `ProofLib/SepLogic/Model.lean`: the plain lemmas
about `Heap.Disjoint`, `Heap.union`, `Heap.Matches` and `sepConj`, with ProofLib's custom simp
attributes removed. -/

set_option autoImplicit false

namespace Arm64

namespace SepProp
theorem satisfies_iff {P : SepProp} {m : Memory} :
    (m ⊨ P) ↔ ∃ h : Heap, P.holds h ∧ h.Matches m := Iff.rfl
theorem entails_iff {P Q : SepProp} : (P ⊢ Q) ↔ ∀ h : Heap, P.holds h → Q.holds h := Iff.rfl
theorem holds_emp_iff {h : Heap} : (emp : SepProp).holds h ↔ h = Heap.empty := Iff.rfl
theorem holds_sepConj_iff {P Q : SepProp} {h : Heap} :
    (P ∗ Q).holds h ↔
      ∃ h₁ h₂ : Heap, h₁.Disjoint h₂ ∧ h = h₁.union h₂ ∧ P.holds h₁ ∧ Q.holds h₂ := Iff.rfl
theorem holds_sepExists_iff {α : Sort _} {P : α → SepProp} {h : Heap} :
    (sepExists P).holds h ↔ ∃ x, (P x).holds h := Iff.rfl
end SepProp

theorem holds_pointsTo8_iff {a : BitVec 64} {v : BitVec 8} {h : Heap} :
    (pointsTo8 a v).holds h ↔ h = Heap.singleton a v := Iff.rfl
theorem holds_pointsTo8RO_iff {a : BitVec 64} {v : BitVec 8} {h : Heap} :
    (pointsTo8RO a v).holds h ↔ h = Heap.singletonRO a v := Iff.rfl

namespace Heap

theorem Disjoint.symm {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) : h₂.Disjoint h₁ := by
  refine ⟨fun a => ?_, fun γ k => (hd.2.1 γ k).symm, fun γ k => (hd.2.2.1 γ k).symm,
    fun γ k oa v h => hd.2.2.2.1 γ k oa v h.symm, fun a => (hd.2.2.2.2 a).symm⟩
  rcases hd.1 a with h1 | h2 | ⟨b, h1, h2⟩
  · exact Or.inr (Or.inl h1)
  · exact Or.inl h2
  · exact Or.inr (Or.inr ⟨b, h2, h1⟩)

theorem Disjoint.of_phys_left {h₁ h₂ : Heap}
    (ha : h₁.auth = fun _ _ => none := by rfl)
    (hf : h₁.frag = fun _ _ => none := by rfl)
    (hp : ∀ a, h₁.phys a = none ∨ h₂.phys a = none ∨
      ∃ b, h₁.phys a = some (.ro b) ∧ h₂.phys a = some (.ro b))
    (hm : h₁.mapped = fun _ => false := by rfl) :
    h₁.Disjoint h₂ := by
  refine ⟨hp, fun γ k => Or.inl (congrFun (congrFun ha γ) k),
    fun γ k => Or.inl (congrFun (congrFun hf γ) k), fun γ k oa v h => ?_,
    fun a => Or.inl (congrFun hm a)⟩
  rcases h with ⟨h1, _⟩ | ⟨_, h1⟩
  · rw [congrFun (congrFun ha γ) k] at h1; contradiction
  · rw [congrFun (congrFun hf γ) k] at h1; contradiction

@[simp]
theorem disjoint_empty_left (h : Heap) : Heap.empty.Disjoint h :=
  Disjoint.of_phys_left rfl rfl (fun _ => Or.inl rfl)

@[simp]
theorem disjoint_empty_right (h : Heap) : h.Disjoint Heap.empty :=
  (disjoint_empty_left h).symm

@[simp]
theorem union_empty_left (h : Heap) : Heap.empty.union h = h := by
  cases h; rfl

@[simp]
theorem union_empty_right (h : Heap) : h.union Heap.empty = h := by
  apply Heap.ext
  · funext a; dsimp [union, empty]; cases h.phys a <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.auth γ k <;> rfl
  · funext γ k; dsimp [union, empty]; cases h.frag γ k <;> rfl
  · funext a; dsimp [union, empty]; cases h.mapped a <;> rfl

theorem union_comm_of_disjoint {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) :
    h₁.union h₂ = h₂.union h₁ := by
  apply Heap.ext
  · funext a; dsimp [union]
    rcases hd.1 a with h1 | h2 | ⟨b, h1, h2⟩
    · rw [h1]; cases h₂.phys a <;> rfl
    · rw [h2]; cases h₁.phys a <;> rfl
    · rw [h1, h2]
  · funext γ k; dsimp [union]
    rcases hd.2.1 γ k with h1 | h2
    · rw [h1]; cases h₂.auth γ k <;> rfl
    · rw [h2]; cases h₁.auth γ k <;> rfl
  · funext γ k; dsimp [union]
    rcases hd.2.2.1 γ k with h1 | h2
    · rw [h1]; cases h₂.frag γ k <;> rfl
    · rw [h2]; cases h₁.frag γ k <;> rfl
  · funext a; dsimp [union]
    rcases hd.2.2.2.2 a with h1 | h2
    · rw [h1]; cases h₂.mapped a <;> rfl
    · rw [h2]; cases h₁.mapped a <;> rfl

theorem union_assoc (h₁ h₂ h₃ : Heap) :
    (h₁.union h₂).union h₃ = h₁.union (h₂.union h₃) := by
  apply Heap.ext
  · funext a; dsimp [union]; cases h₁.phys a <;> rfl
  · funext γ k; dsimp [union]; cases h₁.auth γ k <;> rfl
  · funext γ k; dsimp [union]; cases h₁.frag γ k <;> rfl
  · funext a; dsimp [union]; cases h₁.mapped a <;> rfl

theorem disjoint_union_left {h₁ h₂ h₃ : Heap} (hd12 : h₁.Disjoint h₂) :
    (h₁.union h₂).Disjoint h₃ ↔ h₁.Disjoint h₃ ∧ h₂.Disjoint h₃ := by
  constructor
  · intro hd
    have hphys1 : ∀ a, h₁.phys a = none ∨ h₃.phys a = none ∨
        ∃ b, h₁.phys a = some (.ro b) ∧ h₃.phys a = some (.ro b) := by
      intro a
      rcases hd.1 a with hu | h3 | ⟨b, hu, h3⟩
      · dsimp [union] at hu; cases h : h₁.phys a <;> simp_all
      · exact Or.inr (Or.inl h3)
      · dsimp [union] at hu
        cases h : h₁.phys a with
        | none => exact Or.inl rfl
        | some c => rw [h] at hu; exact Or.inr (Or.inr ⟨b, hu, h3⟩)
    have hphys2 : ∀ a, h₂.phys a = none ∨ h₃.phys a = none ∨
        ∃ b, h₂.phys a = some (.ro b) ∧ h₃.phys a = some (.ro b) := by
      intro a
      rcases hd.1 a with hu | h3 | ⟨b, hu, h3⟩
      · dsimp [union] at hu; cases h : h₁.phys a <;> simp_all
      · exact Or.inr (Or.inl h3)
      · dsimp [union] at hu
        cases h : h₁.phys a with
        | none => rw [h] at hu; exact Or.inr (Or.inr ⟨b, hu, h3⟩)
        | some c =>
          rw [h] at hu
          rcases hd12.1 a with h1 | h2 | ⟨b', h1, h2⟩
          · rw [h] at h1; contradiction
          · exact Or.inl h2
          · rw [h1] at h; cases h; cases hu; exact Or.inr (Or.inr ⟨b, h2, h3⟩)
    have hauth1 : ∀ γ k, h₁.auth γ k = none ∨ h₃.auth γ k = none := by
      intro γ k
      rcases hd.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.auth γ k <;> simp_all
      · exact Or.inr h3
    have hauth2 : ∀ γ k, h₂.auth γ k = none ∨ h₃.auth γ k = none := by
      intro γ k
      rcases hd.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.auth γ k <;> simp_all
      · exact Or.inr h3
    have hfrag1 : ∀ γ k, h₁.frag γ k = none ∨ h₃.frag γ k = none := by
      intro γ k
      rcases hd.2.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.frag γ k <;> simp_all
      · exact Or.inr h3
    have hfrag2 : ∀ γ k, h₂.frag γ k = none ∨ h₃.frag γ k = none := by
      intro γ k
      rcases hd.2.2.1 γ k with hu | h3
      · dsimp [union] at hu; cases h : h₁.frag γ k <;> simp_all
      · exact Or.inr h3
    have hcompat1 : ∀ γ k oa v,
        ((h₁.auth γ k = some oa ∧ h₃.frag γ k = some v) ∨
         (h₃.auth γ k = some oa ∧ h₁.frag γ k = some v)) → oa = some v := by
      intro γ k oa v h
      apply hd.2.2.2.1 γ k oa v
      rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      ·exact Or.inl ⟨by dsimp [union]; rw [ha], hf⟩
      · exact Or.inr ⟨ha, by dsimp [union]; rw [hf]⟩
    have hcompat2 : ∀ γ k oa v,
        ((h₂.auth γ k = some oa ∧ h₃.frag γ k = some v) ∨
         (h₃.auth γ k = some oa ∧ h₂.frag γ k = some v)) → oa = some v := by
      intro γ k oa v h
      apply hd.2.2.2.1 γ k oa v
      rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      · rcases hd12.2.1 γ k with h1 | h2
        · exact Or.inl ⟨by dsimp [union]; rw [h1, ha], hf⟩
        · rw [ha] at h2; contradiction
      · rcases hd12.2.2.1 γ k with h1 | h2
        · exact Or.inr ⟨ha, by dsimp [union]; rw [h1, hf]⟩
        · rw [hf] at h2; contradiction
    have hmapped1 : ∀ a, h₁.mapped a = false ∨ h₃.mapped a = false := by
      intro a
      rcases hd.2.2.2.2 a with hu | h3
      · dsimp [union] at hu; cases h : h₁.mapped a <;> simp_all
      · exact Or.inr h3
    have hmapped2 : ∀ a, h₂.mapped a = false ∨ h₃.mapped a = false := by
      intro a
      rcases hd.2.2.2.2 a with hu | h3
      · dsimp [union] at hu; cases h : h₁.mapped a <;> simp_all
      · exact Or.inr h3
    exact ⟨⟨hphys1, hauth1, hfrag1, hcompat1, hmapped1⟩, ⟨hphys2, hauth2, hfrag2, hcompat2, hmapped2⟩⟩
  · rintro ⟨hd1, hd2⟩
    refine ⟨fun a => ?_, fun γ k => ?_, fun γ k => ?_, fun γ k oa v h => ?_, fun a => ?_⟩
    · dsimp [union]
      cases h : h₁.phys a with
      | none => exact hd2.1 a
      | some c =>
        rcases hd1.1 a with h1 | h3 | ⟨b, h1, h3⟩
        · rw [h] at h1; contradiction
        · exact Or.inr (Or.inl h3)
        · rw [h] at h1; exact Or.inr (Or.inr ⟨b, h1, h3⟩)
    · dsimp [union]
      cases h : h₁.auth γ k with
      | none => exact hd2.2.1 γ k
      | some oa =>
        rcases hd1.2.1 γ k with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3
    · dsimp [union]
      cases h : h₁.frag γ k with
      | none => exact hd2.2.2.1 γ k
      | some v =>
        rcases hd1.2.2.1 γ k with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3
    · rcases h with ⟨ha, hf⟩ | ⟨ha, hf⟩
      · dsimp [union] at ha
        cases h1 : h₁.auth γ k with
        | none =>
          rw [h1] at ha
          exact hd2.2.2.2.1 γ k oa v (Or.inl ⟨ha, hf⟩)
        | some oa' =>
          rw [h1] at ha; cases ha
          exact hd1.2.2.2.1 γ k oa v (Or.inl ⟨h1, hf⟩)
      · dsimp [union] at hf
        cases h1 : h₁.frag γ k with
        | none =>
          rw [h1] at hf
          exact hd2.2.2.2.1 γ k oa v (Or.inr ⟨ha, hf⟩)
        | some v' =>
          rw [h1] at hf; cases hf
          exact hd1.2.2.2.1 γ k oa v (Or.inr ⟨ha, h1⟩)
    · dsimp [union]
      cases h : h₁.mapped a with
      | false => exact hd2.2.2.2.2 a
      | true =>
        rcases hd1.2.2.2.2 a with h1 | h3
        · rw [h] at h1; contradiction
        · exact Or.inr h3

theorem disjoint_union_right {h₁ h₂ h₃ : Heap} (hd23 : h₂.Disjoint h₃) :
    h₁.Disjoint (h₂.union h₃) ↔ h₁.Disjoint h₂ ∧ h₁.Disjoint h₃ := by
  constructor
  · intro hd
    have hd' := (disjoint_union_left hd23).mp hd.symm
    exact ⟨hd'.1.symm, hd'.2.symm⟩
  · rintro ⟨hd1, hd2⟩
    exact ((disjoint_union_left hd23).mpr ⟨hd1.symm, hd2.symm⟩).symm

theorem GhostValid.of_union_left {h₁ h₂ : Heap} (hv : (h₁.union h₂).GhostValid) :
    h₁.GhostValid := by
  rcases hv with ⟨b, hb⟩
  refine ⟨b, fun γ hγ k => ?_⟩
  have ⟨hau, hfu⟩ := hb γ hγ k
  dsimp [Heap.union] at hau hfu
  constructor
  · cases h : h₁.auth γ k with
    | none => rfl
    | some _ => rw [h] at hau; contradiction
  · cases h : h₁.frag γ k with
    | none => rfl
    | some _ => rw [h] at hfu; contradiction

theorem Matches.of_union_left {h₁ h₂ : Heap} {m : Memory}
    (hm : (h₁.union h₂).Matches m) :
    h₁.Matches m :=
  ⟨fun a c h1 => hm.1 a c (by dsimp [Heap.union]; rw [h1]),
    GhostValid.of_union_left hm.2.1,
    fun a h1 => hm.2.2 a (by dsimp [Heap.union]; rw [h1, Bool.true_or])⟩

end Heap

theorem Entails.refl (P : SepProp) : P ⊢ P := SepProp.entails_iff.mpr fun _ h => h

theorem Entails.trans {P Q R : SepProp} (h1 : P ⊢ Q) (h2 : Q ⊢ R) : P ⊢ R :=
  SepProp.entails_iff.mpr fun h hp => SepProp.entails_iff.mp h2 h (SepProp.entails_iff.mp h1 h hp)

theorem Satisfies.mono {P Q : SepProp} (h : P ⊢ Q) {m : Memory} (hm : m ⊨ P) : m ⊨ Q := by
  rcases SepProp.satisfies_iff.mp hm with ⟨hp, hP, hM⟩
  exact SepProp.satisfies_iff.mpr ⟨hp, SepProp.entails_iff.mp h hp hP, hM⟩











theorem sepConj_comm (P Q : SepProp) : (P ∗ Q) = (Q ∗ P) := by
  ext h
  simp only [SepProp.holds_sepConj_iff]
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, hp, hq⟩
    exact ⟨h₂, h₁, hd.symm, Heap.union_comm_of_disjoint hd, hq, hp⟩
  · rintro ⟨h₁, h₂, hd, rfl, hq, hp⟩
    exact ⟨h₂, h₁, hd.symm, Heap.union_comm_of_disjoint hd, hp, hq⟩



@[simp]
theorem sepConj_assoc (P Q R : SepProp) : ((P ∗ Q) ∗ R) = (P ∗ (Q ∗ R)) := by
  ext h
  simp only [SepProp.holds_sepConj_iff]
  constructor
  · rintro ⟨h₁₂, h₃, hd12_3, rfl, ⟨h₁, h₂, hd1_2, rfl, hp, hq⟩, hr⟩
    have ⟨hd1_3, hd2_3⟩ := (Heap.disjoint_union_left hd1_2).mp hd12_3
    exact ⟨h₁, h₂.union h₃, (Heap.disjoint_union_right hd2_3).mpr ⟨hd1_2, hd1_3⟩,
      Heap.union_assoc h₁ h₂ h₃, hp, ⟨h₂, h₃, hd2_3, rfl, hq, hr⟩⟩
  · rintro ⟨h₁, h₂₃, hd1_23, rfl, hp, ⟨h₂, h₃, hd2_3, rfl, hq, hr⟩⟩
    have ⟨hd1_2, hd1_3⟩ := (Heap.disjoint_union_right hd2_3).mp hd1_23
    exact ⟨h₁.union h₂, h₃, (Heap.disjoint_union_left hd1_2).mpr ⟨hd1_3, hd2_3⟩,
      (Heap.union_assoc h₁ h₂ h₃).symm, ⟨h₁, h₂, hd1_2, rfl, hp, hq⟩, hr⟩

instance instAssociativeSepConj : Std.Associative SepProp.sepConj where
  assoc := sepConj_assoc

instance instCommutativeSepConj : Std.Commutative SepProp.sepConj where
  comm := sepConj_comm

theorem Entails.of_eq {P Q : SepProp} (heq : P = Q := by ac_rfl) : P ⊢ Q :=
  heq ▸ Entails.refl P

theorem Satisfies.of_eq {P Q : SepProp} {m : Memory}
    (h : m ⊨ P) (heq : P = Q := by ac_rfl) : m ⊨ Q :=
  heq ▸ h

@[simp]
theorem emp_sepConj (P : SepProp) : (SepProp.emp ∗ P) = P := by
  ext h
  simp only [SepProp.holds_sepConj_iff, SepProp.holds_emp_iff]
  constructor
  · rintro ⟨h₁, h₂, _, rfl, rfl, hp⟩
    simpa using hp
  · intro hp
    exact ⟨Heap.empty, h, Heap.disjoint_empty_left h, (Heap.union_empty_left h).symm, rfl, hp⟩

@[simp]
theorem sepConj_emp (P : SepProp) : (P ∗ SepProp.emp) = P := by
  rw [sepConj_comm, emp_sepConj]


end Arm64

end
end

section
section
/-! # Byte-slice ownership: reads, writes, splits

Plain-Lean replacements for the parts of DeepMind's ProofLib (google-deepmind/code-verification
@ 8c8d371f, Apache-2.0, `ProofLib/SepLogic/Bytes.lean`) that the x25519 ladder proofs use:
`a ↦ₛ bs` owns `bs` at `a`; a store to an owned byte updates the list; `pointsTo64` and `memRegion`
are byte slices. -/

set_option autoImplicit false

namespace Arm64

theorem pointsToBytes_cons (a : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8)) :
    (a ↦ₛ (b :: bs)) = (a ↦₈ b) ∗ ((a + 1#64) ↦ₛ bs) := rfl
theorem pointsToBytes_nil (a : BitVec 64) : (a ↦ₛ ([] : List (BitVec 8))) = emp := rfl
theorem pointsToBytesRO_cons (a : BitVec 64) (b : BitVec 8) (bs : List (BitVec 8)) :
    (a ↦ᵣ (b :: bs)) = (a ↦₈ᵣ b) ∗ ((a + 1#64) ↦ᵣ bs) := rfl
theorem pointsToBytesRO_nil (a : BitVec 64) : (a ↦ᵣ ([] : List (BitVec 8))) = emp := rfl

namespace Heap

/-- `h` with the cell at `x` replaced by `c`. -/
def upd (h : Heap) (x : BitVec 64) (c : HeapCell) : Heap :=
  { h with phys := fun y => if y = x then some c else h.phys y }

theorem upd_union_left (h₁ h₂ : Heap) (x : BitVec 64) (c : HeapCell) :
    (h₁.union h₂).upd x c = (h₁.upd x c).union h₂ := by
  apply Heap.ext
  · funext y; by_cases hy : y = x <;> simp [upd, union, hy]
  · rfl
  · rfl
  · rfl

theorem upd_union_right (h₁ h₂ : Heap) (x : BitVec 64) (c : HeapCell) (hx : h₁.phys x = none) :
    (h₁.union h₂).upd x c = h₁.union (h₂.upd x c) := by
  apply Heap.ext
  · funext y; by_cases hy : y = x
    · subst hy; simp [upd, union, hx]
    · simp [upd, union, hy]
  · rfl
  · rfl
  · rfl

theorem Disjoint.upd_left {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} (c : HeapCell)
    (hx : h₂.phys x = none) : (h₁.upd x c).Disjoint h₂ := by
  refine ⟨fun y => ?_, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2⟩
  by_cases hy : y = x
  · subst hy; exact Or.inr (Or.inl hx)
  · simp only [upd, hy, if_false]; exact hd.1 y

theorem Disjoint.upd_right {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} (c : HeapCell)
    (hx : h₁.phys x = none) : h₁.Disjoint (h₂.upd x c) :=
  (hd.symm.upd_left c hx).symm

theorem rw_phys_right_none {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} {b : BitVec 8}
    (hx : h₁.phys x = some (.rw b)) : h₂.phys x = none := by
  rcases hd.1 x with h | h | ⟨b', h1, _⟩
  · rw [hx] at h; cases h
  · exact h
  · rw [hx] at h1; cases h1

theorem rw_phys_left_none {h₁ h₂ : Heap} (hd : h₁.Disjoint h₂) {x : BitVec 64} {b : BitVec 8}
    (hx : h₂.phys x = some (.rw b)) : h₁.phys x = none :=
  rw_phys_right_none hd.symm hx

end Heap

/-! ## Memory facts about `write8` -/

namespace Memory

theorem read8_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).read8 x = v := by
  simp [write8, read8]

theorem read8_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).read8 y = m.read8 y := by
  simp [write8, read8, h]

theorem perm_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).perm y = m.perm y := by
  by_cases h : y = x
  · subst h; simp only [write8, perm, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, perm, h]

theorem isAnon_write8' (m : Memory) (x y : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isAnon y = m.isAnon y := by
  by_cases h : y = x
  · subst h; simp only [write8, isAnon, rawPerm, if_true]
    cases hc : m.cells y with
    | none => rfl
    | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl
  · simp [write8, isAnon, h]

theorem isLazyFree_write8_same' (m : Memory) (x : BitVec 64) (v : BitVec 8) :
    (m.write8 x v).isLazyFree x = false := by
  simp only [write8, isLazyFree, rawPerm, if_true]
  cases hc : m.cells x with
  | none => rfl
  | some c => obtain ⟨p, b⟩ := c; cases p <;> rfl

theorem isLazyFree_write8_ne' (m : Memory) {x y : BitVec 64} (v : BitVec 8) (h : y ≠ x) :
    (m.write8 x v).isLazyFree y = m.isLazyFree y := by
  simp [write8, isLazyFree, h]

end Memory

namespace Heap

theorem Matches.upd_write {h : Heap} {m : Memory} (hm : h.Matches m) {x : BitVec 64} {b : BitVec 8}
    (hx : h.phys x = some (.rw b)) (v : BitVec 8) :
    (h.upd x (.rw v)).Matches (m.write8 x v) := by
  refine ⟨fun y c hy => ?_, hm.2.1, fun y hy => ?_⟩
  · by_cases hyx : y = x
    · subst hyx
      simp only [upd, if_true, Option.some.injEq] at hy
      subst hy
      have h0 := hm.1 y _ hx
      simp only at h0
      refine ⟨Memory.read8_write8_same' _ _ _, ?_, Memory.isLazyFree_write8_same' _ _ _⟩
      rw [Memory.perm_write8']; exact h0.2.1
    · simp only [upd, hyx, if_false] at hy
      have h0 := hm.1 y c hy
      rw [Memory.read8_write8_ne' _ _ hyx, Memory.perm_write8', Memory.isLazyFree_write8_ne' _ _ hyx]
      exact h0
  · have h0 := hm.2.2 y hy
    rw [Memory.perm_write8', Memory.isAnon_write8']; exact h0

end Heap

/-! ## Byte slices as heaps -/

theorem bytes_phys : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h → ∀ (j : Nat) (hj : j < bs.length),
      h.phys (a + BitVec.ofNat 64 j) = some (.rw bs[j])
  | _, [], _, _, j, hj => by simp at hj
  | a, b :: bs, h, hh, j, hj => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    cases j with
    | zero => simp [Heap.union, Heap.singleton]
    | succ j =>
      have ih := bytes_phys h2h j (by simp at hj; omega)
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      have hne : a + 1#64 + BitVec.ofNat 64 j ≠ a := by
        intro he
        have := Heap.rw_phys_left_none hd ih
        rw [he] at this; simp [Heap.singleton] at this
      rw [ha]
      simp only [Heap.union, Heap.singleton, hne, if_false, ih, List.getElem_cons_succ]

theorem bytesRO_phys : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ᵣ bs).holds h → ∀ (j : Nat) (hj : j < bs.length),
      h.phys (a + BitVec.ofNat 64 j) = some (.ro bs[j])
  | _, [], _, _, j, hj => by simp at hj
  | a, b :: bs, h, hh, j, hj => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8RO_iff] at h1e; subst h1e
    cases j with
    | zero => simp [Heap.union, Heap.singletonRO]
    | succ j =>
      have ih := bytesRO_phys h2h j (by simp at hj; omega)
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      rw [ha]
      by_cases hne : a + 1#64 + BitVec.ofNat 64 j = a
      · -- both sides own the same read-only cell: the values agree by disjointness
        rcases hd.1 a with h0 | h0 | ⟨c, h1c, h2c⟩
        · simp [Heap.singletonRO] at h0
        · rw [← hne] at h0; rw [ih] at h0; cases h0
        · simp only [Heap.singletonRO, if_true, Option.some.injEq, HeapCell.ro.injEq] at h1c
          rw [← hne] at h2c; rw [ih] at h2c
          simp only [Option.some.injEq, HeapCell.ro.injEq] at h2c
          simp only [Heap.union, Heap.singletonRO, hne, if_true, List.getElem_cons_succ]
          rw [h1c, h2c]
      · simp only [Heap.union, Heap.singletonRO, hne, if_false, ih, List.getElem_cons_succ]

theorem bytes_upd : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h → ∀ (j : Nat) (hj : j < bs.length) (v : BitVec 8),
      (a ↦ₛ bs.set j v).holds (h.upd (a + BitVec.ofNat 64 j) (.rw v))
  | _, [], _, _, j, hj, _ => by simp at hj
  | a, b :: bs, h, hh, j, hj, v => by
    obtain ⟨h1, h2, hd, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    have h2a : h2.phys a = none :=
      Heap.rw_phys_right_none hd (b := b) (by simp [Heap.singleton])
    cases j with
    | zero =>
      simp only [List.set_cons_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
      rw [Heap.upd_union_left]
      refine SepProp.holds_sepConj_iff.mpr ⟨Heap.singleton a v, h2, ?_, ?_, rfl, h2h⟩
      · exact Heap.Disjoint.of_phys_left rfl rfl (fun y => by
          by_cases hy : y = a
          · subst hy; exact Or.inr (Or.inl h2a)
          · exact Or.inl (by simp [Heap.singleton, hy])) rfl
      · apply Heap.ext
        · funext y; by_cases hy : y = a <;> simp [Heap.upd, Heap.union, Heap.singleton, hy]
        · rfl
        · rfl
        · rfl
    | succ j =>
      have hj' : j < bs.length := by simp at hj; omega
      have ih := bytes_upd h2h j hj' v
      have ha : a + BitVec.ofNat 64 (j + 1) = a + 1#64 + BitVec.ofNat 64 j := by
        rw [BitVec.add_assoc]; congr 1; bv_omega
      have hph := bytes_phys h2h j hj'
      have hne : a + 1#64 + BitVec.ofNat 64 j ≠ a := by
        intro he; rw [he] at hph; rw [h2a] at hph; cases hph
      have h1x : (Heap.singleton a b).phys (a + 1#64 + BitVec.ofNat 64 j) = none := by
        simp [Heap.singleton, hne]
      rw [ha, Heap.upd_union_right _ _ _ _ h1x, List.set_cons_succ]
      exact SepProp.holds_sepConj_iff.mpr ⟨_, _, hd.upd_right _ h1x, rfl, rfl, ih⟩

/-! ## Satisfaction-level reads and writes -/

theorem sat_bytes_read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (j : Nat) (hj : j < bs.length) :
    m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧ m.perm (a + BitVec.ofNat 64 j) = some Perm.rw ∧
      m.isLazyFree (a + BitVec.ofNat 64 j) = false := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, _⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytes_phys h1h j hj
  have := (Heap.Matches.of_union_left hm).1 _ _ hp
  exact this

theorem sat_bytesRO_read {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ᵣ bs) ∗ F) (j : Nat) (hj : j < bs.length) :
    m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧ (m.perm (a + BitVec.ofNat 64 j)).r = true ∧
      m.isLazyFree (a + BitVec.ofNat 64 j) = false := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, _⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytesRO_phys h1h j hj
  have := (Heap.Matches.of_union_left hm).1 _ _ hp
  exact this

theorem sat_bytes_write {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (j : Nat) (hj : j < bs.length) (v : BitVec 8) :
    (m.write8 (a + BitVec.ofNat 64 j) v) ⊨ (a ↦ₛ bs.set j v) ∗ F := by
  obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
  obtain ⟨h1, h2, hd, rfl, h1h, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
  have hp := bytes_phys h1h j hj
  refine SepProp.satisfies_iff.mpr ⟨(h1.upd (a + BitVec.ofNat 64 j) (.rw v)).union h2, ?_, ?_⟩
  · exact SepProp.holds_sepConj_iff.mpr ⟨_, _, hd.upd_left _ (Heap.rw_phys_right_none hd hp), rfl,
      bytes_upd h1h j hj v, h2h⟩
  · rw [← Heap.upd_union_left]
    exact hm.upd_write (b := bs[j]) (by simp [Heap.union, hp]) v

/-! ## Splitting byte slices -/

theorem pointsToBytes_append (a : BitVec 64) (xs ys : List (BitVec 8)) :
    (a ↦ₛ (xs ++ ys)) = (a ↦ₛ xs) ∗ ((a + BitVec.ofNat 64 xs.length) ↦ₛ ys) := by
  induction xs generalizing a with
  | nil => simp [pointsToBytes_nil]
  | cons x xs ih =>
    rw [List.cons_append, pointsToBytes_cons, pointsToBytes_cons, ih, sepConj_assoc]
    have e : a + 1#64 + BitVec.ofNat 64 xs.length = a + BitVec.ofNat 64 (x :: xs).length := by
      simp only [List.length_cons]; rw [BitVec.add_assoc]; congr 1; bv_omega
    rw [e]

theorem pointsToBytesRO_append (a : BitVec 64) (xs ys : List (BitVec 8)) :
    (a ↦ᵣ (xs ++ ys)) = (a ↦ᵣ xs) ∗ ((a + BitVec.ofNat 64 xs.length) ↦ᵣ ys) := by
  induction xs generalizing a with
  | nil => simp [pointsToBytesRO_nil]
  | cons x xs ih =>
    rw [List.cons_append, pointsToBytesRO_cons, pointsToBytesRO_cons, ih, sepConj_assoc]
    have e : a + 1#64 + BitVec.ofNat 64 xs.length = a + BitVec.ofNat 64 (x :: xs).length := by
      simp only [List.length_cons]; rw [BitVec.add_assoc]; congr 1; bv_omega
    rw [e]

theorem pointsToBytes_split (a : BitVec 64) (bs : List (BitVec 8)) (n : Nat) (hn : n ≤ bs.length) :
    (a ↦ₛ bs) = (a ↦ₛ bs.take n) ∗ ((a + BitVec.ofNat 64 n) ↦ₛ bs.drop n) := by
  have h := pointsToBytes_append a (bs.take n) (bs.drop n)
  rw [List.take_append_drop, List.length_take_of_le hn] at h
  exact h

/-- Unpack a 64-bit word into its 8 little-endian bytes. -/
def unpack64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

@[simp] theorem unpack64_length (v : BitVec 64) : (unpack64 v).length = 8 := rfl

theorem pointsTo64_eq_bytes (a : BitVec 64) (v : BitVec 64) :
    (a ↦₆₄ v) = (a ↦ₛ unpack64 v) := by
  simp only [pointsTo64, unpack64, pointsToBytes_cons, pointsToBytes_nil, sepConj_emp,
    BitVec.add_zero]
  have h2 : a + 1#64 + 1#64 = a + 2#64 := by bv_omega
  have h3 : a + 2#64 + 1#64 = a + 3#64 := by bv_omega
  have h4 : a + 3#64 + 1#64 = a + 4#64 := by bv_omega
  have h5 : a + 4#64 + 1#64 = a + 5#64 := by bv_omega
  have h6 : a + 5#64 + 1#64 = a + 6#64 := by bv_omega
  have h7 : a + 6#64 + 1#64 = a + 7#64 := by bv_omega
  rw [h2, h3, h4, h5, h6, h7]

end Arm64

end
end

section
section
/-! # Regions, existentials and pure facts

`memRegion a n` (a stack frame) is a byte slice of length `n` with unknown contents; pure
assertions and separating existentials move in and out of `⊨`. -/

set_option autoImplicit false

namespace Arm64

theorem sepConj_mono {P P' Q Q' : SepProp} (h1 : P ⊢ P') (h2 : Q ⊢ Q') : (P ∗ Q) ⊢ (P' ∗ Q') := by
  intro h hh
  obtain ⟨h₁, h₂, hd, rfl, hp, hq⟩ := SepProp.holds_sepConj_iff.mp hh
  exact SepProp.holds_sepConj_iff.mpr ⟨h₁, h₂, hd, rfl, h1 _ hp, h2 _ hq⟩

theorem sat_sep_mono {m : Memory} {P P' Q : SepProp} (hs : m ⊨ P ∗ Q) (h1 : P ⊢ P') :
    m ⊨ P' ∗ Q :=
  Satisfies.mono (sepConj_mono h1 (Entails.refl Q)) hs

theorem pure_sepConj_holds {φ : Prop} {P : SepProp} {h : Heap} :
    (⌜φ⌝ ∗ P).holds h ↔ φ ∧ P.holds h := by
  constructor
  · intro hh
    obtain ⟨h₁, h₂, _, rfl, ⟨rfl, hφ⟩, hp⟩ := SepProp.holds_sepConj_iff.mp hh
    exact ⟨hφ, by rw [Heap.union_empty_left]; exact hp⟩
  · rintro ⟨hφ, hp⟩
    exact SepProp.holds_sepConj_iff.mpr ⟨Heap.empty, h, Heap.disjoint_empty_left h,
      (Heap.union_empty_left h).symm, ⟨rfl, hφ⟩, hp⟩

theorem pure_sepConj_eq (φ : Prop) (hφ : φ) (P : SepProp) : (⌜φ⌝ ∗ P) = P := by
  ext h; rw [pure_sepConj_holds]; exact ⟨fun h => h.2, fun h => ⟨hφ, h⟩⟩

theorem sat_pure_sep {m : Memory} {φ : Prop} {P : SepProp} : (m ⊨ ⌜φ⌝ ∗ P) ↔ φ ∧ (m ⊨ P) := by
  constructor
  · intro hs
    obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
    have := pure_sepConj_holds.mp hh
    exact ⟨this.1, SepProp.satisfies_iff.mpr ⟨h, this.2, hm⟩⟩
  · rintro ⟨hφ, hs⟩
    obtain ⟨h, hh, hm⟩ := SepProp.satisfies_iff.mp hs
    exact SepProp.satisfies_iff.mpr ⟨h, pure_sepConj_holds.mpr ⟨hφ, hh⟩, hm⟩

theorem sepExists_sepConj {α : Sort _} (P : α → SepProp) (Q : SepProp) :
    ((∃∗ x, P x) ∗ Q) = ∃∗ x, (P x ∗ Q) := by
  ext h
  simp only [SepProp.holds_sepConj_iff, SepProp.holds_sepExists_iff]
  constructor
  · rintro ⟨h₁, h₂, hd, rfl, ⟨x, hp⟩, hq⟩; exact ⟨x, h₁, h₂, hd, rfl, hp, hq⟩
  · rintro ⟨x, h₁, h₂, hd, rfl, hp, hq⟩; exact ⟨h₁, h₂, hd, rfl, ⟨x, hp⟩, hq⟩

theorem sat_sepExists {m : Memory} {α : Sort _} {P : α → SepProp} :
    (m ⊨ ∃∗ x, P x) ↔ ∃ x, m ⊨ P x := by
  constructor
  · intro hs
    obtain ⟨h, ⟨x, hp⟩, hm⟩ := SepProp.satisfies_iff.mp hs
    exact ⟨x, SepProp.satisfies_iff.mpr ⟨h, hp, hm⟩⟩
  · rintro ⟨x, hs⟩
    obtain ⟨h, hp, hm⟩ := SepProp.satisfies_iff.mp hs
    exact SepProp.satisfies_iff.mpr ⟨h, ⟨x, hp⟩, hm⟩

theorem regionHeap_phys (base : BitVec 64) (len : Nat) (m : Memory) (y : BitVec 64) :
    (regionHeap base len m).phys y =
      if (y - base).toNat < len then some (.rw (m.read8 y)) else none := by
  unfold regionHeap InRegion; exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

/-! ## Byte-slice heaps carry no ghost state and nothing outside the slice -/

theorem bytes_shape : ∀ {a : BitVec 64} {bs : List (BitVec 8)} {h : Heap},
    (a ↦ₛ bs).holds h →
      h.auth = (fun _ _ => none) ∧ h.frag = (fun _ _ => none) ∧ h.mapped = (fun _ => false) ∧
      ∀ y, bs.length ≤ (y - a).toNat → h.phys y = none
  | a, [], h, hh => by
    rw [pointsToBytes_nil, SepProp.holds_emp_iff] at hh; subst hh
    exact ⟨rfl, rfl, rfl, fun _ _ => rfl⟩
  | a, b :: bs, h, hh => by
    obtain ⟨h1, h2, _, rfl, h1e, h2h⟩ := SepProp.holds_sepConj_iff.mp hh
    rw [holds_pointsTo8_iff] at h1e; subst h1e
    obtain ⟨ha, hf, hm, hp⟩ := bytes_shape h2h
    refine ⟨?_, ?_, ?_, fun y hy => ?_⟩
    · funext γ k; simp [Heap.union, Heap.singleton, ha]
    · funext γ k; simp [Heap.union, Heap.singleton, hf]
    · funext y; simp [Heap.union, Heap.singleton, hm]
    · have hya : y ≠ a := by
        intro he; subst he; simp at hy
      have : bs.length ≤ (y - (a + 1#64)).toNat := by
        simp only [List.length_cons] at hy; bv_omega
      simp [Heap.union, Heap.singleton, hya, hp y this]

theorem bytes_entails_memRegion (a : BitVec 64) (bs : List (BitVec 8)) :
    (a ↦ₛ bs) ⊢ memRegion a bs.length := by
  intro h hh
  obtain ⟨ha, hf, hm, hp⟩ := bytes_shape hh
  refine ⟨Memory.ofFn (fun y => bs.getD (y - a).toNat 0), ?_⟩
  show h = regionHeap a bs.length _
  apply Heap.ext
  · funext y
    rw [regionHeap_phys]
    split
    · rename_i hy
      have := bytes_phys hh (y - a).toNat hy
      rw [show a + BitVec.ofNat 64 (y - a).toNat = y by bv_omega] at this
      rw [this]
      simp only [Memory.read8, Memory.ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy,
        Option.getD_some]
    · rename_i hy; exact hp y (by omega)
  · exact ha
  · exact hf
  · exact hm

theorem regionHeap_holds_bytes : ∀ (n : Nat) (a : BitVec 64) (m : Memory), n < 2 ^ 64 →
    (a ↦ₛ m.readBytes a n).holds (regionHeap a n m)
  | 0, a, m, _ => by
    show _ = _
    apply Heap.ext
    · funext y; simp [regionHeap, InRegion, Heap.empty]
    · rfl
    · rfl
    · rfl
  | n + 1, a, m, hn => by
    have ih := regionHeap_holds_bytes n (a + 1#64) m (by omega)
    refine SepProp.holds_sepConj_iff.mpr ⟨Heap.singleton a (m.read8 a), regionHeap (a + 1#64) n m,
      ?_, ?_, rfl, ih⟩
    · exact Heap.Disjoint.of_phys_left rfl rfl (fun y => by
        by_cases hy : y = a
        · subst hy; right; left
          rw [regionHeap_phys, if_neg]; bv_omega
        · left; simp [Heap.singleton, hy]) rfl
    · apply Heap.ext
      · funext y
        by_cases hy : y = a
        · subst hy
          simp only [Heap.union, Heap.singleton, if_true, regionHeap_phys]
          rw [if_pos (by bv_omega)]
        · simp only [Heap.union, Heap.singleton, hy, if_false, regionHeap_phys]
          have e : ((y - a).toNat < n + 1) ↔ ((y - (a + 1#64)).toNat < n) := by
            constructor <;> intro h <;> bv_omega
          by_cases hc : (y - (a + 1#64)).toNat < n
          · rw [if_pos (e.mpr hc), if_pos hc]
          · rw [if_neg (fun h => hc (e.mp h)), if_neg hc]
      · rfl
      · rfl
      · rfl

theorem readBytes_length (m : Memory) : ∀ (a : BitVec 64) (n : Nat), (m.readBytes a n).length = n
  | _, 0 => rfl
  | a, n + 1 => by simp [Memory.readBytes, readBytes_length m (a + 1#64) n]

theorem memRegion_entails_bytes (a : BitVec 64) (n : Nat) (hn : n < 2 ^ 64) :
    memRegion a n ⊢ ∃∗ bs, ⌜bs.length = n⌝ ∗ (a ↦ₛ bs) := by
  intro h hh
  obtain ⟨m, hm⟩ := hh
  change h = regionHeap a n m at hm
  subst hm
  exact ⟨m.readBytes a n, pure_sepConj_holds.mpr ⟨readBytes_length m a n,
    regionHeap_holds_bytes n a m hn⟩⟩

end Arm64

end
end

section
section
/-! # 64-bit cells and byte reads: values and permissions from ownership -/

set_option autoImplicit false

namespace Arm64

theorem concat8_extract (v : BitVec 64) :
    v.extractLsb' 56 8 ++ v.extractLsb' 48 8 ++ v.extractLsb' 40 8 ++ v.extractLsb' 32 8 ++
      v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem canRead_of {m : Memory} : ∀ {x : BitVec 64} {n : Nat},
    (∀ i < n, (m.perm (x + BitVec.ofNat 64 i)).r = true ∧
      m.isLazyFree (x + BitVec.ofNat 64 i) = false) → m.canRead x n = true
  | _, 0, _ => rfl
  | x, n + 1, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := canRead_of (x := x + 1#64) (n := n) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show x + BitVec.ofNat 64 (i + 1) = x + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this)
    simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree] at ih ⊢
    simp only [Bool.and_eq_true] at ih
    simp [h0.1, h0.2, ih.1, ih.2]

theorem canWrite_of {m : Memory} : ∀ {x : BitVec 64} {n : Nat},
    (∀ i < n, m.perm (x + BitVec.ofNat 64 i) = some Perm.rw) → m.canWrite x n = true
  | _, 0, _ => rfl
  | x, n + 1, h => by
    have h0 := h 0 (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at h0
    have ih := canWrite_of (x := x + 1#64) (n := n) (fun i hi => by
      have := h (i + 1) (by omega)
      rwa [show x + BitVec.ofNat 64 (i + 1) = x + 1#64 + BitVec.ofNat 64 i by
        rw [BitVec.add_assoc]; congr 1; bv_omega] at this)
    simp only [Memory.canWrite, Memory.allPerm] at ih ⊢
    simp [h0, ih, Perm.rw]

/-- Byte `i` of `unpack64 v`. -/
theorem unpack64_getElem (v : BitVec 64) (i : Nat) (hi : i < 8) :
    (unpack64 v)[i]'(by simp; omega) = v.extractLsb' (8 * i) 8 := by
  interval_cases i <;> rfl

theorem sat64_byte {m : Memory} {a v : BitVec 64} {F : SepProp} (hs : m ⊨ (a ↦₆₄ v) ∗ F)
    (i : Nat) (hi : i < 8) :
    m.read8 (a + BitVec.ofNat 64 i) = v.extractLsb' (8 * i) 8 ∧
      m.perm (a + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (a + BitVec.ofNat 64 i) = false := by
  rw [pointsTo64_eq_bytes] at hs
  have := sat_bytes_read hs i (by simp; omega)
  rwa [unpack64_getElem v i hi] at this

theorem sat64_read {m : Memory} {a v : BitVec 64} {F : SepProp} (hs : m ⊨ (a ↦₆₄ v) ∗ F) :
    m.read64 a = v ∧ m.canRead a 8 = true ∧ m.canWrite a 8 = true := by
  refine ⟨?_, canRead_of (fun i hi => ?_), canWrite_of (fun i hi => (sat64_byte hs i hi).2.1)⟩
  · have h0 := (sat64_byte hs 0 (by omega)).1
    have h1 := (sat64_byte hs 1 (by omega)).1
    have h2 := (sat64_byte hs 2 (by omega)).1
    have h3 := (sat64_byte hs 3 (by omega)).1
    have h4 := (sat64_byte hs 4 (by omega)).1
    have h5 := (sat64_byte hs 5 (by omega)).1
    have h6 := (sat64_byte hs 6 (by omega)).1
    have h7 := (sat64_byte hs 7 (by omega)).1
    simp only [BitVec.ofNat_eq_ofNat, Nat.reduceMul] at h0 h1 h2 h3 h4 h5 h6 h7
    simp only [Memory.read64]
    rw [h0, h1, h2, h3, h4, h5, h6, h7]
    exact concat8_extract v
  · have := sat64_byte hs i hi
    rw [this.2.1]; exact ⟨rfl, this.2.2⟩

theorem sat64_write {m : Memory} {a v : BitVec 64} {F : SepProp} (hs : m ⊨ (a ↦₆₄ v) ∗ F)
    (w : BitVec 64) : m.write64 a w ⊨ (a ↦₆₄ w) ∗ F := by
  rw [pointsTo64_eq_bytes] at hs ⊢
  have e : ∀ i : Nat, a + BitVec.ofNat 64 i = a + BitVec.ofNat 64 i := fun _ => rfl
  have s0 := sat_bytes_write hs 0 (by simp) (w.extractLsb' 0 8)
  have s1 := sat_bytes_write s0 1 (by simp) (w.extractLsb' 8 8)
  have s2 := sat_bytes_write s1 2 (by simp) (w.extractLsb' 16 8)
  have s3 := sat_bytes_write s2 3 (by simp) (w.extractLsb' 24 8)
  have s4 := sat_bytes_write s3 4 (by simp) (w.extractLsb' 32 8)
  have s5 := sat_bytes_write s4 5 (by simp) (w.extractLsb' 40 8)
  have s6 := sat_bytes_write s5 6 (by simp) (w.extractLsb' 48 8)
  have s7 := sat_bytes_write s6 7 (by simp) (w.extractLsb' 56 8)
  clear e
  simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] at s7
  simp only [Memory.write64, BitVec.add_zero]
  convert s7 using 3
  simp [unpack64]

end Arm64

end
end

section
section
/-! # Abstract machine states

Every state inside a block proof is `mkS s0 pc r sp ps m v`: the state `s0` with the program
counter, the general registers, the stack pointer, the flags, the memory and the vector registers
replaced. The instruction evaluators map such states to such states, and these lemmas let `simp`
compute the result without unfolding `State`. -/

set_option autoImplicit false

namespace AesGcmFw


open Arm64

def upd {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : BitVec 5 → α :=
  fun j => if j = i then v else r j

@[simp] theorem upd_same {α : Type} (r : BitVec 5 → α) (i : BitVec 5) (v : α) : upd r i v i = v := by
  simp [upd]

theorem upd_ne {α : Type} (r : BitVec 5 → α) {i j : BitVec 5} (v : α) (h : j ≠ i) :
    upd r i v j = r j := by
  simp [upd, h]

/-- `upd` at literal indices: `simp` decides the index comparison. -/
@[simp] theorem upd_apply {α : Type} (r : BitVec 5 → α) (i j : BitVec 5) (v : α) :
    upd r i v j = if j = i then v else r j := rfl

def mkS (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
    (m : Memory) (v : BitVec 5 → BitVec 128) : State :=
  { s0 with pc := pc, regs := ⟨r⟩, sp := sp, pstate := ps, mem := m, vregs := ⟨v⟩ }

section
variable (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64) (ps : PState)
  (m : Memory) (v : BitVec 5 → BitVec 128)

@[simp] theorem mkS_pc : (mkS s0 pc r sp ps m v).pc = pc := rfl
@[simp] theorem mkS_sp : (mkS s0 pc r sp ps m v).sp = sp := rfl
@[simp] theorem mkS_mem : (mkS s0 pc r sp ps m v).mem = m := rfl
@[simp] theorem mkS_pstate : (mkS s0 pc r sp ps m v).pstate = ps := rfl
@[simp] theorem mkS_status : (mkS s0 pc r sp ps m v).status = s0.status := rfl
@[simp] theorem mkS_spAligned : (mkS s0 pc r sp ps m v).spAligned = ((sp &&& 0b1111#64) == 0#64) := rfl

@[simp] theorem mkS_readGpr (i : BitVec 5) :
    (mkS s0 pc r sp ps m v).readReg64 (.gpr i) = if i = 31#5 then 0#64 else r i := by
  simp [mkS, State.readReg64, RegFile.read]
@[simp] theorem mkS_readSp : (mkS s0 pc r sp ps m v).readReg64 .sp = sp := rfl
@[simp] theorem mkS_readXzr : (mkS s0 pc r sp ps m v).readReg64 .xzr = 0#64 := rfl

@[simp] theorem mkS_writeGpr (i : BitVec 5) (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 (.gpr i) x =
      mkS s0 pc (if i = 31#5 then r else upd r i x) sp ps m v := by
  by_cases h : i = 31#5
  · simp [mkS, State.writeReg64, h]
  · simp [mkS, State.writeReg64, h, RegFile.write]; rfl
@[simp] theorem mkS_writeSp (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .sp x = mkS s0 pc r x ps m v := rfl
@[simp] theorem mkS_writeXzr (x : BitVec 64) :
    (mkS s0 pc r sp ps m v).writeReg64 .xzr x = mkS s0 pc r sp ps m v := rfl

@[simp] theorem mkS_advancePC : (mkS s0 pc r sp ps m v).advancePC = mkS s0 (pc + 4#64) r sp ps m v := rfl
@[simp] theorem mkS_setPC (q : BitVec 64) : (mkS s0 pc r sp ps m v).setPC q = mkS s0 q r sp ps m v := rfl
@[simp] theorem mkS_setPState (q : PState) :
    (mkS s0 pc r sp ps m v).setPState q = mkS s0 pc r sp q m v := rfl
@[simp] theorem mkS_setMem (q : Memory) : (mkS s0 pc r sp ps m v).setMem q = mkS s0 pc r sp ps q v := rfl

@[simp] theorem mkS_readV (i : BitVec 5) : (mkS s0 pc r sp ps m v).readVReg128 i = v i := rfl
@[simp] theorem mkS_writeV (i : BitVec 5) (x : BitVec 128) :
    (mkS s0 pc r sp ps m v).writeVReg128 i x = mkS s0 pc r sp ps m (upd v i x) := by
  simp only [mkS, State.writeVReg128, VRegFile.write]; rfl

end

theorem mkS_self (s : State) : mkS s s.pc s.regs.regs s.sp s.pstate s.mem s.vregs.regs = s := rfl

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

end AesGcmFw

end
end

section
section
/-! # Execution by backward chaining, and the loop rules

`Reach p s Q`: from `s` the program `p` reaches a state satisfying `Q`. `Reach.mk` runs one fetched
instruction on an abstract state `mkS …`; `Reach.mkC` also keeps track of the loaded code.
`Reach.loop` and `Reach.loop_from` are induction on the number of iterations left. -/

set_option autoImplicit false

namespace AesGcmFw

open Arm64 Arm64.Obj

def Reach (p : Program) (s : State) (Q : State → Prop) : Prop := ∃ sf, Steps p s sf ∧ Q sf

theorem Steps.trans' {p : Program} {a b c : State} (h1 : Steps p a b) (h2 : Steps p b c) :
    Steps p a c := by
  induction h1 with
  | refl => exact h2
  | step h _ ih => exact Steps.step h (ih h2)

theorem Reach.done {p : Program} {s : State} {Q : State → Prop} (h : Q s) : Reach p s Q :=
  ⟨s, Steps.refl s, h⟩

theorem Reach.exec {p : Program} {s : State} {Q : State → Prop} {i : Instr}
    (hrun : s.status = .Running) (hf : p.fetchMem s.mem s.pc = some i)
    (h : Reach p (execInstWithSvc (evalSvc p.svc) i s) Q) : Reach p s Q := by
  obtain ⟨sf, hst, hq⟩ := h
  exact ⟨sf, Steps.step (Step.exec hrun hf) hst, hq⟩

theorem Reach.steps {p : Program} {s s' : State} {Q : State → Prop} (h1 : Steps p s s')
    (h : Reach p s' Q) : Reach p s Q := by
  obtain ⟨sf, hst, hq⟩ := h
  exact ⟨sf, Steps.trans' h1 hst, hq⟩

/-- One instruction on an abstract state: fetch `i`, compute `execInstWithSvc` (rewrite it with
the `ex_*` lemmas). -/
theorem Reach.mk {p : Program} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} (hrun : s0.status = .Running)
    (hf : p.fetchMem m pc = some i)
    (h : Reach p (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) Q) :
    Reach p (mkS s0 pc r sp ps m v) Q :=
  Reach.exec hrun hf h

/-- One step, keeping track of the loaded code. -/
theorem Reach.mkC {p : Program} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    {Q : State → Prop} {i : Instr} (hrun : s0.status = .Running) (hCL : p.CodeLoaded m)
    (hf : p.fetchMem m pc = some i)
    (h : p.CodeLoaded (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)).mem →
      Reach p (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) Q) :
    Reach p (mkS s0 pc r sp ps m v) Q := by
  have hst : Step p (mkS s0 pc r sp ps m v) (execInstWithSvc (evalSvc p.svc) i (mkS s0 pc r sp ps m v)) :=
    Step.exec hrun hf
  exact Reach.exec hrun hf (h (Arm64Facts.steps_codeLoaded_v2 (Steps.step hst (Steps.refl _)) hCL))

/-- Code loaded before stays loaded after any run. -/
theorem codeLoaded_steps {p : Program} {s s' : State} (h : Steps p s s') (hL : p.CodeLoaded s.mem) :
    p.CodeLoaded s'.mem := Arm64Facts.steps_codeLoaded_v2 h hL

theorem pc_add (b : BitVec 64) (k j : Nat) :
    b + BitVec.ofNat 64 k + BitVec.ofNat 64 j = b + BitVec.ofNat 64 (k + j) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

/-- `pc + 4` at an address `base + k`. -/
theorem pc4 (b : BitVec 64) (k : Nat) :
    b + BitVec.ofNat 64 k + 4#64 = b + BitVec.ofNat 64 (k + 4) :=
  pc_add b k 4

/-! ## Loops -/

end AesGcmFw

end
end

section
section
/-! # The placed program: environment, hooks, and instruction fetch through code slices

`P pl ex` is `opensslDebianAesGcmLib.program pl ex`. No hook has its entry point inside the text
block (`hook_none_in`); at an external function's address the hook is that function's
(`hook_extern`).

Instructions are fetched **through a code slice**, so that the 66,656-byte code list is traversed
once per function and never evaluated again:

```
theorem sl_foo : Slice 0x2a0 [0xd503245f#32, 0xb940f043#32, …] := by
  unfold Slice; decide +kernel
theorem f_2a4 (hP : …Placeable pl) (hCL : (P pl ex).CodeLoaded m) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 0x2a4) = some (…) :=
  fetch_slice hP hCL sl_foo 1 0x2a4 (by rfl) (by decide) (by decide +kernel) (by rfl)
```
-/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj AesGcmDebian

abbrev P (pl : Placement) (ex : String → Option (State → State)) : Program :=
  opensslDebianAesGcmLib.program pl ex

theorem lib_text : opensslDebianAesGcmLib.text = opensslDebianAesGcmText := by
  unfold opensslDebianAesGcmLib; rfl

theorem text_code : opensslDebianAesGcmText.code = opensslDebianAesGcmPlacedCode := by
  unfold opensslDebianAesGcmText; rfl

theorem code_length : opensslDebianAesGcmPlacedCode.length = 66656 := by decide +kernel

theorem text_length : opensslDebianAesGcmLib.text.code.length = 66656 := by
  rw [lib_text, text_code, code_length]

theorem text_align : opensslDebianAesGcmText.align = 32 := by unfold opensslDebianAesGcmText; rfl

theorem patched_length_gen (blk : CodeBlock) (pl : Placement) :
    (blk.patched pl).length = 4 * (blk.code.length / 4) := by
  unfold CodeBlock.patched
  rw [List.length_flatMap]
  have : ∀ n, (List.map (fun j => (bytesOfWordLE (blk.patchedWord pl (4 * j))).length)
      (List.range n)).sum = 4 * n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp [bytesOfWordLE, bytesLE]; omega
  exact this _

theorem patched_length (pl : Placement) :
    (opensslDebianAesGcmLib.text.patched pl).length = 66656 := by
  rw [patched_length_gen, text_length]

theorem prog_code (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).code = opensslDebianAesGcmLib.text.patched pl := by
  rw [P, PlacedLib.program]

theorem prog_base (pl : Placement) (ex : String → Option (State → State)) :
    (P pl ex).base = pl.base := by
  rw [P, PlacedLib.program]

/-! ## The environment -/

theorem placeable {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    opensslDebianAesGcmLib.Placeable pl := h.1

theorem textPlaceable {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl) :
    opensslDebianAesGcmText.Placeable pl := lib_text ▸ hP.text

theorem base_mod4 {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl) :
    pl.base.toNat % 4 = 0 := by
  have := (textPlaceable hP).base_aligned
  rw [text_align] at this; omega

theorem base_nowrap {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl) :
    pl.base.toNat + 66656 ≤ 2 ^ 64 := by
  have := (textPlaceable hP).no_wrap
  rwa [text_code, code_length] at this

/-! ## Hooks -/

theorem stub_far {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl) (e : String)
    (he : e ∈ opensslDebianAesGcmText.externs) : 66656 ≤ (pl.ρ e - pl.base).toNat := by
  have := ((textPlaceable hP).externs_ok e he).2
  rwa [text_code, code_length] at this

theorem prog_externAt (pl : Placement) (ex : String → Option (State → State)) (a : BitVec 64) :
    (P pl ex).externAt? a =
      ((opensslDebianAesGcmText.externs.map fun e' => (e', (pl.ρ e' - pl.base).toNat)).findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then ex n else none)).or
      (opensslDebianAesGcmText.symbols.findSome?
        (fun (n, o) => if o == (a - pl.base).toNat then (none : Option (State → State)) else none)) := by
  simp only [Program.externAt?, Program.hookAtOff?, P, PlacedLib.program, lib_text]

theorem findSome_none {α β : Type} (L : List α) (f : α → Option β) (h : ∀ x ∈ L, f x = none) :
    L.findSome? f = none := by
  rw [List.findSome?_eq_none_iff]; exact h

/-- No hook has its entry point inside the text block. -/
theorem hook_none_in {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl)
    (ex : String → Option (State → State)) {off : Nat} (hoff : off < 66656) :
    (P pl ex).externAt? (pl.base + BitVec.ofNat 64 off) = none := by
  have e : (pl.base + BitVec.ofNat 64 off - pl.base).toNat = off := by
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]; omega
  rw [prog_externAt, e]
  rw [findSome_none, findSome_none]
  · rfl
  · intro x _; exact ite_self _
  · intro x hx
    obtain ⟨e', he', rfl⟩ := List.mem_map.mp hx
    have := stub_far hP e' he'
    have hne : ((pl.ρ e' - pl.base).toNat == off) = false := by
      simp only [beq_eq_false_iff_ne]; omega
    simp only [hne, Bool.false_eq_true, ite_false]

/-! ## Fetch -/

theorem length_bytesOfWordLE (w : BitVec 32) : (bytesOfWordLE w).length = 4 := by
  simp [bytesOfWordLE, bytesLE]

theorem drop_take_flatMap_bytesOfWordLE {α : Type} (g : α → BitVec 32) :
    ∀ (L : List α) (j : Nat) (hj : j < L.length),
      ((L.flatMap fun a => bytesOfWordLE (g a)).drop (4 * j)).take 4 =
        bytesOfWordLE (g (L[j]'hj))
  | [], _, hj => by simp at hj
  | a :: L, 0, _ => by
    simp only [List.flatMap_cons, Nat.mul_zero, List.drop_zero, List.getElem_cons_zero]
    rw [List.take_append_of_le_length (by simp [length_bytesOfWordLE])]
    exact List.take_of_length_le (by simp [length_bytesOfWordLE])
  | a :: L, j + 1, hj => by
    simp only [List.flatMap_cons, List.getElem_cons_succ]
    rw [show 4 * (j + 1) = (bytesOfWordLE (g a)).length + 4 * j by
          simp [length_bytesOfWordLE]; omega,
      ← List.drop_drop, List.drop_left]
    exact drop_take_flatMap_bytesOfWordLE g L j (by simp at hj; omega)

theorem take4_drop_patched {blk : CodeBlock} {pl : Placement} {off : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ blk.code.length) :
    ((blk.patched pl).drop off).take 4 = bytesOfWordLE (blk.patchedWord pl off) := by
  have hj : off / 4 < (List.range (blk.code.length / 4)).length := by
    simp only [List.length_range]; omega
  have h := drop_take_flatMap_bytesOfWordLE (fun j => blk.patchedWord pl (4 * j))
    (List.range (blk.code.length / 4)) (off / 4) hj
  rw [List.getElem_range, show 4 * (off / 4) = off by omega] at h
  exact h

theorem codeLoaded_cell {p : Program} {m : Memory} (h : p.CodeLoaded m) (i : Nat)
    (hi : i < p.code.length) :
    m.read8 (p.base + BitVec.ofNat 64 i) = p.code[i] ∧
    m.perm (p.base + BitVec.ofNat 64 i) = some Perm.rx := by
  unfold Program.CodeLoaded at h
  exact ⟨(h.2.2 i hi).1, (h.2.2 i hi).2.1⟩

/-- Byte `k < 4` of the word at aligned offset `off` of the placed code. -/
theorem read8_code {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hCL : (P pl ex).CodeLoaded m) {off k : Nat}
    (hal : off % 4 = 0) (hlen : off + 4 ≤ 66656) (hk : k < 4) :
    m.read8 (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) =
      (opensslDebianAesGcmLib.text.patchedWord pl off).extractLsb' (8 * k) 8 ∧
    m.perm (pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k) = some Perm.rx := by
  have hl : (P pl ex).code.length = 66656 := by rw [prog_code]; exact patched_length pl
  have h := codeLoaded_cell hCL (off + k) (by omega)
  have ha : pl.base + BitVec.ofNat 64 off + BitVec.ofNat 64 k =
      (P pl ex).base + BitVec.ofNat 64 (off + k) := by
    rw [prog_base, pc_add]
  rw [ha]
  refine ⟨?_, h.2⟩
  rw [h.1]
  have ht := take4_drop_patched (blk := opensslDebianAesGcmLib.text) (pl := pl) hal
    (by rw [text_length]; exact hlen)
  have e1 : (P pl ex).code[off + k]'(by omega) =
      (((opensslDebianAesGcmLib.text.patched pl).drop off).take 4)[k]'(by
        simp [List.length_take, List.length_drop, patched_length]; omega) := by
    simp only [List.getElem_take, List.getElem_drop, prog_code]
  rw [e1]
  simp only [ht, bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  have : 8 * k + i < 32 := by omega
  simp [hi, this]; omega

/-- Fetch at an aligned offset of the block: decode of the relocated word. -/
theorem fetch_word {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmLib.Placeable pl)
    (hCL : (P pl ex).CodeLoaded m) {off : Nat} (hal : off % 4 = 0) (hlen : off + 4 ≤ 66656) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      decode (opensslDebianAesGcmText.patchedWord pl off) := by
  rw [← lib_text]
  have hb4 := base_mod4 hP
  have hnw := base_nowrap hP
  have hpc : (pl.base + BitVec.ofNat 64 off).toNat % 4 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have h1 : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
    have h2 : (pl.base.toNat + off) % 2 ^ 64 = pl.base.toNat + off := Nat.mod_eq_of_lt (by omega)
    rw [h1, h2]; omega
  have r0 := read8_code hCL hal hlen (k := 0) (by omega)
  have r1 := read8_code hCL hal hlen (k := 1) (by omega)
  have r2 := read8_code hCL hal hlen (k := 2) (by omega)
  have r3 := read8_code hCL hal hlen (k := 3) (by omega)
  simp only [Program.fetchMem, hook_none_in hP ex (show off < 66656 by omega), Option.isSome_none,
    Bool.false_eq_true, if_false, hpc, ne_eq, not_true_eq_false]
  generalize ha : pl.base + BitVec.ofNat 64 off = a at *
  simp only [Nat.mul_zero, Nat.mul_one, Nat.reduceMul] at r0 r1 r2 r3
  have hx : m.canExec a 4 = true := by
    simp only [Memory.canExec, Memory.allPerm, BitVec.add_assoc, BitVec.reduceAdd]
    simp only [BitVec.add_zero] at r0
    simp [r0.2, r1.2, r2.2, r3.2, Perm.rx]
  simp only [hx, Bool.not_true, Bool.false_eq_true, if_false]
  congr 1
  simp only [Memory.read32]
  rw [r0.1, r1.1, r2.1, r3.1]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem patchedWord_plain (pl : Placement) {off : Nat}
    (h : opensslDebianAesGcmText.relocAt? off = none) :
    opensslDebianAesGcmText.patchedWord pl off = opensslDebianAesGcmText.wordAt off := by
  simp [CodeBlock.patchedWord, h]

/-! ## Code slices -/

/-- The bytes of the code at offset `F` are the little-endian words `W`. Prove it once per
function (or per segment) by `unfold Slice; decide +kernel`. -/
def Slice (F : Nat) (W : List (BitVec 32)) : Prop :=
  (opensslDebianAesGcmPlacedCode.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE

theorem wordOfBytesLE_flatMap (W : List (BitVec 32)) (i : Nat) (hi : i < W.length)
    (code : List (BitVec 8)) (F : Nat)
    (h : (code.drop F).take (4 * W.length) = W.flatMap bytesOfWordLE) :
    wordOfBytesLE code (F + 4 * i) = W[i] := by
  have h4 := drop_take_flatMap_bytesOfWordLE (fun w => w) W i hi
  rw [← h] at h4
  have hbyte : ∀ k, k < 4 → code.getD (F + 4 * i + k) 0#8 = (W[i]).extractLsb' (8 * k) 8 := by
    intro k hk
    have := congrArg (fun l : List (BitVec 8) => l[k]?) h4
    simp only [List.getElem?_take, List.getElem?_drop, if_pos hk,
      if_pos (show 4 * i + k < 4 * W.length by omega)] at this
    rw [List.getD_eq_getElem?_getD, Nat.add_assoc, this]
    have e : (bytesOfWordLE W[i])[k]? = some ((W[i]).extractLsb' (8 * k) 8) := by
      rw [List.getElem?_eq_getElem (by rw [length_bytesOfWordLE]; exact hk)]
      simp only [bytesOfWordLE, bytesLE, List.getElem_map, List.getElem_range, Option.some.injEq]
      apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
      have : 8 * k + j < 32 := by omega
      simp [hj, this]; omega
    rw [e]; rfl
  have b0 := hbyte 0 (by omega)
  have b1 := hbyte 1 (by omega)
  have b2 := hbyte 2 (by omega)
  have b3 := hbyte 3 (by omega)
  rw [Nat.add_zero] at b0
  unfold wordOfBytesLE
  rw [b0, b1, b2, b3]
  generalize W[i] = w
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  interval_cases j <;> simp

theorem wordAt_of_slice {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i : Nat)
    (hi : i < W.length) : opensslDebianAesGcmText.wordAt (F + 4 * i) = W[i] := by
  unfold CodeBlock.wordAt
  rw [text_code]
  exact wordOfBytesLE_flatMap W i hi _ F S

/-- Fetch of the unrelocated instruction `i` of a slice, at offset `off = F + 4 i`. -/
theorem fetch_slice {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (i off : Nat) {w : BitVec 32} {ins : Instr}
    (hw : W[i]? = some w) (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 66656)
    (hr : opensslDebianAesGcmText.relocAt? off = none) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  obtain ⟨hi, hw'⟩ := List.getElem?_eq_some_iff.mp hw
  rw [fetch_word hP hCL hoff.2.1 hoff.2.2, patchedWord_plain pl hr, hoff.1,
    wordAt_of_slice S i hi, hw', hd]

/-- No relocation lies in `[F, F + len)`: then `relocAt?` is `none` there. -/
theorem relocAt_none_of_range {F len off : Nat}
    (h : (opensslDebianAesGcmText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)) = true)
    (h1 : F ≤ off) (h2 : off < F + len) : opensslDebianAesGcmText.relocAt? off = none := by
  unfold CodeBlock.relocAt?
  rw [List.find?_eq_none]
  intro r hr
  have := of_decide_eq_true (List.all_eq_true.mp h r hr)
  simp only [beq_iff_eq]; omega

/-! ## Function addresses -/

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name opensslDebianAesGcmText.symbols = some off) :
    opensslDebianAesGcmLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

end AesGcmFw

end
end

section
section
/-! # One lemma per integer instruction shape, on abstract states `mkS` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj

theorem awc_false_fst (x y : BitVec 64) : (AddWithCarry64 x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry64, BitVec.toNat_setWidth]
  omega

theorem awc_sub (x y : BitVec 64) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
  simp only [AddWithCarry64, if_true]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth,
    BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have hx := x.isLt; have hy := y.isLt
  omega

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_stp64_pre_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw1 : m.canWrite (sp + off) 8 = true)
    (hw2 : m.canWrite (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.PreIndex .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r (sp + off) ps
        ((m.write64 (sp + off) (r a)).write64 (sp + off + 8#64) (r b)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw1, hw2, ha, hb,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_stp64_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw1 : m.canWrite (sp + off) 8 = true)
    (hw2 : m.canWrite (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps ((m.write64 (sp + off) (r a)).write64 (sp + off + 8#64) (r b)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw1, hw2, ha, hb,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_stp64_gpr (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hw1 : m.canWrite (r n + off) 8 = true)
    (hw2 : m.canWrite (r n + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 (.gpr a) (.gpr b) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps
        ((m.write64 (r n + off) (r a)).write64 (r n + off + 8#64) (r b)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw1, hw2, ha, hb, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_ldp64_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr1 : m.canRead (sp + off) 8 = true)
    (hr2 : m.canRead (sp + off + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 (sp + off))) b (m.read64 (sp + off + 8#64)))
        sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr1, hr2, ha, hb,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldp64_post_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr1 : m.canRead sp 8 = true)
    (hr2 : m.canRead (sp + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.PostIndex .sp off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 sp)) b (m.read64 (sp + 8#64)))
        (sp + off) ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr1, hr2, ha, hb,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldp64_gpr (a b n : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hr1 : m.canRead (r n + off) 8 = true)
    (hr2 : m.canRead (r n + off + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.Offset (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 (r n + off))) b (m.read64 (r n + off + 8#64)))
        sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr1, hr2, ha, hb, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldr64_gpr (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r a (m.read64 (r n + off))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ha, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_strb_reg (t n k : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (hw : m.canWrite (r n + r k) 1 = true) :
    execInstWithSvc svc (.str .B8 (.gpr t) (.RegOffset (.gpr n) (.gpr k) .UXTX 0))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write8 (r n + r k) ((r t).truncate 8)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, extendVal, hw, ht, hn,
    hk, Memory.writeSized, AddrMode.baseReg]

theorem ex_strb_off (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 1 = true) :
    execInstWithSvc svc (.str .B8 (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write8 (r n + off) ((r t).truncate 8)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ht, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_mov (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr n) .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift64, hd, hn]

theorem ex_add_gpr_sp (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (sp + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd]

theorem ex_add_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd, hn]

theorem ex_sub_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUB (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_sub, hd, hn]

theorem ex_cmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn]

theorem ex_movz32 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W32 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d ((imm.zeroExtend 64).truncate 32 |>.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, State.writeReg, hd]

theorem ex_orr_imm_xzr (d : BitVec 5) (hd : d ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .ORR (.gpr d) .xzr mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d mask) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd]

theorem ex_and_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& mask)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd, hn]

theorem ex_bitfield (op : BitfieldOp) (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (immr imms : Nat) :
    execInstWithSvc svc (.bitfield .W64 op (.gpr d) (.gpr n) immr imms) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (evalBitfield .W64 op (r d) (r n) immr imms)) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn]

theorem ex_cbz (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W64 false (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if r t = 0#64 then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : r t = 0#64 <;> simp [execInstWithSvc, State.readReg, ht, h]

theorem ex_bcond (c : CondCode) (off : BitVec 64) :
    execInstWithSvc svc (.bCond c off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if ConditionHolds c ps then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : ConditionHolds c ps <;> simp [execInstWithSvc, h]

theorem ex_b (off : BitVec 64) :
    execInstWithSvc svc (.b off) (mkS s0 pc r sp ps m v) = mkS s0 (pc + off) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_hint (k : BitVec 7) :
    execInstWithSvc svc (.hint k) (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_nop :
    execInstWithSvc svc .nop (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
  simp [execInstWithSvc]

theorem ex_ldrb_reg (t n k : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5)
    (hr : m.canRead (r n + r k) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.RegOffset (.gpr n) (.gpr k) .UXTX 0))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read8 (r n + r k)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, extendVal, hr, ht,
    hn, hk, Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_movz64 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W64 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, execMoveWide, State.writeReg, hd]

theorem ex_sub_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUB (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n - r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, awc_sub,
    hd, hn, hk]

theorem ex_add_shift0 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + r k)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
    awc_false_fst, hd, hn, hk]

theorem ex_cmp_reg (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .SUBS .xzr (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp (AddWithCarry64 (r n) (~~~(r k)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64, hn, hk]

theorem ex_str64_gpr (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (r n + off) (r a)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ha, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_str64_sp (a : BitVec 5) (ha : a ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hw : m.canWrite (sp + off) 8 = true) :
    execInstWithSvc svc (.str .X64 (.gpr a) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write64 (sp + off) (r a)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hw, ha,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_ldr64_sp (a : BitVec 5) (ha : a ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr : m.canRead (sp + off) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr a) (.Offset .sp off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r a (m.read64 (sp + off))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr, ha,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

end exec

/-! ## Flags of `cmp` -/

theorem res_eq (x y : BitVec 64) : ((AddWithCarry64 x (~~~y) true).2.z) = decide (x = y) := by
  simp only [AddWithCarry64, if_true]
  have hx := x.isLt; have hy := y.isLt
  by_cases h : x = y
  · subst h; simp; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not]; omega
  · simp only [h, decide_false, beq_eq_false_iff_ne]
    intro e; apply h; apply BitVec.eq_of_toNat_eq
    have := congrArg BitVec.toNat e
    simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not] at this
    omega
theorem c_eq (x y : BitVec 64) : ((AddWithCarry64 x (~~~y) true).2.c) = decide (y.toNat ≤ x.toNat) := by
  simp only [AddWithCarry64, if_true]
  have hx := x.isLt; have hy := y.isLt
  simp only [BitVec.msb_eq_decide]
  simp [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_not]
  omega
theorem hi_cmp (x y : BitVec 64) :
    ConditionHolds .HI (AddWithCarry64 x (~~~y) true).2 = decide (y.toNat < x.toNat) := by
  simp only [ConditionHolds, c_eq, res_eq]
  by_cases h : x = y
  · subst h; simp
  · have : x.toNat ≠ y.toNat := fun e => h (BitVec.eq_of_toNat_eq e)
    simp [h]; omega
theorem ne_cmp (x y : BitVec 64) :
    ConditionHolds .NE (AddWithCarry64 x (~~~y) true).2 = decide (x ≠ y) := by
  simp only [ConditionHolds, res_eq]; simp

theorem al16_iff (x : BitVec 64) : (x &&& 0b1111#64 = 0#64) ↔ x.toNat % 16 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and]
  have : (0b1111#64 : BitVec 64).toNat = 2 ^ 4 - 1 := rfl
  rw [this, Nat.and_two_pow_sub_one_eq_mod]
  simp

theorem al16_sub (x : BitVec 64) (k : Nat) (hk : k % 16 = 0) (hk2 : k < 2 ^ 64)
    (h : x &&& 0b1111#64 = 0#64) : (x - BitVec.ofNat 64 k) &&& 0b1111#64 = 0#64 := by
  rw [al16_iff] at h ⊢
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk2]
  have := x.isLt
  omega

theorem sat_false {m : Memory} {F : SepProp} (h : m ⊨ ⌜False⌝ ∗ F) : False :=
  (sat_pure_sep.mp h).1

end AesGcmFw

end
end

section
section
/-! # Relocated instructions: GOT accesses, `ADRP`+`ADD`, and direct branches

* `got_direct`, `got_load`: the two instructions `adrp xN, :got:sym; ldr xN, [xN, :got_lo12:sym]`,
  relaxed (`gotDirect`) or not, leave in `xN` the symbol's address, respectively the word of the GOT
  slot.
* `adrp_add`: an adjacent `adrp xN, sym; add xN, xN, :lo12:sym` pair, relaxed or not, leaves
  `sym + addend` in `xN`.
* `fetch_adrp`, `fetch_addlo`: the same two relocations when not adjacent.
* `fetch_bl`, `fetch_b`: a relocated `bl sym` / `b sym` branches to `sym`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj AesGcmDebian

/-! ## Decoding by masks -/

/-! ## Page arithmetic -/

/-! ## The patched words decode -/

/-! ## Relocation entries of the block -/

/-! ## Branches -/

/-! ## `ADRP` and `ADD :lo12:`, not adjacent -/

/-! ## The adjacent `ADRP`+`ADD` pair -/

/-! ## GOT accesses -/

end AesGcmFw

end
end

section
section
/-! # Loads and stores inside owned or read-only byte lists; stack regions

* `memRegion_split`, `memRegion_merge`: stack frames.
* `Readable m a bs`: the bytes of `bs` at `a` are readable and hold `bs` (from `a ↦ₛ bs` or
  `a ↦ᵣ bs`), with `read128_of`, `read64_of`, `read32_of`, `canRead_slice`.
* `sat_write128`, `sat_write64'`: a store inside owned bytes. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj
open AesGcmDebian (leBytes)

theorem memRegion_split (a : BitVec 64) (n k : Nat) (hnk : n + k < 2 ^ 64) :
    memRegion a (n + k) ⊢ memRegion a n ∗ memRegion (a + BitVec.ofNat 64 n) k := by
  intro h hh
  obtain ⟨bs, hb⟩ := memRegion_entails_bytes a (n + k) hnk h hh
  obtain ⟨hl, hb⟩ := pure_sepConj_holds.mp hb
  rw [pointsToBytes_split a bs n (by omega)] at hb
  have e1 : (bs.take n).length = n := by simp [hl]
  have e2 : (bs.drop n).length = k := by simp [hl]
  have m1 := bytes_entails_memRegion a (bs.take n)
  have m2 := bytes_entails_memRegion (a + BitVec.ofNat 64 n) (bs.drop n)
  rw [e1] at m1
  rw [e2] at m2
  exact sepConj_mono m1 m2 h hb

theorem memRegion_merge (a b : BitVec 64) (n k : Nat) (hb : b = a + BitVec.ofNat 64 n)
    (hn : n < 2 ^ 64) (hk : k < 2 ^ 64) :
    memRegion a n ∗ memRegion b k ⊢ memRegion a (n + k) := by
  subst hb
  intro h hh
  have h2 := sepConj_mono (memRegion_entails_bytes a n hn)
    (memRegion_entails_bytes (a + BitVec.ofNat 64 n) k hk) h hh
  rw [sepExists_sepConj] at h2
  obtain ⟨bs1, h2⟩ := h2
  dsimp only at h2
  rw [sepConj_comm, sepExists_sepConj] at h2
  obtain ⟨bs2, h2⟩ := h2
  dsimp only at h2
  have h3 : (⌜bs1.length = n⌝ ∗ ⌜bs2.length = k⌝ ∗ (a ↦ₛ bs1) ∗
      ((a + BitVec.ofNat 64 n) ↦ₛ bs2)).holds h := by
    have := Entails.of_eq (P := (⌜bs2.length = k⌝ ∗ ((a + BitVec.ofNat 64 n) ↦ₛ bs2)) ∗
      (⌜bs1.length = n⌝ ∗ (a ↦ₛ bs1)))
      (Q := ⌜bs1.length = n⌝ ∗ ⌜bs2.length = k⌝ ∗ (a ↦ₛ bs1) ∗
      ((a + BitVec.ofNat 64 n) ↦ₛ bs2))
    exact this h h2
  obtain ⟨hl1, h3⟩ := pure_sepConj_holds.mp h3
  obtain ⟨hl2, h3⟩ := pure_sepConj_holds.mp h3
  have := bytes_entails_memRegion a (bs1 ++ bs2)
  rw [pointsToBytes_append, hl1, List.length_append, hl1, hl2] at this
  exact this h h3

/-! ## Reading -/

/-- The bytes at `a` are `bs`, readable and not lazily freed. -/
def Readable (m : Memory) (a : BitVec 64) (bs : List (BitVec 8)) : Prop :=
  ∀ (j : Nat) (hj : j < bs.length), m.read8 (a + BitVec.ofNat 64 j) = bs[j] ∧
    (m.perm (a + BitVec.ofNat 64 j)).r = true ∧ m.isLazyFree (a + BitVec.ofNat 64 j) = false

theorem readable_of_rw {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) : Readable m a bs := by
  intro j hj
  obtain ⟨h1, h2, h3⟩ := sat_bytes_read hs j hj
  exact ⟨h1, by rw [h2]; rfl, h3⟩

theorem readable_of_ro {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ᵣ bs) ∗ F) : Readable m a bs :=
  fun j hj => sat_bytesRO_read hs j hj

theorem readable_of_bytesIn {m : Memory} {ro : Bool} {a : BitVec 64} {bs : List (BitVec 8)}
    {F : SepProp} (hs : m ⊨ AesGcmDebian.bytesIn ro a bs ∗ F) : Readable m a bs := by
  cases ro
  · exact readable_of_rw hs
  · exact readable_of_ro hs

theorem add_add_ofNat (a : BitVec 64) (x y : Nat) :
    a + BitVec.ofNat 64 x + BitVec.ofNat 64 y = a + BitVec.ofNat 64 (x + y) := by
  rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem canRead_slice {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off n : Nat) (hn : off + n ≤ bs.length) : m.canRead (a + BitVec.ofNat 64 off) n = true := by
  refine canRead_of fun i hi => ?_
  rw [add_add_ofNat]
  exact (h (off + i) (by omega)).2

theorem read8_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (j : Nat) (hj : j < bs.length) : m.read8 (a + BitVec.ofNat 64 j) = bs[j] := (h j hj).1

/-- Byte `j` of a `read64` is the memory byte at `a + j`. -/
theorem read64_byte (m : Memory) (a : BitVec 64) (j : Nat) (hj : j < 8) :
    (m.read64 a).extractLsb' (8 * j) 8 = m.read8 (a + BitVec.ofNat 64 j) := by
  simp only [Memory.read64]
  rw [show a + 0#64 = a + BitVec.ofNat 64 0 by rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  interval_cases j <;> interval_cases i <;> simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append] <;> simp

theorem read64_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) (j : Nat) (hj : j < 8) :
    (m.read64 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  rw [read64_byte _ _ _ hj, add_add_ofNat]
  exact (h (off + j) (by omega)).1

theorem read32_of {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 4 ≤ bs.length) (j : Nat) (hj : j < 4) :
    (m.read32 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 = bs[off + j]'(by omega) := by
  have e : (m.read32 (a + BitVec.ofNat 64 off)).extractLsb' (8 * j) 8 =
      m.read8 (a + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
    simp only [Memory.read32]
    rw [show ∀ b : BitVec 64, b + 0#64 = b + BitVec.ofNat 64 0 by intro b; rfl]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb']
    interval_cases j <;> interval_cases i <;> simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD_append] <;> simp
  rw [e, add_add_ofNat]
  exact (h (off + j) (by omega)).1

/-! ## Writing -/

/-- `bs` with `new` written over it at offset `off`. -/
def splice (bs : List (BitVec 8)) (off : Nat) (new : List (BitVec 8)) : List (BitVec 8) :=
  bs.take off ++ new ++ bs.drop (off + new.length)

theorem splice_length (bs new : List (BitVec 8)) (off : Nat) (h : off + new.length ≤ bs.length) :
    (splice bs off new).length = bs.length := by
  simp [splice]; omega

theorem unpack64_eq_leBytes (v : BitVec 64) : unpack64 v = leBytes 8 v := by
  simp [unpack64, leBytes, List.range_succ]

theorem leBytes_length {w : Nat} (n : Nat) (v : BitVec w) : (leBytes n v).length = n := by
  simp [leBytes]

theorem leBytes_getElem {w : Nat} (n : Nat) (v : BitVec w) (j : Nat)
    (hj : j < (leBytes n v).length) : (leBytes n v)[j] = v.extractLsb' (8 * j) 8 := by
  simp [leBytes]

/-- A 64-bit store at offset `off` of owned bytes. -/
theorem sat_write64' {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (off : Nat) (h : off + 8 ≤ bs.length) (w : BitVec 64) :
    m.canWrite (a + BitVec.ofNat 64 off) 8 = true ∧
    m.write64 (a + BitVec.ofNat 64 off) w ⊨ (a ↦ₛ splice bs off (unpack64 w)) ∗ F := by
  have e1 : (a ↦ₛ bs) = (a ↦ₛ bs.take off) ∗
      (((a + BitVec.ofNat 64 off) ↦ₛ (bs.drop off).take 8) ∗
        ((a + BitVec.ofNat 64 (off + 8)) ↦ₛ bs.drop (off + 8))) := by
    rw [pointsToBytes_split a bs off (by omega),
      pointsToBytes_split _ (bs.drop off) 8 (by simp; omega), List.drop_drop, add_add_ofNat]
  have lmid : ((bs.drop off).take 8).length = 8 := by simp; omega
  have conv : ∀ l : List (BitVec 8), l.length = 8 → ∃ v : BitVec 64, unpack64 v = l := by
    intro l hl
    match l, hl with
    | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
      refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
      simp only [unpack64, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      · apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
        interval_cases i <;> simp
  obtain ⟨old, hold⟩ := conv _ lmid
  rw [e1, ← hold, ← pointsTo64_eq_bytes] at hs
  have hs' : m ⊨ ((a + BitVec.ofNat 64 off) ↦₆₄ old) ∗
      ((a ↦ₛ bs.take off) ∗ ((a + BitVec.ofNat 64 (off + 8)) ↦ₛ bs.drop (off + 8)) ∗ F) :=
    Satisfies.of_eq hs (by ac_rfl)
  refine ⟨(sat64_read hs').2.2, ?_⟩
  have hw := sat64_write hs' w
  have e : splice bs off (unpack64 w) = bs.take off ++ (unpack64 w ++ bs.drop (off + 8)) := by
    simp [splice]
  rw [e, pointsToBytes_append, pointsToBytes_append, ← pointsTo64_eq_bytes]
  have l1 : (bs.take off).length = off := by simp; omega
  rw [l1, add_add_ofNat, show off + (unpack64 w).length = off + 8 by simp]
  exact Satisfies.of_eq hw (by ac_rfl)

end AesGcmFw

end
end

section
section
/-! # Entering a contract, calls, and returning

* `internalOk_of` / `publicOk_of`: reduce a judgment to a run from an entry state, with `EnvOk`
  unpacked and the library's data objects (`dataInit`) held beside the frame.
* `done_of_mkS`: the final state of a run satisfies the judgment.
* `call_entry` / `call_internal`: a call (`bl`, `blr`, or a tail `b`) to a function through its
  contract is one step of the caller.
* `hook_entry`, `call_memcpy`/`call_memset`/`call_memcmp` specs: the same for a hooked external
  function. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj AesGcmDebian VerifiedLibraries.Musl

theorem ex_blr (svc : State → State) (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64)
    (sp : BitVec 64) (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) (n : BitVec 5)
    (hn : n ≠ 31#5) :
    execInstWithSvc svc (.blr (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r n) (upd r 30#5 (pc + 4#64)) sp ps m v := by
  simp [execInstWithSvc, hn]

/-! ## Judgments -/

/-- The goal of a run: the final state of the subroutine entered at `s0`. -/
def Done {α : Type} (pl : Placement) (spec : Spec α) (x : α) (R : SepProp) (s0 sf : State) : Prop :=
  Returned s0 sf ∧ CallingConventionPreserved s0 sf ∧
    (sf.mem ⊨ spec.post x s0 sf ∗ opensslDebianAesGcmLib.dataInit pl ∗ R)

theorem internalOk_of {α : Type} {name : String} {spec : Placement → Spec α} (off : Nat)
    (hsym : lookup name opensslDebianAesGcmText.symbols = some off)
    (hmem : name ∈ opensslDebianAesGcmText.symbols.map Prod.fst)
    (h : ∀ (pl : Placement) (ex : String → Option (State → State)), EnvOk pl ex →
      ∀ (x : α) (R : SepProp) (s0 : State), s0.pc = pl.base + BitVec.ofNat 64 off →
        s0.status = .Running →
        (s0.mem ⊨ (spec pl).pre x s0 ∗ opensslDebianAesGcmLib.dataInit pl ∗ R) →
        (s0.sp &&& 0b1111#64) = 0#64 → (P pl ex).CodeLoaded s0.mem →
        Reach (P pl ex) s0 (Done pl (spec pl) x R s0)) :
    internalOk name spec := by
  refine ⟨hmem, fun pl ex hE => ?_⟩
  unfold subroutine_ok
  intro x R s0 hpc hrun hpre hal
  unfold reaches_outcome
  intro hCL
  have hpre' : s0.mem ⊨ (spec pl).pre x s0 ∗ opensslDebianAesGcmLib.dataInit pl ∗ R :=
    Satisfies.of_eq hpre (by simp only [withData, sepConj_assoc])
  obtain ⟨sf, hst, hr, hcc, hpost⟩ := h pl ex hE x R s0 (by rw [hpc, fnAddr_of hsym]) hrun hpre'
    (by simpa [State.spAligned] using hal) hCL
  exact ⟨sf, hst, Or.inl ⟨hr, hcc, Satisfies.of_eq hpost (by simp only [withData, sepConj_assoc])⟩⟩

theorem publicOk_of {α : Type} {name : String} {spec : Placement → Spec α} (off : Nat)
    (hexp : name ∈ opensslDebianAesGcmLib.exports)
    (hsym : lookup name opensslDebianAesGcmText.symbols = some off)
    (hmem : name ∈ opensslDebianAesGcmText.symbols.map Prod.fst)
    (h : ∀ (pl : Placement) (ex : String → Option (State → State)), EnvOk pl ex →
      ∀ (x : α) (R : SepProp) (s0 : State), s0.pc = pl.base + BitVec.ofNat 64 off →
        s0.status = .Running →
        (s0.mem ⊨ (spec pl).pre x s0 ∗ opensslDebianAesGcmLib.dataInit pl ∗ R) →
        (s0.sp &&& 0b1111#64) = 0#64 → (P pl ex).CodeLoaded s0.mem →
        Reach (P pl ex) s0 (Done pl (spec pl) x R s0)) :
    publicOk name spec :=
  ⟨hexp, internalOk_of off hsym hmem h⟩

/-- A return from an abstract state: `pc` the entry `x30`, `sp` and the callee-saved registers
those of entry, and the postcondition in memory. -/
theorem done_of_mkS {α : Type} {pl : Placement} {spec : Spec α} {x : α} {R : SepProp}
    {s0 s1 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hrun : s1.status = .Running)
    (hpc : pc = s0.regs.regs 30#5) (hsp : sp = s0.sp)
    (hr : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → r k = s0.regs.regs k)
    (hv : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
      (v k).truncate 64 = (s0.vregs.regs k).truncate 64)
    (hpost : m ⊨ spec.post x s0 (mkS s1 pc r sp ps m v) ∗ opensslDebianAesGcmLib.dataInit pl ∗ R) :
    Done pl spec x R s0 (mkS s1 pc r sp ps m v) := by
  refine ⟨⟨?_, hsp, hrun⟩, ⟨hsp, ?_⟩, hpost⟩
  · rw [mkS_pc, hpc]; rfl
  · have g : ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 →
        (mkS s1 pc r sp ps m v).readReg64 (.gpr k) = s0.readReg64 (.gpr k) := by
      intro k h1 h2
      have hk : k ≠ 31#5 := by intro e; subst e; simp at h2
      rw [mkS_readGpr, if_neg hk, readGpr_eq s0 k hk, hr k h1 h2]
    have w : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
        ((mkS s1 pc r sp ps m v).vregs.read k).truncate 64 = (s0.vregs.read k).truncate 64 :=
      fun k h1 h2 => hv k h1 h2
    refine ⟨g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
      g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
      g _ (by decide) (by decide), g _ (by decide) (by decide), g _ (by decide) (by decide),
      g _ (by decide) (by decide), g 29#5 (by decide) (by decide), ?_⟩
    simp only [calleeSavedVRegs, VRegFile.calleeSaved]
    rw [w 8#5 (by decide) (by decide), w 9#5 (by decide) (by decide),
      w 10#5 (by decide) (by decide), w 11#5 (by decide) (by decide),
      w 12#5 (by decide) (by decide), w 13#5 (by decide) (by decide),
      w 14#5 (by decide) (by decide), w 15#5 (by decide) (by decide)]

/-! ## Calls -/

/-- The callee-saved registers `x19`–`x29` of `sf` are those of `r`. -/
def KeptRegs (sf : State) (r : BitVec 5 → BitVec 64) : Prop :=
  ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → sf.regs.regs k = r k

theorem kept_of_cs {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {sf : State}
    (h : CalleeSavedPreserved (mkS s0 pc r sp ps m v) sf) : KeptRegs sf r := by
  intro k hk1 hk2
  obtain ⟨a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, -⟩ := h
  have g : ∀ j : BitVec 5, j ≠ 31#5 → sf.readReg64 (.gpr j) =
      (mkS s0 pc r sp ps m v).readReg64 (.gpr j) → sf.regs.regs j = r j := by
    intro j hj e
    rw [readGpr_eq sf j hj, mkS_readGpr, if_neg hj] at e
    exact e
  have hk : k = BitVec.ofNat 5 k.toNat := by simp
  generalize hj : k.toNat = j at hk hk1 hk2
  subst hk
  interval_cases j
  · exact g _ (by decide) a19
  · exact g _ (by decide) a20
  · exact g _ (by decide) a21
  · exact g _ (by decide) a22
  · exact g _ (by decide) a23
  · exact g _ (by decide) a24
  · exact g _ (by decide) a25
  · exact g _ (by decide) a26
  · exact g _ (by decide) a27
  · exact g _ (by decide) a28
  · exact g 29#5 (by decide) a29

/-- What a caller knows after a call from the registers `r`, `sp`, `v` with return address
`r 30`: the state `sf` is running at the return address with the callee-saved state restored,
the code still loaded. -/
structure Ret (p : Program) (r : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (v : BitVec 5 → BitVec 128) (sf : State) : Prop where
  running : sf.status = .Running
  pc : sf.pc = r 30#5
  sp : sf.sp = sp
  kept : KeptRegs sf r
  vkept : ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
    (sf.vregs.regs k).truncate 64 = (v k).truncate 64
  code : p.CodeLoaded sf.mem

theorem ret_of_outcome {p : Program} {α : Type} {spec : Spec α} {x : α} {F : SepProp}
    {sb : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {sf : State}
    (hpan : ∀ x s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', spec.onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', spec.onOom x s s' = ⌜False⌝)
    (hout : SubroutineOutcome spec x F (mkS sb pc r sp ps m v) sf)
    (hCL : p.CodeLoaded sf.mem) :
    Ret p r sp v sf ∧ (sf.mem ⊨ spec.post x (mkS sb pc r sp ps m v) sf ∗ F) := by
  rcases hout with ⟨⟨hpcf, hspf, hrunf⟩, ⟨_, hcs⟩, hpost⟩ | ⟨_, hpanc⟩ | ⟨code, _, hex⟩ | ⟨_, hoomc⟩
  rotate_left
  · rw [hpan] at hpanc; exact (sat_false hpanc).elim
  · rw [hexit] at hex; exact (sat_false hex).elim
  · rw [hoom] at hoomc; exact (sat_false hoomc).elim
  refine ⟨⟨hrunf, ?_, hspf, kept_of_cs hcs, ?_, hCL⟩, hpost⟩
  · rw [hpcf]
    show (mkS sb pc r sp ps m v).readReg64 (.gpr 30#5) = r 30#5
    rw [mkS_readGpr, if_neg (by decide)]
  · intro k h1 h2
    have hv := hcs.2.2.2.2.2.2.2.2.2.2.2
    simp only [calleeSavedVRegs, VRegFile.calleeSaved, Prod.mk.injEq] at hv
    obtain ⟨a8, a9, a10, a11, a12, a13, a14, a15⟩ := hv
    have hk : k = BitVec.ofNat 5 k.toNat := by simp
    generalize hj : k.toNat = j at hk h1 h2
    subst hk
    interval_cases j
    · exact a8
    · exact a9
    · exact a10
    · exact a11
    · exact a12
    · exact a13
    · exact a14
    · exact a15

/-- At the entry `tgt` of a function with contract `spec`, with the return address in `r 30` and
caller frame `F`: the callee runs and returns. -/
theorem call_entry {α : Type} {p : Program} (spec : Spec α) {tgt : BitVec 64} (x : α)
    (hOk : subroutine_ok p tgt spec)
    (hpan : ∀ x s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', spec.onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', spec.onOom x s s' = ⌜False⌝)
    {sb : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64) (hCL : p.CodeLoaded m)
    (hpre : m ⊨ spec.pre x (mkS sb tgt r sp ps m v) ∗ F)
    (hcont : ∀ sf : State, Ret p r sp v sf →
      (sf.mem ⊨ spec.post x (mkS sb tgt r sp ps m v) sf ∗ F) → Reach p sf Q) :
    Reach p (mkS sb tgt r sp ps m v) Q := by
  unfold subroutine_ok at hOk
  have h := hOk x F (mkS sb tgt r sp ps m v) rfl hrun hpre
    (by simpa [State.spAligned] using hal)
  unfold reaches_outcome at h
  obtain ⟨sf, hsteps, hout⟩ := h hCL
  refine Reach.steps hsteps ?_
  obtain ⟨h1, h2⟩ := ret_of_outcome hpan hexit hoom hout (codeLoaded_steps hsteps hCL)
  exact hcont sf h1 h2

/-- A call to a function of the library through its `internalOk` judgment, at its entry: the
callee's precondition and the data objects, with caller frame `F`. -/
theorem call_internal {α : Type} {name : String} {spec : Placement → Spec α} (x : α)
    (hI : internalOk name spec) {pl : Placement} {ex : String → Option (State → State)}
    (hE : EnvOk pl ex) {off : Nat} (hsym : lookup name opensslDebianAesGcmText.symbols = some off)
    (hpan : ∀ x s s', (spec pl).onPanic x s s' = ⌜False⌝)
    (hexit : ∀ x c s s', (spec pl).onExit x c s s' = ⌜False⌝)
    (hoom : ∀ x s s', (spec pl).onOom x s s' = ⌜False⌝)
    {sb : State} {tgt : BitVec 64} (htgt : tgt = pl.base + BitVec.ofNat 64 off)
    {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running) (hal : sp &&& 0b1111#64 = 0#64)
    (hCL : (P pl ex).CodeLoaded m)
    (hpre : m ⊨ (spec pl).pre x (mkS sb tgt r sp ps m v) ∗
      opensslDebianAesGcmLib.dataInit pl ∗ F)
    (hcont : ∀ sf : State, Ret (P pl ex) r sp v sf →
      (sf.mem ⊨ (spec pl).post x (mkS sb tgt r sp ps m v) sf ∗
        opensslDebianAesGcmLib.dataInit pl ∗ F) → Reach (P pl ex) sf Q) :
    Reach (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  have hOk := hI.2 pl ex hE
  rw [fnAddr_of hsym, ← htgt] at hOk
  refine call_entry (withData pl (spec pl)) x hOk hpan hexit hoom F hrun hal hCL
    (Satisfies.of_eq hpre (by simp only [withData, sepConj_assoc])) fun sf h1 h2 => ?_
  exact hcont sf h1 (Satisfies.of_eq h2 (by simp only [withData, sepConj_assoc]))

/-! ## Hooks -/

end AesGcmFw

end
end

section
section
/-! # One lemma per vector instruction shape, on abstract states `mkS`

Vector results are stated through `lo`, `hi` (the 64-bit halves), `pm` (the 64 × 64 carry-less
product) and `rev64`. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmFw

open Arm64 Arm64.Obj

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

/-! ## Loads and stores of vector registers

`LD1`/`ST1` of 1–4 `Q` registers, without and with post-increment by the transfer size
(`rm = 31`), and `LDR`/`STR`/`LDP`/`STP` of `Q` registers. -/

end exec

end AesGcmFw

end
end

section
section
/-! # The three input/output modes of the contracts (`ioPre`, `ioPost`) -/

set_option autoImplicit false

namespace AesGcmFw

open Arm64 Arm64.Obj AesGcmDebian

/-- From `ioPre`: the input is readable, the output buffer `out` is owned (it holds `buf`: the
output bytes `o`, or the input `x` in place), and handing back `out ↦ₛ y` gives `ioPost`. -/
theorem ioPre_split {m : Memory} {io : Option Bool} {inp out : BitVec 64}
    {x o : List (BitVec 8)} {F : SepProp} (h : m ⊨ ioPre io inp out x o ∗ F)
    (hl : o.length = x.length) :
    Readable m inp x ∧ ∃ buf : List (BitVec 8), buf.length = x.length ∧ ∃ G : SepProp,
      (m ⊨ (out ↦ₛ buf) ∗ G) ∧
      ∀ (m' : Memory) (y : List (BitVec 8)), (m' ⊨ (out ↦ₛ y) ∗ G) →
        m' ⊨ ioPost io inp out x y ∗ F := by
  cases io with
  | none =>
    simp only [ioPre] at h
    rw [sepConj_assoc, sat_pure_sep] at h
    obtain ⟨rfl, h⟩ := h
    refine ⟨readable_of_rw h, x, rfl, F, h, fun m' y h' => ?_⟩
    exact h'
  | some ro =>
    simp only [ioPre] at h
    refine ⟨readable_of_bytesIn (ro := ro) (F := (out ↦ₛ o) ∗ F)
      (Satisfies.of_eq h (by rw [sepConj_assoc])), o, hl, bytesIn ro inp x ∗ F,
      Satisfies.of_eq h (by ac_rfl), fun m' y h' => ?_⟩
    simp only [ioPost]
    exact Satisfies.of_eq h' (by ac_rfl)

end AesGcmFw

end
end

section
section
/-! # The shared stepping library for Debian's AArch64 AES-GCM (everything)

Import this module, or the parts: `MkS` (abstract states), `Exec` (`Reach`, loop rules),
`Program` (environment, hooks, fetch through code slices), `Int` / `Vec` (instruction lemmas),
`Reloc` (relocated instructions), `Mem` (loads and stores in owned bytes), `Call` (judgments,
calls, hooks). Namespace `AesGcmFw` (heap and separation-logic lemmas are in `Arm64`). -/

end
end

section
section
/-! # Shared helpers: extra instruction lemmas, stack words, context fields, returning -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcm128.B

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw

/-! ## Instruction lemmas -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_and32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W32 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((r n).truncate 32 &&& mask.truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.readReg32, State.writeReg, hd, hn,
    BitVec.setWidth_and]

theorem awc32_add (x y : BitVec 32) : (AddWithCarry32 x y false).1 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp [AddWithCarry32, BitVec.toNat_setWidth]
  omega

theorem ex_cmp32_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W32 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (AddWithCarry32 ((r n).truncate 32) (~~~((imm.zeroExtend 64).truncate 32)) true).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.readReg32, State.writeReg, hn]

theorem ex_ccmp_imm (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 5) (nzcv : BitVec 4) :
    execInstWithSvc svc (.condCompareImm .W64 true (.gpr n) imm nzcv .NE)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (if ConditionHolds .NE ps then (AddWithCarry64 (r n) (~~~(imm.zeroExtend 64)) true).2
          else PState.ofBits4 nzcv) m v := by
  cases h : ConditionHolds .NE ps <;>
    simp [execInstWithSvc, h, evalAddSub, State.readReg, hn, State.setPState, mkS,
      State.advancePC, State.readReg64, RegFile.read]

theorem ex_rev_w (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.dataProc1 .W32 .REV (.gpr d) (.gpr n)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((rev32_64 (((r n).truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64))
        sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.readReg32, State.writeReg, hd, hn]

theorem ex_stp_xzr (n : BitVec 5) (hn : n ≠ 31#5)
    (off : BitVec 64) (hw1 : m.canWrite (r n + off) 8 = true)
    (hw2 : m.canWrite (r n + off + 8#64) 8 = true) :
    execInstWithSvc svc (.stp .W64 .xzr .xzr (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps ((m.write64 (r n + off) 0#64).write64 (r n + off + 8#64) 0#64) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw1, hw2, hn,
    Memory.writeSized, AddrMode.baseReg]

end exec

/-! ## Words in owned memory (stack saves) -/

/-- The bytes of a list of 64-bit words. -/
@[reducible] def words (ws : List (BitVec 64)) : List (BitVec 8) := ws.flatMap unpack64

/-! ## Fields of the context -/

theorem read64_uAt {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) :
    (m.read64 (a + BitVec.ofNat 64 off)).toNat = uAt 8 bs off := by
  have e : ∀ j < 8, (bs.getD (off + j) 0).toNat =
      (m.read64 (a + BitVec.ofNat 64 off)).toNat / 2 ^ (8 * j) % 256 := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      ← read64_of h off hn j hj, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hlt := (m.read64 (a + BitVec.ofNat 64 off)).isLt
  simp only [uAt, List.range, List.range.loop, List.foldr_cons, List.foldr_nil]
  rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega),
    e 5 (by omega), e 6 (by omega), e 7 (by omega)]
  simp only [Nat.reduceMul, Nat.reducePow]
  omega

theorem read32_uAt {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 4 ≤ bs.length) :
    (m.read32 (a + BitVec.ofNat 64 off)).toNat = uAt 4 bs off := by
  have e : ∀ j < 4, (bs.getD (off + j) 0).toNat =
      (m.read32 (a + BitVec.ofNat 64 off)).toNat / 2 ^ (8 * j) % 256 := by
    intro j hj
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      ← read32_of h off hn j hj, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hlt := (m.read32 (a + BitVec.ofNat 64 off)).isLt
  simp only [uAt, List.range, List.range.loop, List.foldr_cons, List.foldr_nil]
  rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega)]
  simp only [Nat.reduceMul, Nat.reducePow]
  omega

theorem read64_fn {m : Memory} {a q : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) (hu : uAt 8 bs off = q.toNat) :
    m.read64 (a + BitVec.ofNat 64 off) = q := by
  apply BitVec.eq_of_toNat_eq
  rw [read64_uAt h off hn, hu]

/-! ## Slices of the context -/

/-- The `n` bytes of `bs` at offset `off`. -/
@[reducible] def sl (bs : List (BitVec 8)) (off n : Nat) : List (BitVec 8) := (bs.drop off).take n

theorem sl_length (bs : List (BitVec 8)) (off n : Nat) (h : off + n ≤ bs.length) :
    (sl bs off n).length = n := by
  simp [sl]; omega

theorem sl_getElem? (bs : List (BitVec 8)) (off n i : Nat) :
    (sl bs off n)[i]? = if i < n then bs[off + i]? else none := by
  simp [sl, List.getElem?_take, List.getElem?_drop]

theorem splice_getElem? (bs new : List (BitVec 8)) (off i : Nat) (h : off ≤ bs.length) :
    (splice bs off new)[i]? =
      if i < off then bs[i]? else if i < off + new.length then new[i - off]? else bs[i]? := by
  have l1 : (bs.take off).length = off := by simp; omega
  unfold splice
  rw [List.getElem?_append, List.getElem?_append, List.length_append, l1]
  by_cases h1 : i < off
  · rw [if_pos (show i < off + new.length by omega), if_pos h1, if_pos h1, List.getElem?_take,
      if_pos h1]
  · by_cases h2 : i < off + new.length
    · rw [if_pos h2, if_neg h1, if_neg h1, if_pos h2]
    · rw [if_neg h2, if_neg h1, if_neg h2, List.getElem?_drop]
      congr 1; omega

/-- A slice disjoint from a store is unchanged. -/
@[deprecated "kept" (since := "2026-11-29")] theorem sl_splice_ne (bs new : List (BitVec 8)) (off a n : Nat) (h : off + new.length ≤ bs.length)
    (hd : a + n ≤ off ∨ off + new.length ≤ a) : sl (splice bs off new) a n = sl bs a n := by
  apply List.ext_getElem?
  intro i
  rw [sl_getElem?, sl_getElem?]
  by_cases hi : i < n
  · rw [if_pos hi, if_pos hi, splice_getElem? _ _ _ _ (by omega)]
    rcases hd with hd | hd
    · rw [if_pos (by omega)]
    · rw [if_neg (by omega), if_neg (by omega)]
  · rw [if_neg hi, if_neg hi]

/-- The slice just stored. -/
theorem sl_splice_same (bs new : List (BitVec 8)) (off n : Nat) (h : off + new.length ≤ bs.length)
    (hn : new.length = n) : sl (splice bs off new) off n = new := by
  apply List.ext_getElem?
  intro i
  rw [sl_getElem?]
  by_cases hi : i < n
  · rw [if_pos hi, splice_getElem? _ _ _ _ (by omega), if_neg (by omega), if_pos (by omega)]
    congr 1; omega
  · rw [if_neg hi, List.getElem?_eq_none (by omega)]

theorem sl_sl (bs : List (BitVec 8)) (a n b k : Nat) (h : b + k ≤ n) :
    sl (sl bs a n) b k = sl bs (a + b) k := by
  apply List.ext_getElem?
  intro i
  simp only [sl_getElem?]
  by_cases hi : i < k
  · simp only [if_pos hi]
    rw [if_pos (by omega), Nat.add_assoc]
  · simp only [if_neg hi]

theorem sl_append_sl (bs : List (BitVec 8)) (a n k : Nat) :
    sl bs a (n + k) = sl bs a n ++ sl bs (a + n) k := by
  simp only [sl]
  rw [List.take_add, List.drop_drop]

theorem uAt_sl (n : Nat) (bs : List (BitVec 8)) (off k : Nat) (hk : n ≤ k) :
    uAt n (sl bs off k) 0 = uAt n bs off := by
  have : ∀ i, i < n → (sl bs off k).getD (0 + i) 0 = bs.getD (off + i) 0 := by
    intro i hi
    simp only [Nat.zero_add, List.getD_eq_getElem?_getD, sl_getElem?,
      if_pos (show i < k by omega)]
  unfold uAt
  suffices ∀ l : List Nat, (∀ i ∈ l, i < n) →
      l.foldr (fun i acc => acc * 256 + ((sl bs off k).getD (0 + i) 0).toNat) 0 =
      l.foldr (fun i acc => acc * 256 + (bs.getD (off + i) 0).toNat) 0 from
    this _ (fun i hi => List.mem_range.mp hi)
  intro l
  induction l with
  | nil => intro _; rfl
  | cons c l ih =>
    intro hl
    simp only [List.foldr_cons]
    rw [ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)), this c (hl c (by simp))]

theorem uAt_of_sl (n : Nat) (a b : List (BitVec 8)) (off k : Nat) (hk : n ≤ k)
    (h : sl a off k = sl b off k) : uAt n a off = uAt n b off := by
  rw [← uAt_sl n a off k hk, h, uAt_sl n b off k hk]

theorem uAt_splice_ne (n : Nat) (bs new : List (BitVec 8)) (off a : Nat)
    (h : off + new.length ≤ bs.length) (hd : a + n ≤ off ∨ off + new.length ≤ a) :
    uAt n (splice bs off new) a = uAt n bs a :=
  uAt_of_sl n _ _ a n (Nat.le_refl _) (sl_splice_ne bs new off a n h hd)

/-! ## Borrowing a slice -/

/-- Owned bytes `bs` at `a` without the `n` bytes at offset `off`. -/
def hole (a : BitVec 64) (bs : List (BitVec 8)) (off n : Nat) : SepProp :=
  (a ↦ₛ bs.take off) ∗ ((a + BitVec.ofNat 64 (off + n)) ↦ₛ bs.drop (off + n))

theorem carve (a : BitVec 64) (bs : List (BitVec 8)) (off n : Nat) (h : off + n ≤ bs.length) :
    (a ↦ₛ bs) = ((a + BitVec.ofNat 64 off) ↦ₛ sl bs off n) ∗ hole a bs off n := by
  unfold hole sl
  rw [pointsToBytes_split a bs off (by omega),
    pointsToBytes_split _ (bs.drop off) n (by simp; omega), List.drop_drop, add_add_ofNat]
  ac_rfl

theorem uncarve (a : BitVec 64) (bs new : List (BitVec 8)) (off n : Nat) (h : off + n ≤ bs.length)
    (hn : new.length = n) :
    ((a + BitVec.ofNat 64 off) ↦ₛ new) ∗ hole a bs off n = (a ↦ₛ splice bs off new) := by
  have l1 : (bs.take off).length = off := by rw [List.length_take]; omega
  unfold splice hole
  rw [hn, List.append_assoc, pointsToBytes_append, pointsToBytes_append, l1, hn, add_add_ofNat]
  ac_rfl

/-- Two disjoint slices of owned bytes, the first before the second. -/
theorem carve2 (a : BitVec 64) (bs : List (BitVec 8)) (o1 n1 o2 n2 : Nat) (h12 : o1 + n1 ≤ o2)
    (h : o2 + n2 ≤ bs.length) :
    ∃ G : SepProp,
      (a ↦ₛ bs) = ((a + BitVec.ofNat 64 o1) ↦ₛ sl bs o1 n1) ∗
        ((a + BitVec.ofNat 64 o2) ↦ₛ sl bs o2 n2) ∗ G ∧
      ∀ new : List (BitVec 8), new.length = n1 →
        (a ↦ₛ splice bs o1 new) = ((a + BitVec.ofNat 64 o1) ↦ₛ new) ∗
          ((a + BitVec.ofNat 64 o2) ↦ₛ sl bs o2 n2) ∗ G := by
  refine ⟨(a ↦ₛ bs.take o1) ∗ ((a + BitVec.ofNat 64 (o1 + n1)) ↦ₛ sl bs (o1 + n1) (o2 - (o1 + n1))) ∗
    ((a + BitVec.ofNat 64 (o2 + n2)) ↦ₛ bs.drop (o2 + n2)), ?_, ?_⟩
  all_goals
    have tail : ((a + BitVec.ofNat 64 (o1 + n1)) ↦ₛ bs.drop (o1 + n1)) =
        ((a + BitVec.ofNat 64 (o1 + n1)) ↦ₛ sl bs (o1 + n1) (o2 - (o1 + n1))) ∗
        ((a + BitVec.ofNat 64 o2) ↦ₛ sl bs o2 n2) ∗
        ((a + BitVec.ofNat 64 (o2 + n2)) ↦ₛ bs.drop (o2 + n2)) := by
      rw [pointsToBytes_split _ (bs.drop (o1 + n1)) (o2 - (o1 + n1)) (by simp; omega),
        List.drop_drop, add_add_ofNat, show o1 + n1 + (o2 - (o1 + n1)) = o2 by omega,
        pointsToBytes_split _ (bs.drop o2) n2 (by simp; omega), List.drop_drop, add_add_ofNat]
  · rw [carve a bs o1 n1 (by omega)]
    unfold hole
    rw [tail]; ac_rfl
  · intro new hn
    rw [← uncarve a bs new o1 n1 (by omega) hn]
    unfold hole
    rw [tail]; ac_rfl

/-! ## Stores to the context -/

/-! ## Returning -/

end AesGcm128.B

end
end

section
section
/-! # The calls to `gcm_gmult_v8`, `gcm_ghash_v8` and `aes_v8_encrypt` on the context bytes -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcm128.B

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw Sp80038D Fips197

theorem htable_length (H : BitVec 128) : (htable H).length = 192 := rfl

theorem bytesOfBlock_length (y : BitVec 128) : (bytesOfBlock y).length = 16 := by
  simp [bytesOfBlock]

theorem ghashFrom_length (H : BitVec 128) (a b : List (BitVec 8)) : (ghashFrom H a b).length = 16 :=
  bytesOfBlock_length _

theorem fn_gmult (pl : Placement) :
    opensslDebianAesGcmLib.fnAddr pl "gcm_gmult_v8" = pl.base + BitVec.ofNat 64 0x37b0 :=
  fnAddr_of (by decide +kernel)
theorem fn_ghash (pl : Placement) :
    opensslDebianAesGcmLib.fnAddr pl "gcm_ghash_v8" = pl.base + BitVec.ofNat 64 0x3820 :=
  fnAddr_of (by decide +kernel)
theorem fn_encrypt (pl : Placement) :
    opensslDebianAesGcmLib.fnAddr pl "aes_v8_encrypt" = pl.base + BitVec.ofNat 64 0x2a0 :=
  fnAddr_of (by decide +kernel)

section
variable {pl : Placement} {ex : String → Option (State → State)} {sb : State} {tgt : BitVec 64}
  {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState} {m : Memory}
  {v : BitVec 5 → BitVec 128} {Q : State → Prop} {c : BitVec 64} {cb : List (BitVec 8)}
  {F : SepProp}

/-- `gcm_gmult_v8(ctx + 64, ctx + 96)`. -/
theorem call_gmult (hE : EnvOk pl ex) {H : BitVec 128}
    (htgt : tgt = opensslDebianAesGcmLib.fnAddr pl "gcm_gmult_v8")
    (h0 : r 0#5 = c + 64#64) (h1 : r 1#5 = c + 96#64) (hrun : sb.status = .Running)
    (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P pl ex).CodeLoaded m) (hcb : cb.length = 448)
    (ht : sl cb 96 192 = htable H)
    (hm : m ⊨ (c ↦ₛ cb) ∗ opensslDebianAesGcmLib.dataInit pl ∗ F)
    (hc : ∀ sf : State, Ret (P pl ex) r sp v sf →
      (sf.mem ⊨ (c ↦ₛ splice cb 64 (bytesOfBlock (mul (blockOfBytes (sl cb 64 16)) H))) ∗
        opensslDebianAesGcmLib.dataInit pl ∗ F) → Reach (P pl ex) sf Q) :
    Reach (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  obtain ⟨G, e1, e2⟩ := carve2 c cb 64 16 96 192 (by omega) (by omega)
  have hxl : (sl cb 64 16).length = 16 := sl_length _ _ _ (by omega)
  refine call_internal (false, H, sl cb 64 16) publicOk_gcm_gmult_v8.2 hE
    (off := 0x37b0) (by decide +kernel) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) (htgt.trans (fn_gmult pl)) (G ∗ F) hrun hal hCL ?_ ?_
  · have e0 : (mkS sb tgt r sp ps m v).readReg64 .x0 = c + 64#64 := h0
    have e1' : (mkS sb tgt r sp ps m v).readReg64 .x1 = c + 96#64 := h1
    simp only [gmultSpec, e0, e1', bytesIn, Bool.false_eq_true, if_false, sepConj_assoc]
    rw [sat_pure_sep]
    refine ⟨hxl, ?_⟩
    rw [e1, ht] at hm
    exact Satisfies.of_eq hm (by ac_rfl)
  · intro sf hret hpost
    refine hc sf hret ?_
    have e0 : (mkS sb tgt r sp ps m v).readReg64 .x0 = c + 64#64 := h0
    have e1' : (mkS sb tgt r sp ps m v).readReg64 .x1 = c + 96#64 := h1
    simp only [gmultSpec, e0, e1', bytesIn, Bool.false_eq_true, if_false, sepConj_assoc] at hpost
    rw [e2 _ (bytesOfBlock_length _), ht]
    exact Satisfies.of_eq hpost (by ac_rfl)

/-- `gcm_ghash_v8(ctx + 64, ctx + 96, ctx + 400, n)`. -/
theorem call_ghash (hE : EnvOk pl ex) {H : BitVec 128} (n : Nat) (hn : 16 ≤ n) (hn2 : n ≤ 48)
    (hn3 : n % 16 = 0)
    (htgt : tgt = opensslDebianAesGcmLib.fnAddr pl "gcm_ghash_v8")
    (h0 : r 0#5 = c + 64#64) (h1 : r 1#5 = c + 96#64) (h2 : r 2#5 = c + 400#64)
    (h3 : (r 3#5).toNat = n) (hrun : sb.status = .Running)
    (hal : sp &&& 0b1111#64 = 0#64) (hCL : (P pl ex).CodeLoaded m) (hcb : cb.length = 448)
    (ht : sl cb 96 192 = htable H)
    (hm : m ⊨ (c ↦ₛ cb) ∗ opensslDebianAesGcmLib.dataInit pl ∗ F)
    (hc : ∀ sf : State, Ret (P pl ex) r sp v sf →
      (sf.mem ⊨ (c ↦ₛ splice cb 64 (ghashFrom H (sl cb 64 16) (sl cb 400 n))) ∗
        opensslDebianAesGcmLib.dataInit pl ∗ F) → Reach (P pl ex) sf Q) :
    Reach (P pl ex) (mkS sb tgt r sp ps m v) Q := by
  obtain ⟨G, e1, e2⟩ := carve2 c cb 64 16 96 (304 + n) (by omega) (by omega)
  have hxl : (sl cb 64 16).length = 16 := sl_length _ _ _ (by omega)
  have hml : (sl cb 400 n).length = n := sl_length _ _ _ (by omega)
  have split : ((c + BitVec.ofNat 64 96) ↦ₛ sl cb 96 (304 + n)) =
      ((c + BitVec.ofNat 64 96) ↦ₛ htable H) ∗
      ((c + BitVec.ofNat 64 288) ↦ₛ sl cb 288 112) ∗
      ((c + BitVec.ofNat 64 400) ↦ₛ sl cb 400 n) := by
    rw [show 304 + n = 192 + (112 + n) by omega, sl_append_sl, sl_append_sl, ht,
      pointsToBytes_append, pointsToBytes_append, htable_length, sl_length _ _ _ (by omega),
      add_add_ofNat, add_add_ofNat]
  refine call_internal (false, false, H, sl cb 64 16, sl cb 400 n) publicOk_gcm_ghash_v8.2 hE
    (off := 0x3820) (by decide +kernel) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) (htgt.trans (fn_ghash pl))
    (((c + BitVec.ofNat 64 288) ↦ₛ sl cb 288 112) ∗ G ∗ F) hrun hal hCL ?_ ?_
  · have e0 : (mkS sb tgt r sp ps m v).readReg64 .x0 = c + 64#64 := h0
    have e1' : (mkS sb tgt r sp ps m v).readReg64 .x1 = c + 96#64 := h1
    have e2' : (mkS sb tgt r sp ps m v).readReg64 .x2 = c + 400#64 := h2
    have e3' : (mkS sb tgt r sp ps m v).readReg64 .x3 = r 3#5 := rfl
    simp only [ghashSpec, e0, e1', e2', e3', bytesIn, Bool.false_eq_true, if_false, sepConj_assoc]
    rw [sat_pure_sep]
    refine ⟨⟨hxl, by rw [h3, hml], by omega, by omega⟩, ?_⟩
    rw [e1, split] at hm
    exact Satisfies.of_eq hm (by ac_rfl)
  · intro sf hret hpost
    refine hc sf hret ?_
    have e0 : (mkS sb tgt r sp ps m v).readReg64 .x0 = c + 64#64 := h0
    have e1' : (mkS sb tgt r sp ps m v).readReg64 .x1 = c + 96#64 := h1
    have e2' : (mkS sb tgt r sp ps m v).readReg64 .x2 = c + 400#64 := h2
    simp only [ghashSpec, e0, e1', e2', bytesIn, Bool.false_eq_true, if_false, sepConj_assoc] at hpost
    rw [e2 _ (ghashFrom_length _ _ _), split]
    exact Satisfies.of_eq hpost (by ac_rfl)

end

end AesGcm128.B

end
end

section
section
/-! # Helpers for the `gcm128.c` proofs (prover A): stack cells, fields, extra instructions -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcm128.A

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw

/-! ## Stack cells (copied from `AesGcmDebianUpdate/Sep`) -/

theorem eight_bytes (l : List (BitVec 8)) (hl : l.length = 8) : ∃ v : BitVec 64, unpack64 v = l := by
  match l, hl with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
    simp only [unpack64, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      interval_cases i <;> simp

theorem region_cell (a : BitVec 64) : memRegion a 8 ⊢ ∃∗ v : BitVec 64, a ↦₆₄ v := by
  intro h hh
  obtain ⟨bs, hb⟩ := memRegion_entails_bytes a 8 (by omega) h hh
  obtain ⟨hl, hb⟩ := pure_sepConj_holds.mp hb
  obtain ⟨v, hv⟩ := eight_bytes bs hl
  refine ⟨v, ?_⟩
  show (a ↦₆₄ v).holds h
  rw [pointsTo64_eq_bytes, hv]; exact hb

theorem cell_region (a v : BitVec 64) : (a ↦₆₄ v) ⊢ memRegion a 8 := by
  rw [pointsTo64_eq_bytes]
  have := bytes_entails_memRegion a (unpack64 v)
  rwa [unpack64_length] at this

/-- Take the first 8 bytes of a region as a cell. -/
theorem sat_cell {m : Memory} {a b : BitVec 64} {n k : Nat} {F : SepProp}
    (h : m ⊨ memRegion a n ∗ F) (hn : n = 8 + k) (hk : n < 2 ^ 64) (hb : b = a + 8#64) :
    ∃ v : BitVec 64, m ⊨ memRegion b k ∗ (a ↦₆₄ v) ∗ F := by
  subst hn hb
  have h1 := sat_sep_mono h (memRegion_split a 8 k hk)
  have h2 := sat_sep_mono (Satisfies.of_eq h1
    (Q := memRegion a 8 ∗ (memRegion (a + BitVec.ofNat 64 8) k ∗ F)) (by ac_rfl)) (region_cell a)
  rw [sepExists_sepConj, sat_sepExists] at h2
  obtain ⟨v, h2⟩ := h2
  exact ⟨v, Satisfies.of_eq h2 (by ac_rfl)⟩


/-! ## Stores to pairs of cells -/

theorem sat_stp {m : Memory} {a b u w : BitVec 64} {F : SepProp}
    (h : m ⊨ (a ↦₆₄ u) ∗ (b ↦₆₄ w) ∗ F) (x y : BitVec 64) :
    m.canWrite a 8 = true ∧ m.canWrite b 8 = true ∧
      (m.write64 a x).write64 b y ⊨ (a ↦₆₄ x) ∗ (b ↦₆₄ y) ∗ F := by
  have h2 : m ⊨ (b ↦₆₄ w) ∗ ((a ↦₆₄ u) ∗ F) := Satisfies.of_eq h (by ac_rfl)
  refine ⟨(sat64_read h).2.2, (sat64_read h2).2.2, ?_⟩
  have h3 := sat64_write h x
  have h4 := sat64_write (Satisfies.of_eq h3 (Q := (b ↦₆₄ w) ∗ ((a ↦₆₄ x) ∗ F)) (by ac_rfl)) y
  exact Satisfies.of_eq h4 (by ac_rfl)

theorem sat_ldp {m : Memory} {a b u w : BitVec 64} {F : SepProp}
    (h : m ⊨ (a ↦₆₄ u) ∗ (b ↦₆₄ w) ∗ F) :
    m.canRead a 8 = true ∧ m.canRead b 8 = true ∧ m.read64 a = u ∧ m.read64 b = w := by
  have h2 : m ⊨ (b ↦₆₄ w) ∗ ((a ↦₆₄ u) ∗ F) := Satisfies.of_eq h (by ac_rfl)
  exact ⟨(sat64_read h).2.1, (sat64_read h2).2.1, (sat64_read h).1, (sat64_read h2).1⟩


/-! ## Little-endian fields and slices -/

theorem uAt8_unpack (v : BitVec 64) : uAt 8 (unpack64 v) 0 = v.toNat := by
  have e : ∀ j < 8, ((unpack64 v).getD (0 + j) 0).toNat = v.toNat / 2 ^ (8 * j) % 256 := by
    intro j hj
    rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simpa using hj),
      Option.getD_some, unpack64_getElem v j hj, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  have hlt := v.isLt
  simp only [uAt, List.range, List.range.loop, List.foldr_cons, List.foldr_nil]
  rw [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega),
    e 5 (by omega), e 6 (by omega), e 7 (by omega)]
  simp only [Nat.reduceMul, Nat.reducePow]
  omega

/-! ## Carving a slice out of owned bytes -/


/-! ## Narrow stores -/

theorem sat_write8 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (off : Nat) (h : off < bs.length) (b : BitVec 8) :
    m.canWrite (a + BitVec.ofNat 64 off) 1 = true ∧
    m.write8 (a + BitVec.ofNat 64 off) b ⊨ (a ↦ₛ bs.set off b) ∗ F := by
  refine ⟨canWrite_of fun i hi => ?_, sat_bytes_write hs off h b⟩
  have := (sat_bytes_read hs off h).2.1
  have e : i = 0 := by omega
  subst e
  simpa using this

theorem set4_eq_splice (bs : List (BitVec 8)) (off : Nat) (h : off + 4 ≤ bs.length)
    (a b c d : BitVec 8) :
    (((bs.set off a).set (off + 1) b).set (off + 2) c).set (off + 3) d =
      splice bs off [a, b, c, d] := by
  apply List.ext_getElem
  · simp [splice]; omega
  · intro i h1 h2
    simp only [splice, List.getElem_set, List.getElem_append, List.getElem_take, List.getElem_drop,
      List.length_append, List.length_take, List.length_cons, List.length_nil,
      Nat.min_eq_left (show off ≤ bs.length by omega)]
    by_cases h3 : i < off
    · simp [h3, show i < off + 4 by omega, show off + 3 ≠ i by omega, show off + 2 ≠ i by omega,
        show off + 1 ≠ i by omega, show off ≠ i by omega]
    · by_cases h4 : i < off + 4
      · have : i = off ∨ i = off + 1 ∨ i = off + 2 ∨ i = off + 3 := by omega
        rcases this with e | e | e | e <;> subst e <;> simp
      · simp [h3, h4, show off + 3 ≠ i by omega, show off + 2 ≠ i by omega,
          show off + 1 ≠ i by omega, show off ≠ i by omega,
          show off + (0 + 1 + 1 + 1 + 1) + (i - (off + (0 + 1 + 1 + 1 + 1))) = i by omega]

theorem sat_write32 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} {F : SepProp}
    (hs : m ⊨ (a ↦ₛ bs) ∗ F) (off : Nat) (h : off + 4 ≤ bs.length) (w : BitVec 32) :
    m.canWrite (a + BitVec.ofNat 64 off) 4 = true ∧
    m.write32 (a + BitVec.ofNat 64 off) w ⊨ (a ↦ₛ splice bs off (leBytes 4 w)) ∗ F := by
  have e : leBytes 4 w = [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8,
      w.extractLsb' 24 8] := by simp [leBytes, List.range_succ]
  refine ⟨canWrite_of fun i hi => ?_, ?_⟩
  · rw [add_add_ofNat]; exact (sat_bytes_read hs (off + i) (by omega)).2.1
  have s0 := (sat_write8 hs off (by omega) (w.extractLsb' 0 8)).2
  have s1 := (sat_write8 s0 (off + 1) (by simp; omega) (w.extractLsb' 8 8)).2
  have s2 := (sat_write8 s1 (off + 2) (by simp; omega) (w.extractLsb' 16 8)).2
  have s3 := (sat_write8 s2 (off + 3) (by simp; omega) (w.extractLsb' 24 8)).2
  rw [set4_eq_splice _ _ h, ← e] at s3
  simp only [Memory.write32, show a + BitVec.ofNat 64 off + 0#64 = a + BitVec.ofNat 64 off from
      BitVec.add_zero _,
    show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
    show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
    show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, add_add_ofNat]
  exact s3

/-! ## Extra instructions -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_cbnz64 (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W64 true (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if r t = 0#64 then pc + 4#64 else pc + off) r sp ps m v := by
  by_cases h : r t = 0#64 <;> simp [execInstWithSvc, State.readReg, ht, h]

theorem ex_cbzW (nz : Bool) (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.cbz .W32 nz (.gpr t) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if (decide ((r t).truncate 32 = 0#32) != nz) = true then pc + off else pc + 4#64)
        r sp ps m v := by
  have e : (BitVec.setWidth 64 (BitVec.setWidth 32 (r t)) = 0#64) ↔ (r t).truncate 32 = 0#32 := by
    simp only [← BitVec.toNat_inj, BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth,
      BitVec.toNat_ofNat]
    omega
  by_cases h : (r t).truncate 32 = 0#32 <;> cases nz <;>
    simp [execInstWithSvc, State.readReg, State.readReg32, ht, e, h]

theorem ex_adds (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W64 .ADDS (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + r k)) sp (AddWithCarry64 (r n) (r k) false).2 m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, shiftVal, shift64,
    hd, hn, hk, awc_false_fst]

theorem ex_ccmpR (n k : BitVec 5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) (f : BitVec 4) (c : CondCode) :
    execInstWithSvc svc (.condCompareReg .W64 true (.gpr n) (.gpr k) f c) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (if ConditionHolds c ps then (AddWithCarry64 (r n) (~~~(r k)) true).2
          else PState.ofBits4 f) m v := by
  cases h : ConditionHolds c ps <;>
    simp [execInstWithSvc, h, evalAddSub, State.readReg, hn, hk, State.setPState, mkS,
      State.advancePC, State.readReg64, RegFile.read]

theorem ex_ccmpI0 (n : BitVec 5) (hn : n ≠ 31#5) (f : BitVec 4) (c : CondCode) :
    execInstWithSvc svc (.condCompareImm .W64 true (.gpr n) 0x00#5 f c) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (if ConditionHolds c ps then (AddWithCarry64 (r n) (~~~(0#64)) true).2
          else PState.ofBits4 f) m v := by
  cases h : ConditionHolds c ps <;>
    simp [execInstWithSvc, h, evalAddSub, State.readReg, hn, State.setPState, mkS,
      State.advancePC, State.readReg64, RegFile.read]

theorem ex_ldrw (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read32 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_strw (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 4 = true) :
    execInstWithSvc svc (.str .W32 (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write32 (r n + off) ((r t).truncate 32)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ht, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_ldrb_off (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read8 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldrb_post1 (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (htn : t ≠ n)
    (off : BitVec 64) (hr : m.canRead (r n) 1 = true) :
    execInstWithSvc svc (.ldr .W32 .B8 false (.gpr t) (.PostIndex (.gpr n) off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r t ((m.read8 (r n)).zeroExtend 64)) n (r n + off))
        sp ps m v := by
  have : upd (upd r n (r n + off)) t ((m.read8 (r n)).zeroExtend 64) =
      upd (upd r t ((m.read8 (r n)).zeroExtend 64)) n (r n + off) := by
    funext j
    simp only [upd_apply]
    by_cases h1 : j = t
    · subst h1; simp [htn]
    · by_cases h2 : j = n <;> simp [h1, h2, Ne.symm htn]
  rw [← this]
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_eor32 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .EOR (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r n).truncate 32 ^^^ (r k).truncate 32).zeroExtend 64))
        sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.readReg32, State.writeReg, shiftVal,
    shift32, hd, hn, hk]

theorem ex_mov32 (d k : BitVec 5) (hd : d ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W32 .ORR (.gpr d) .xzr (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (((r k).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.readReg32, State.writeReg, shiftVal,
    shift32, hd, hk]

theorem ex_add_imm32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W32 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((r n).truncate 32 + imm.zeroExtend 32).zeroExtend 64)) sp ps m v := by
  have e : ∀ x y : BitVec 32, (AddWithCarry32 x y false).1 = x + y := by
    intro x y
    apply BitVec.eq_of_toNat_eq
    simp [AddWithCarry32, BitVec.toNat_setWidth]
    omega
  have e2 : (imm.zeroExtend 64).truncate 32 = imm.zeroExtend 32 := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth]
  simp [execInstWithSvc, evalAddSub, State.readReg, State.readReg32, State.writeReg, e, hd, hn]
  try rw [← e2]; rfl

theorem ex_ands32 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W32 .ANDS (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((r n).truncate 32 &&& mask.truncate 32).zeroExtend 64)) sp
        { n := ((r n).truncate 32 &&& mask.truncate 32).msb,
          z := (r n).truncate 32 &&& mask.truncate 32 == 0#32, c := false, v := false } m v := by
  have e : ∀ x : BitVec 64,
      BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 x) &&& mask) =
        BitVec.setWidth 32 x &&& BitVec.setWidth 32 mask := by
    intro x; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show i < 64 by omega]
  simp [execInstWithSvc, evalLogical, State.readReg, State.readReg32, State.writeReg, hd, hn,
    State.setPState, mkS, State.advancePC, State.readReg64, State.writeReg64, RegFile.read,
    RegFile.write, e]
  try rfl

theorem ex_ands64 (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .ANDS (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& mask)) sp
        { n := (r n &&& mask).msb, z := r n &&& mask == 0#64, c := false, v := false } m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd, hn,
    State.setPState, mkS, State.advancePC, State.readReg64, State.writeReg64, RegFile.read,
    RegFile.write]
  try rfl

theorem ex_add_uxtw (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubExt .W64 .ADD (.gpr d) (.gpr n) (.gpr k) .UXTW 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + ((r k).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, extendVal, awc_false_fst, hd,
    hn, hk]

end exec

/-! ## Runs of `mov xk, #0` -/

theorem zero_run {pl : Placement} {ex : String → Option (State → State)} {s0 : State}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hrun : s0.status = .Running) (ks : List (BitVec 5)) :
    ∀ (off : Nat) (r : BitVec 5 → BitVec 64),
      (∀ j (h : j < ks.length), ks[j] ≠ 31#5 ∧
        (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 (off + 4 * j)) =
          some (.moveWide .W64 .MOVZ (.gpr ks[j]) 0x0000#16 0)) →
      (∀ r' : BitVec 5 → BitVec 64, (∀ k, k ∉ ks → r' k = r k) →
        Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 (off + 4 * ks.length)) r' sp ps m v) Q) →
      Reach (P pl ex) (mkS s0 (pl.base + BitVec.ofNat 64 off) r sp ps m v) Q := by
  induction ks with
  | nil =>
    intro off r _ h
    exact h r (fun _ _ => rfl)
  | cons k ks ih =>
    intro off r hf h
    have h0 := hf 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.mul_zero, Nat.add_zero] at h0
    refine Reach.mk hrun h0.2 ?_
    rw [ex_movz64 _ h0.1, pc4]
    refine ih (off + 4) _ (fun j hj => ?_) (fun r' hr' => ?_)
    · have := hf (j + 1) (by simp; omega)
      simp only [List.getElem_cons_succ] at this
      rwa [show off + 4 + 4 * j = off + 4 * (j + 1) by omega]
    · rw [show off + 4 + 4 * ks.length = off + 4 * (k :: ks).length by simp; omega]
      refine h r' (fun j hj => ?_)
      simp only [List.mem_cons, not_or] at hj
      rw [hr' j hj.2, upd_ne _ _ hj.1]

/-! ## Saved register pairs in a stack region -/

theorem memRegion_zero (a : BitVec 64) : memRegion a 0 = emp := by
  have h1 : memRegion a 0 ⊢ emp := by
    intro h hh
    obtain ⟨bs, hb⟩ := memRegion_entails_bytes a 0 (by omega) h hh
    obtain ⟨hl, hb⟩ := pure_sepConj_holds.mp hb
    obtain rfl := List.eq_nil_of_length_eq_zero hl
    exact hb
  have h2 : emp ⊢ memRegion a 0 := fun h hh => bytes_entails_memRegion a [] h hh
  ext h
  exact ⟨h1 h, h2 h⟩

theorem carve_pair {m : Memory} {a : BitVec 64} {n : Nat} {F : SepProp}
    (h : m ⊨ memRegion a n ∗ F) (off k : Nat) (hn : n = off + 16 + k) (hk : n < 2 ^ 64) :
    ∃ u w : BitVec 64, m ⊨ ((a + BitVec.ofNat 64 off) ↦₆₄ u) ∗
      ((a + BitVec.ofNat 64 (off + 8)) ↦₆₄ w) ∗ memRegion a off ∗
      memRegion (a + BitVec.ofNat 64 (off + 16)) k ∗ F := by
  subst hn
  have h1 := sat_sep_mono h (show memRegion a (off + 16 + k) ⊢ _ from by
    rw [show off + 16 + k = off + (16 + k) by omega]
    exact memRegion_split a off (16 + k) (by omega))
  have h2 : m ⊨ memRegion (a + BitVec.ofNat 64 off) (16 + k) ∗ (memRegion a off ∗ F) :=
    Satisfies.of_eq h1 (by ac_rfl)
  obtain ⟨u, h3⟩ := sat_cell (b := a + BitVec.ofNat 64 (off + 8)) (k := 8 + k) h2
    (by omega) (by omega) (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      add_add_ofNat])
  obtain ⟨w, h4⟩ := sat_cell (b := a + BitVec.ofNat 64 (off + 16)) (k := k) h3
    (by omega) (by omega) (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      add_add_ofNat])
  exact ⟨u, w, Satisfies.of_eq h4 (by ac_rfl)⟩

theorem uncarve_pair (a u w : BitVec 64) (off k n : Nat) (hn : n = off + 16 + k)
    (hk : n < 2 ^ 64) :
    ((a + BitVec.ofNat 64 off) ↦₆₄ u) ∗ ((a + BitVec.ofNat 64 (off + 8)) ↦₆₄ w) ∗
      memRegion a off ∗ memRegion (a + BitVec.ofNat 64 (off + 16)) k ⊢ memRegion a n := by
  subst hn
  have s1 : memRegion a off ∗ ((a + BitVec.ofNat 64 off) ↦₆₄ u) ⊢ memRegion a (off + 8) :=
    Entails.trans (sepConj_mono (Entails.refl _) (cell_region _ u))
      (memRegion_merge _ _ off 8 rfl (by omega) (by omega))
  have s2 : memRegion a (off + 8) ∗ ((a + BitVec.ofNat 64 (off + 8)) ↦₆₄ w) ⊢
      memRegion a (off + 16) :=
    Entails.trans (sepConj_mono (Entails.refl _) (cell_region _ w))
      (memRegion_merge _ _ (off + 8) 8 rfl (by omega) (by omega))
  have s3 := memRegion_merge a (a + BitVec.ofNat 64 (off + 16)) (off + 16) k rfl (by omega)
    (by omega)
  refine Entails.trans (Entails.of_eq (Q := (((memRegion a off ∗ ((a + BitVec.ofNat 64 off) ↦₆₄ u)) ∗
      ((a + BitVec.ofNat 64 (off + 8)) ↦₆₄ w)) ∗
      memRegion (a + BitVec.ofNat 64 (off + 16)) k)) (by ac_rfl)) ?_
  exact Entails.trans (sepConj_mono (Entails.trans (sepConj_mono s1 (Entails.refl _)) s2)
    (Entails.refl _)) s3

/-- `sat_stp` at a pair `a`, `a + 8`. -/
theorem stp_pair {m : Memory} {a b u w : BitVec 64} {F : SepProp}
    (h : m ⊨ (a ↦₆₄ u) ∗ (b ↦₆₄ w) ∗ F) (hb : b = a + 8#64) (x y : BitVec 64) :
    m.canWrite a 8 = true ∧ m.canWrite (a + 8#64) 8 = true ∧
      (m.write64 a x).write64 (a + 8#64) y ⊨ (a ↦₆₄ x) ∗ (b ↦₆₄ y) ∗ F := by
  subst hb; exact sat_stp h x y

theorem ldp_pair {m : Memory} {a b u w : BitVec 64} {F : SepProp}
    (h : m ⊨ (a ↦₆₄ u) ∗ (b ↦₆₄ w) ∗ F) (hb : b = a + 8#64) :
    m.canRead a 8 = true ∧ m.canRead (a + 8#64) 8 = true ∧ m.read64 a = u ∧
      m.read64 (a + 8#64) = w := by
  subst hb; exact sat_ldp h

/-! ## Callee-saved registers -/

/-! ## The carry chain `adds; ccmp …, #2, lo; b.hi` -/

theorem hi_limit (a b lim : BitVec 64) :
    ConditionHolds .HI (if ConditionHolds .CC (AddWithCarry64 a b false).2 = true then
        (AddWithCarry64 (a + b) (~~~lim) true).2 else PState.ofBits4 0x2#4) =
      decide (lim.toNat < a.toNat + b.toNat) := by
  have ec : (AddWithCarry64 a b false).2.c = decide (2 ^ 64 ≤ a.toNat + b.toNat) := by
    have ha := a.isLt; have hb := b.isLt
    simp only [AddWithCarry64, BitVec.msb_eq_decide]
    simp [BitVec.toNat_setWidth, BitVec.toNat_add]
    omega
  have el := lim.isLt
  simp only [ConditionHolds.eq_def .CC, ec]
  by_cases h : 2 ^ 64 ≤ a.toNat + b.toNat
  · simp only [h, decide_true, Bool.not_true, Bool.false_eq_true, if_false]
    rw [show ConditionHolds .HI (PState.ofBits4 0x2#4) = true by decide]
    symm; rw [decide_eq_true_eq]; omega
  · simp only [h, decide_false, Bool.not_false, if_true, hi_cmp]
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]

/-! ## Fetch inside a relocation-free slice -/

def noRel (F len : Nat) : Bool :=
  opensslDebianAesGcmText.relocs.all fun r => decide (r.off < F ∨ F + len ≤ r.off)

theorem fseg {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} (S : Slice F W) (hr : noRel F (4 * W.length) = true)
    (i off : Nat) (w : BitVec 32) (ins : Instr) (hw : W[i]? = some w)
    (hoff : off = F + 4 * i ∧ off % 4 = 0 ∧ off + 4 ≤ 66656) (hd : decode w = some ins) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  have hi := (List.getElem?_eq_some_iff.mp hw).1
  exact fetch_slice hP hCL S i off hw hoff
    (relocAt_none_of_range hr (by omega) (by omega)) hd

/-! ## Fetch from a decoded segment -/

theorem fetch_list {pl : Placement} {ex : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmLib.Placeable pl) (hCL : (P pl ex).CodeLoaded m)
    {F : Nat} {W : List (BitVec 32)} {I : List Instr} (S : Slice F W)
    (hr : noRel F (4 * W.length) = true) (hd : W.map decode = I.map some)
    (hF : F % 4 = 0 ∧ F + 4 * W.length ≤ 66656)
    (i off : Nat) (ins : Instr) (hi : I[i]? = some ins) (hoff : off = F + 4 * i) :
    (P pl ex).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  have hl : W.length = I.length := by simpa using congrArg List.length hd
  obtain ⟨hiI, hi'⟩ := List.getElem?_eq_some_iff.mp hi
  have hiW : i < W.length := by omega
  have hdi : decode W[i] = some ins := by
    have := congrArg (fun l : List (Option Instr) => l[i]?) hd
    simp only [List.getElem?_map, List.getElem?_eq_getElem hiW, hi, Option.map_some,
      Option.some.injEq] at this
    exact this
  exact fseg hP hCL S hr i off W[i] ins (List.getElem?_eq_getElem hiW) (by omega) hdi

/-- `pc + off` for a branch to the block offset `t`. -/
theorem br_to (b off : BitVec 64) (k t : Nat) (h : BitVec.ofNat 64 k + off = BitVec.ofNat 64 t) :
    b + BitVec.ofNat 64 k + off = b + BitVec.ofNat 64 t := by
  rw [BitVec.add_assoc, h]

theorem mem_of_lookup {n : String} {o : Nat}
    (h : lookup n opensslDebianAesGcmText.symbols = some o) :
    n ∈ opensslDebianAesGcmText.symbols.map Prod.fst := by
  have : ∀ l : List (String × Nat), lookup n l = some o → n ∈ l.map Prod.fst := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons a l ih =>
      obtain ⟨k, v⟩ := a
      intro h
      unfold lookup at h
      rw [List.find?_cons] at h
      split at h
      · rename_i e; simp only [beq_iff_eq] at e; simp [e]
      · exact List.mem_cons_of_mem _ (ih h)
  exact this _ h

/-- Start a run from the entry state as an abstract state. -/
theorem reach_entry {p : Program} {s0 : State} {Q : State → Prop} {a : BitVec 64} (h : s0.pc = a)
    (hr : Reach p (mkS s0 a s0.regs.regs s0.sp s0.pstate s0.mem s0.vregs.regs) Q) : Reach p s0 Q := by
  subst h; exact hr

end AesGcm128.A

end
end

section
section
/-! # The machine state of `CRYPTO_gcm128_{en,de}crypt_ctr32`

The environment of a call (`Env`), the context bytes that do not change (`Fixed`), the memory
(`Rest`), the three buffer modes part way through (`IOAt`), and the calls to the callees. -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcm128.C

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw Sp80038D Fips197
open AesGcm128.B (sl sl_length sl_splice_ne sl_splice_same uAt_splice_ne carve uncarve carve2
  read64_uAt read32_uAt read64_fn words)

/-! ## Instructions -/

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_strb_post1 (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n) 1 = true) :
    execInstWithSvc svc (.str .B8 (.gpr t) (.PostIndex (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (r n + off)) sp ps (m.write8 (r n) ((r t).truncate 8)) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, ht, hn,
    Memory.writeSized, AddrMode.baseReg, State.writeReg]

theorem ex_strw_zr (n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hw : m.canWrite (r n + off) 4 = true) :
    execInstWithSvc svc (.str .W32 .xzr (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps (m.write32 (r n + off) 0#32) v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hw, hn,
    Memory.writeSized, AddrMode.baseReg]

theorem ex_cset (d : BitVec 5) (hd : d ≠ 31#5) (c : CondCode) :
    execInstWithSvc svc (.condSelect .W32 .CSINC (.gpr d) .xzr .xzr c) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (if ConditionHolds c ps = true then 0#64 else 1#64)) sp ps m v := by
  by_cases h : ConditionHolds c ps = true <;>
    simp [execInstWithSvc, State.readReg, State.readReg32, State.writeReg, hd, h]

theorem ex_add32 (d n k : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (hk : k ≠ 31#5) :
    execInstWithSvc svc (.addSubShift .W32 .ADD (.gpr d) (.gpr n) (.gpr k) .LSL 0)
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64)
        (upd r d (((r n).truncate 32 + (r k).truncate 32).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.readReg32, State.writeReg, shiftVal,
    shift32, AesGcm128.B.awc32_add, hd, hn, hk]

end exec

theorem ls_cmp (x y : BitVec 64) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  have h := hi_cmp x y
  have e : ∀ ps : PState, ConditionHolds .LS ps = !ConditionHolds .HI ps := by
    intro ps
    simp only [ConditionHolds]
  rw [e, h]
  by_cases c : y.toNat < x.toNat
  · simp [c, show ¬ x.toNat ≤ y.toNat by omega]
  · simp [c, show x.toNat ≤ y.toNat by omega]

/-! ## The environment of a call -/

structure Env where
  pl : Placement
  ex : String → Option (State → State)
  s0 : State
  roK : Bool
  kp : BitVec 64
  ks : List (BitVec 8)
  key : List (BitVec 8)
  iv : List (BitVec 8)
  A : List (BitVec 8)
  ct : Option (List (BitVec 8))
  io : Option Bool
  x : List (BitVec 8)
  o : List (BitVec 8)
  R : SepProp

namespace Env

variable (E : Env)

def c : BitVec 64 := E.s0.regs.regs 0#5
def inp : BitVec 64 := E.s0.regs.regs 1#5
def out : BitVec 64 := E.s0.regs.regs 2#5
def stream : BitVec 64 := E.s0.regs.regs 4#5
/-- The stack pointer inside the function. -/
def T : BitVec 64 := E.s0.sp - BitVec.ofNat 64 112
def C : List (BitVec 8) := E.ct.getD []
def y : List (BitVec 8) := ctrBytes E.key E.iv E.C.length E.x
def J : BitVec 128 := preCounter E.key E.iv
def H : BitVec 128 := hashKey E.key
/-- The counter register after `a` increments of `J_0`. -/
def ctr (a : Nat) : BitVec 64 := ((incN a E.J).extractLsb' 0 32).zeroExtend 64
def P : Program := AesGcmFw.P E.pl E.ex

end Env

structure Env.Ok (E : Env) : Prop where
  env : EnvOk E.pl E.ex
  run : E.s0.status = .Running
  ks : KeySchedOk E.key E.ks
  ol : E.o.length = E.x.length
  lim : E.C.length + E.x.length ≤ 2 ^ 36 - 32
  stream : E.stream = opensslDebianAesGcmLib.fnAddr E.pl "aes_v8_ctr32_encrypt_blocks" ∨
    E.stream = opensslDebianAesGcmLib.fnAddr E.pl "aes_v8_ctr32_encrypt_blocks_unroll12_eor3"
  al : E.T &&& 0b1111#64 = 0#64

theorem Env.Ok.yl {E : Env} (h : E.Ok) : E.y.length = E.x.length := ctrBytes_len h.ks _ _ _

theorem Env.Ok.xl {E : Env} (h : E.Ok) : E.x.length < 2 ^ 36 := by
  have := h.lim; omega

/-! ## The fields of the context that the function leaves alone -/

structure Fixed (E : Env) (cb : List (BitVec 8)) : Prop where
  len : cb.length = 448
  ek0 : sl cb 32 16 = Fips197.encrypt E.key (bytesOfBlock E.J)
  alen : uAt 8 cb 48 = E.A.length
  clen : uAt 8 cb 56 = E.C.length + E.x.length
  ht : sl cb 96 192 = htable E.H
  ghash : uAt 8 cb 360 = (opensslDebianAesGcmLib.fnAddr E.pl "gcm_ghash_v8").toNat
  gmult : uAt 8 cb 368 = (opensslDebianAesGcmLib.fnAddr E.pl "gcm_gmult_v8").toNat
  block : uAt 8 cb 384 = (opensslDebianAesGcmLib.fnAddr E.pl "aes_v8_encrypt").toNat
  key : uAt 8 cb 392 = E.kp.toNat

/-- A store of `new` at `off` misses every fixed field. -/
def Free (off n : Nat) : Prop :=
  off + n ≤ 32 ∨ (64 ≤ off ∧ off + n ≤ 96) ∨ (376 ≤ off ∧ off + n ≤ 384) ∨ (400 ≤ off ∧ off + n ≤ 448)

theorem Fixed.splice {E : Env} {cb : List (BitVec 8)} (h : Fixed E cb) (new : List (BitVec 8))
    (off : Nat) (hf : Free off new.length) : Fixed E (AesGcmFw.splice cb off new) := by
  have hl : off + new.length ≤ cb.length := by rw [h.len]; unfold Free at hf; omega
  unfold Free at hf
  have s : ∀ a n, (a + n ≤ off ∨ off + new.length ≤ a) →
      sl (AesGcmFw.splice cb off new) a n = sl cb a n :=
    fun a n hd => sl_splice_ne _ _ _ _ _ hl hd
  have u : ∀ n a, (a + n ≤ off ∨ off + new.length ≤ a) →
      uAt n (AesGcmFw.splice cb off new) a = uAt n cb a :=
    fun n a hd => uAt_splice_ne n _ _ _ _ hl hd
  refine ⟨by rw [splice_length _ _ _ hl, h.len], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s 32 16 (by omega)]; exact h.ek0
  · rw [u 8 48 (by omega)]; exact h.alen
  · rw [u 8 56 (by omega)]; exact h.clen
  · rw [s 96 192 (by omega)]; exact h.ht
  · rw [u 8 360 (by omega)]; exact h.ghash
  · rw [u 8 368 (by omega)]; exact h.gmult
  · rw [u 8 384 (by omega)]; exact h.block
  · rw [u 8 392 (by omega)]; exact h.key

/-! ## The buffers part way through -/

/-- The first `k` bytes of `y`, then the rest of `z`. -/
def mix (y z : List (BitVec 8)) (k : Nat) : List (BitVec 8) := y.take k ++ z.drop k

/-- The buffers after `k` output bytes have been written. -/
def IOAt (io : Option Bool) (inp out : BitVec 64) (x y o : List (BitVec 8)) (k : Nat) : SepProp :=
  match io with
  | none => ⌜inp = out⌝ ∗ (inp ↦ₛ mix y x k)
  | some ro => bytesIn ro inp x ∗ (out ↦ₛ mix y o k)

theorem IOAt_zero (io : Option Bool) (inp out : BitVec 64) (x y o : List (BitVec 8)) :
    IOAt io inp out x y o 0 = ioPre io inp out x o := by
  cases io <;> simp [IOAt, ioPre, mix]

theorem IOAt_full (io : Option Bool) (inp out : BitVec 64) (x y o : List (BitVec 8))
    (hy : y.length = x.length) (ho : o.length = x.length) {m : Memory} {F : SepProp}
    (h : m ⊨ IOAt io inp out x y o x.length ∗ F) : m ⊨ ioPost io inp out x y ∗ F := by
  have e : ∀ z : List (BitVec 8), z.length = x.length → mix y z x.length = y := by
    intro z hz
    simp [mix, ← hy, List.drop_eq_nil_of_le (show z.length ≤ y.length by omega)]
  cases io with
  | none =>
    simp only [IOAt, e x rfl] at h
    rw [sepConj_assoc, sat_pure_sep] at h
    exact h.2
  | some ro =>
    simp only [IOAt, e o ho] at h
    exact h

theorem bytesIn_append (ro : Bool) (a : BitVec 64) (u w : List (BitVec 8)) :
    bytesIn ro a (u ++ w) = bytesIn ro a u ∗ bytesIn ro (a + BitVec.ofNat 64 u.length) w := by
  cases ro
  · exact pointsToBytes_append a u w
  · exact pointsToBytesRO_append a u w

theorem split3 (ro : Bool) (a : BitVec 64) (l : List (BitVec 8)) (k n : Nat)
    (h : k + n ≤ l.length) :
    bytesIn ro a l = bytesIn ro a (l.take k) ∗ bytesIn ro (a + BitVec.ofNat 64 k) (sl l k n) ∗
      bytesIn ro (a + BitVec.ofNat 64 (k + n)) (l.drop (k + n)) := by
  have e : l = l.take k ++ (sl l k n ++ l.drop (k + n)) := by
    unfold sl
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  have l1 : (l.take k).length = k := by simp; omega
  have l2 : (sl l k n).length = n := sl_length _ _ _ h
  conv => lhs; rw [e]
  rw [bytesIn_append, bytesIn_append, l1, l2, add_add_ofNat]

theorem pure_congr {φ : Prop} {P Q : SepProp} (h : φ → P = Q) : (⌜φ⌝ ∗ P) = (⌜φ⌝ ∗ Q) := by
  by_cases c : φ
  · rw [h c]
  · ext hp
    exact ⟨fun hh => (c (pure_sepConj_holds.mp hh).1).elim,
      fun hh => (c (pure_sepConj_holds.mp hh).1).elim⟩

theorem pure_dup {φ ψ : Prop} {P : SepProp} (h : φ → ψ) : (⌜ψ⌝ ∗ ⌜φ⌝ ∗ P) = (⌜φ⌝ ∗ P) := by
  have e : (⌜ψ⌝ ∗ ⌜φ⌝ ∗ P) = (⌜φ⌝ ∗ ⌜ψ⌝ ∗ P) := by ac_rfl
  rw [e]
  exact pure_congr fun c => pure_sepConj_eq ψ (h c) P

section io
variable {io : Option Bool} {inp out : BitVec 64} {x y o : List (BitVec 8)}
  (hy : y.length = x.length) {k n : Nat} (hk : k + n ≤ x.length)
include hy hk

theorem mix_old (z : List (BitVec 8)) (hz : z.length = x.length) (a : BitVec 64) :
    (a ↦ₛ mix y z k) = (a ↦ₛ y.take k) ∗ ((a + BitVec.ofNat 64 k) ↦ₛ sl z k n) ∗
      ((a + BitVec.ofNat 64 (k + n)) ↦ₛ z.drop (k + n)) := by
  have l1 : (y.take k).length = k := by simp; omega
  have l2 : (sl z k n).length = n := sl_length _ _ _ (by omega)
  have e : mix y z k = y.take k ++ (sl z k n ++ z.drop (k + n)) := by
    unfold mix sl; rw [← List.drop_drop, List.take_append_drop]
  rw [e, pointsToBytes_append, pointsToBytes_append, l1, l2, add_add_ofNat]

theorem mix_new (z : List (BitVec 8)) (a : BitVec 64) :
    (a ↦ₛ mix y z (k + n)) = (a ↦ₛ y.take k) ∗ ((a + BitVec.ofNat 64 k) ↦ₛ sl y k n) ∗
      ((a + BitVec.ofNat 64 (k + n)) ↦ₛ z.drop (k + n)) := by
  have l1 : (y.take k).length = k := by simp; omega
  have l2 : (sl y k n).length = n := sl_length _ _ _ (by omega)
  have e : mix y z (k + n) = y.take k ++ (sl y k n ++ z.drop (k + n)) := by
    unfold mix sl; rw [List.take_add, List.append_assoc]
  rw [e, pointsToBytes_append, pointsToBytes_append, l1, l2, add_add_ofNat]

/-- The next `n` bytes, as the buffers of a callee in the same mode: handing them back unchanged
leaves `k` bytes written, handing back the `ioPost` with the output gives `k + n`. -/
theorem io_seg (ho : o.length = x.length) : ∃ buf : List (BitVec 8), buf.length = n ∧ ∃ G : SepProp,
    IOAt io inp out x y o k =
      ioPre io (inp + BitVec.ofNat 64 k) (out + BitVec.ofNat 64 k) (sl x k n) buf ∗ G ∧
    IOAt io inp out x y o (k + n) =
      ioPost io (inp + BitVec.ofNat 64 k) (out + BitVec.ofNat 64 k) (sl x k n) (sl y k n) ∗ G := by
  cases io with
  | none =>
    refine ⟨sl x k n, sl_length _ _ _ hk, ⌜inp = out⌝ ∗ (inp ↦ₛ y.take k) ∗
      ((inp + BitVec.ofNat 64 (k + n)) ↦ₛ x.drop (k + n)), ?_, ?_⟩
    · simp only [IOAt, ioPre]
      rw [mix_old hy hk x rfl]
      have e : (⌜inp + BitVec.ofNat 64 k = out + BitVec.ofNat 64 k⌝ ∗
          ((inp + BitVec.ofNat 64 k) ↦ₛ sl x k n)) ∗ (⌜inp = out⌝ ∗ (inp ↦ₛ y.take k) ∗
          ((inp + BitVec.ofNat 64 (k + n)) ↦ₛ x.drop (k + n))) =
          ⌜inp + BitVec.ofNat 64 k = out + BitVec.ofNat 64 k⌝ ∗ ⌜inp = out⌝ ∗
            ((inp ↦ₛ y.take k) ∗ ((inp + BitVec.ofNat 64 k) ↦ₛ sl x k n) ∗
              ((inp + BitVec.ofNat 64 (k + n)) ↦ₛ x.drop (k + n))) := by ac_rfl
      rw [e, pure_dup (fun h => by rw [h])]
    · simp only [IOAt, ioPost]
      rw [mix_new hy hk x]
      ac_rfl
  | some ro =>
    refine ⟨sl o k n, sl_length _ _ _ (by omega), bytesIn ro inp (x.take k) ∗
      bytesIn ro (inp + BitVec.ofNat 64 (k + n)) (x.drop (k + n)) ∗ (out ↦ₛ y.take k) ∗
      ((out + BitVec.ofNat 64 (k + n)) ↦ₛ o.drop (k + n)), ?_, ?_⟩
    · simp only [IOAt, ioPre]
      rw [split3 ro inp x k n hk, mix_old hy hk o ho]
      ac_rfl
    · simp only [IOAt, ioPost]
      rw [split3 ro inp x k n hk, mix_new hy hk o]
      ac_rfl

end io

/-! ## The memory -/

/-- The saved registers: six pairs at the bottom of the frame. -/
def Saved (T : BitVec 64) (r : BitVec 5 → BitVec 64) : SepProp :=
  (T ↦₆₄ r 29#5) ∗ ((T + 8#64) ↦₆₄ r 30#5) ∗ ((T + 16#64) ↦₆₄ r 19#5) ∗
  ((T + 24#64) ↦₆₄ r 20#5) ∗ ((T + 32#64) ↦₆₄ r 21#5) ∗ ((T + 40#64) ↦₆₄ r 22#5) ∗
  ((T + 48#64) ↦₆₄ r 23#5) ∗ ((T + 56#64) ↦₆₄ r 24#5) ∗ ((T + 64#64) ↦₆₄ r 25#5) ∗
  ((T + 72#64) ↦₆₄ r 26#5) ∗ ((T + 80#64) ↦₆₄ r 27#5) ∗ ((T + 88#64) ↦₆₄ r 28#5)

/-- Everything but the context: the buffers (`k` bytes written), the key, the stack, the data. -/
def Rest0 (E : Env) (S : SepProp) (k : Nat) : SepProp :=
  IOAt E.io E.inp E.out E.x E.y E.o k ∗ bytesIn E.roK E.kp E.ks ∗ Saved E.T E.s0.regs.regs ∗
    S ∗ memRegion (E.s0.sp - BitVec.ofNat 64 304) 192 ∗ E.R

/-- The two free stack words at the top of the frame, as the entry leaves them. -/
def Env.slot (E : Env) : SepProp := memRegion (E.T + 96#64) 16

def Rest (E : Env) (S : SepProp) (k : Nat) : SepProp :=
  opensslDebianAesGcmLib.dataInit E.pl ∗ Rest0 E S k

/-- The memory: the context bytes `cb` and `Rest`. -/
abbrev Mem (E : Env) (S : SepProp) (cb : List (BitVec 8)) (k : Nat) (m : Memory) : Prop :=
  m ⊨ (E.c ↦ₛ cb) ∗ Rest E S k

/-- The registers that hold the arguments, `k` bytes into the call; the input pointer is in `ri`,
the output pointer in `ro`. -/
structure Rg (E : Env) (ri ro : BitVec 5) (k : Nat) (r : BitVec 5 → BitVec 64) : Prop where
  x19 : r 19#5 = E.c
  x20 : r 20#5 = BitVec.ofNat 64 (E.x.length - k)
  xin : r ri = E.inp + BitVec.ofNat 64 k
  xout : r ro = E.out + BitVec.ofNat 64 k
  x25 : r 25#5 = E.stream
  x26 : r 26#5 = E.kp

/-- The callee-saved vector registers are those of entry. -/
def VK (E : Env) (v : BitVec 5 → BitVec 128) : Prop :=
  ∀ k : BitVec 5, 8 ≤ k.toNat → k.toNat < 16 →
    (v k).truncate 64 = (E.s0.vregs.regs k).truncate 64

theorem Ret.vk {E : Env} {p : Program} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {v : BitVec 5 → BitVec 128} {sf : State} (h : Ret p r sp v sf) (hv : VK E v) :
    VK E sf.vregs.regs := fun k h1 h2 => (h.vkept k h1 h2).trans (hv k h1 h2)

/-! ## The context in memory -/

theorem Mem.readable {E : Env} {S : SepProp} {cb : List (BitVec 8)} {k : Nat} {m : Memory} (h : Mem E S cb k m) :
    Readable m E.c cb := readable_of_rw h

theorem Mem.canRead {E : Env} {S : SepProp} {cb : List (BitVec 8)} {k : Nat} {m : Memory} (h : Mem E S cb k m)
    (off n : Nat) (hn : off + n ≤ cb.length) : m.canRead (E.c + BitVec.ofNat 64 off) n = true :=
  canRead_slice h.readable off n hn

theorem Mem.w8 {E : Env} {S : SepProp} {cb : List (BitVec 8)} {k : Nat} {m : Memory} (h : Mem E S cb k m)
    (off : Nat) (ho : off < cb.length) (b : BitVec 8) :
    m.canWrite (E.c + BitVec.ofNat 64 off) 1 = true ∧
      Mem E S (AesGcmFw.splice cb off [b]) k (m.write8 (E.c + BitVec.ofNat 64 off) b) := by
  have s := AesGcm128.A.sat_write8 h off ho b
  refine ⟨s.1, ?_⟩
  have e : AesGcmFw.splice cb off [b] = cb.set off b := by
    unfold AesGcmFw.splice
    rw [List.set_eq_take_append_cons_drop, if_pos ho]
    simp
  show _ ⊨ _
  rw [e]; exact s.2

theorem Mem.w32 {E : Env} {S : SepProp} {cb : List (BitVec 8)} {k : Nat} {m : Memory} (h : Mem E S cb k m)
    (off : Nat) (ho : off + 4 ≤ cb.length) (w : BitVec 32) :
    m.canWrite (E.c + BitVec.ofNat 64 off) 4 = true ∧
      Mem E S (AesGcmFw.splice cb off (leBytes 4 w)) k (m.write32 (E.c + BitVec.ofNat 64 off) w) :=
  AesGcm128.A.sat_write32 h off ho w

theorem Mem.w64 {E : Env} {S : SepProp} {cb : List (BitVec 8)} {k : Nat} {m : Memory} (h : Mem E S cb k m)
    (off : Nat) (ho : off + 8 ≤ cb.length) (w : BitVec 64) :
    m.canWrite (E.c + BitVec.ofNat 64 off) 8 = true ∧
      Mem E S (AesGcmFw.splice cb off (leBytes 8 w)) k (m.write64 (E.c + BitVec.ofNat 64 off) w) := by
  have s := sat_write64' h off ho w
  rw [← unpack64_eq_leBytes]
  exact s

theorem Mem.slot {E : Env} {S S' : SepProp} {cb : List (BitVec 8)} {k : Nat} {m : Memory}
    (h : Mem E S cb k m) (hs : S ⊢ S') : Mem E S' cb k m := by
  have h1 : m ⊨ S ∗ ((E.c ↦ₛ cb) ∗ opensslDebianAesGcmLib.dataInit E.pl ∗
      IOAt E.io E.inp E.out E.x E.y E.o k ∗ bytesIn E.roK E.kp E.ks ∗ Saved E.T E.s0.regs.regs ∗
      memRegion (E.s0.sp - BitVec.ofNat 64 304) 192 ∗ E.R) :=
    Satisfies.of_eq h (by unfold Rest Rest0; ac_rfl)
  exact Satisfies.of_eq (sat_sep_mono h1 hs) (by unfold Rest Rest0; ac_rfl)

/-! ## Values of fields -/

theorem uAt4_leBytes (w : BitVec 32) : uAt 4 (leBytes 4 w) 0 = w.toNat := by
  have hlt := w.isLt
  simp only [uAt, leBytes, List.range, List.range.loop, List.foldr_cons, List.foldr_nil,
    List.map_cons, List.map_nil, Nat.zero_add, List.getD_cons_zero, List.getD_cons_succ,
    BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow, Nat.reduceMul, Nat.reducePow]
  omega

theorem uAt_splice_same32 (bs : List (BitVec 8)) (off : Nat) (h : off + 4 ≤ bs.length)
    (w : BitVec 32) : uAt 4 (AesGcmFw.splice bs off (leBytes 4 w)) off = w.toNat := by
  rw [← AesGcm128.B.uAt_sl 4 _ off 4 (Nat.le_refl _),
    sl_splice_same _ _ _ _ (by rw [leBytes_length]; exact h) (leBytes_length _ _), uAt4_leBytes]

/-- `REV` on a 32-bit register. -/
def brev32 (w : BitVec 32) : BitVec 32 :=
  (rev32_64 (w.zeroExtend 64)).truncate 32

theorem leBytes_brev32 (w : BitVec 32) :
    leBytes 4 (brev32 w) = [w.extractLsb' 24 8, w.extractLsb' 16 8, w.extractLsb' 8 8,
      w.extractLsb' 0 8] := by
  simp only [leBytes, List.range, List.range.loop, List.map_cons, List.map_nil, List.cons.injEq,
    and_true, brev32, rev32_64]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
      BitVec.getLsbD_append, BitVec.zeroExtend_eq_setWidth]
    interval_cases i <;> simp

/-- Storing the byte-reversed counter register into `Yi` gives the next counter block. -/
theorem yi_store (cb : List (BitVec 8)) (a b : Nat) (J : BitVec 128) (hl : 16 ≤ cb.length)
    (h : sl cb 0 16 = bytesOfBlock (incN a J)) :
    sl (AesGcmFw.splice cb 12 (leBytes 4 (brev32 ((incN b J).extractLsb' 0 32)))) 0 16 =
      bytesOfBlock (incN b J) := by
  have e : sl (AesGcmFw.splice cb 12 (leBytes 4 (brev32 ((incN b J).extractLsb' 0 32)))) 0 16 =
      (sl cb 0 16).take 12 ++ leBytes 4 (brev32 ((incN b J).extractLsb' 0 32)) := by
    have l1 : (cb.take 12).length = 12 := by simp; omega
    simp only [sl, List.drop_zero, AesGcmFw.splice, List.take_take, leBytes_length]
    rw [List.take_append_of_le_length (by simp [l1, leBytes_length]),
      List.take_of_length_le (by simp [l1, leBytes_length]), show min 12 16 = 12 by omega]
  rw [e, h, leBytes_brev32, splice_counter]

/-- Loading the last word of `Yi` and byte-reversing it gives the counter register. -/
theorem yi_load {m : Memory} {a : BitVec 64} {cb : List (BitVec 8)} (hr : Readable m a cb)
    (hl : 16 ≤ cb.length) (n : Nat) (J : BitVec 128)
    (h : sl cb 0 16 = bytesOfBlock (incN n J)) :
    brev32 (m.read32 (a + BitVec.ofNat 64 12)) = (incN n J).extractLsb' 0 32 := by
  have e : leBytes 4 (m.read32 (a + BitVec.ofNat 64 12)) =
      leBytes 4 (brev32 ((incN n J).extractLsb' 0 32)) := by
    have hb : leBytes 4 (brev32 ((incN n J).extractLsb' 0 32)) = sl cb 12 4 := by
      rw [leBytes_brev32]
      have : sl cb 12 4 = sl (sl cb 0 16) 12 4 := (AesGcm128.B.sl_sl cb 0 16 12 4 (by omega)).symm
      rw [this, h]
      have l : ∀ k, k + 8 ≤ 32 → ((incN n J).extractLsb' 0 32).extractLsb' k 8 =
          (incN n J).extractLsb' k 8 := by
        intro k hk
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [BitVec.getLsbD_extractLsb', hi, show k + i < 32 by omega]
      rw [l 24 (by omega), l 16 (by omega), l 8 (by omega), l 0 (by omega)]
      rfl
    rw [hb]
    apply List.ext_getElem
    · rw [leBytes_length, sl_length _ _ _ (by omega)]
    · intro j h1 h2
      rw [leBytes_length] at h1
      rw [leBytes_getElem, read32_of hr 12 (by omega) j h1]
      simp [sl]
  have e2 : m.read32 (a + BitVec.ofNat 64 12) = brev32 ((incN n J).extractLsb' 0 32) := by
    apply BitVec.eq_of_toNat_eq
    have := congrArg (fun l => uAt 4 l 0) e
    simpa only [uAt4_leBytes] using this
  rw [e2]
  generalize (incN n J).extractLsb' 0 32 = w
  unfold brev32 rev32_64
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.zeroExtend_eq_setWidth,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  interval_cases i <;> simp

theorem ctr_trunc (E : Env) (a : Nat) : (E.ctr a).truncate 32 = (incN a E.J).extractLsb' 0 32 := by
  unfold Env.ctr
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi, show i < 64 by omega]

theorem ctr_add (E : Env) (a n : Nat) :
    ((E.ctr a).truncate 32 + BitVec.ofNat 32 n).zeroExtend 64 = E.ctr (n + a) := by
  rw [ctr_trunc]
  unfold Env.ctr
  rw [← incN_add n a, incN_lo n]

/-! ## Calls -/

theorem sym_ctr1 : lookup "aes_v8_ctr32_encrypt_blocks" opensslDebianAesGcmText.symbols =
    some 7872 := by decide +kernel
theorem sym_ctr2 : lookup "aes_v8_ctr32_encrypt_blocks_unroll12_eor3"
    opensslDebianAesGcmText.symbols = some 5248 := by decide +kernel

section calls
variable {E : Env} (hE : E.Ok) {sb : State} {tgt : BitVec 64}
  {r : BitVec 5 → BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
  {Q : State → Prop} {cb : List (BitVec 8)} {k : Nat} {S : SepProp}
include hE

/-- `gcm_gmult_v8(ctx + 64, ctx + 96)`. -/
theorem c_gmult (hfix : Fixed E cb)
    (htgt : tgt = opensslDebianAesGcmLib.fnAddr E.pl "gcm_gmult_v8")
    (h0 : r 0#5 = E.c + 64#64) (h1 : r 1#5 = E.c + 96#64) (hrun : sb.status = .Running)
    (hCL : E.P.CodeLoaded m) (hm : Mem E S cb k m)
    (hc : ∀ sf : State, Ret E.P r E.T v sf →
      Mem E S (AesGcmFw.splice cb 64 (bytesOfBlock (Sp80038D.mul (blockOfBytes (sl cb 64 16)) E.H)))
        k sf.mem → Reach E.P sf Q) :
    Reach E.P (mkS sb tgt r E.T ps m v) Q :=
  AesGcm128.B.call_gmult (F := Rest0 E S k) hE.env htgt h0 h1 hrun hE.al hCL hfix.len hfix.ht hm hc

/-- `gcm_ghash_v8(ctx + 64, ctx + 96, ctx + 400, n)`. -/
theorem c_ghashXn (hfix : Fixed E cb) (n : Nat) (hn : 16 ≤ n) (hn2 : n ≤ 48) (hn3 : n % 16 = 0)
    (htgt : tgt = opensslDebianAesGcmLib.fnAddr E.pl "gcm_ghash_v8")
    (h0 : r 0#5 = E.c + 64#64) (h1 : r 1#5 = E.c + 96#64) (h2 : r 2#5 = E.c + 400#64)
    (h3 : (r 3#5).toNat = n) (hrun : sb.status = .Running)
    (hCL : E.P.CodeLoaded m) (hm : Mem E S cb k m)
    (hc : ∀ sf : State, Ret E.P r E.T v sf →
      Mem E S (AesGcmFw.splice cb 64 (ghashFrom E.H (sl cb 64 16) (sl cb 400 n))) k sf.mem →
        Reach E.P sf Q) :
    Reach E.P (mkS sb tgt r E.T ps m v) Q :=
  AesGcm128.B.call_ghash (F := Rest0 E S k) hE.env n hn hn2 hn3 htgt h0 h1 h2 h3 hrun hE.al hCL
    hfix.len hfix.ht hm hc

omit hE in
/-- The bytes `bs` at `q` can be borrowed (to be read) from the buffers. -/
def Lend (E : Env) (S : SepProp) (k : Nat) (q : BitVec 64) (bs : List (BitVec 8)) : Prop :=
  ∃ ro : Bool, ∃ G : SepProp,
    Rest E S k = bytesIn ro q bs ∗ opensslDebianAesGcmLib.dataInit E.pl ∗ G

/-- The output bytes `[k, k + n)`, after they are written. -/
theorem lend_out {n : Nat} (hk : k + n ≤ E.x.length) :
    Lend E S (k + n) (E.out + BitVec.ofNat 64 k) (sl E.y k n) := by
  have key : ∃ G : SepProp, IOAt E.io E.inp E.out E.x E.y E.o (k + n) =
      ((E.out + BitVec.ofNat 64 k) ↦ₛ sl E.y k n) ∗ G := by
    cases E.io with
    | none =>
      refine ⟨⌜E.inp = E.out⌝ ∗ (E.inp ↦ₛ E.y.take k) ∗
        ((E.inp + BitVec.ofNat 64 (k + n)) ↦ₛ E.x.drop (k + n)), ?_⟩
      simp only [IOAt]
      have e : (⌜E.inp = E.out⌝ ∗ (E.inp ↦ₛ mix E.y E.x (k + n))) =
          ⌜E.inp = E.out⌝ ∗ ((E.inp ↦ₛ E.y.take k) ∗ ((E.out + BitVec.ofNat 64 k) ↦ₛ sl E.y k n) ∗
            ((E.inp + BitVec.ofNat 64 (k + n)) ↦ₛ E.x.drop (k + n))) :=
        pure_congr fun h => by rw [mix_new hE.yl hk E.x, h]
      rw [e]; ac_rfl
    | some ro =>
      refine ⟨bytesIn ro E.inp E.x ∗ (E.out ↦ₛ E.y.take k) ∗
        ((E.out + BitVec.ofNat 64 (k + n)) ↦ₛ E.o.drop (k + n)), ?_⟩
      simp only [IOAt]
      rw [mix_new hE.yl hk E.o]
      ac_rfl
  obtain ⟨G, e1⟩ := key
  refine ⟨false, G ∗ bytesIn E.roK E.kp E.ks ∗ Saved E.T E.s0.regs.regs ∗
    S ∗ memRegion (E.s0.sp - BitVec.ofNat 64 304) 192 ∗ E.R, ?_⟩
  unfold Rest Rest0
  rw [e1]
  simp only [bytesIn, Bool.false_eq_true, if_false]
  ac_rfl

theorem c_ghash (hfix : Fixed E cb) (q : BitVec 64) (bs : List (BitVec 8))
    (hn : 16 ≤ bs.length) (hn3 : bs.length % 16 = 0)
    (htgt : tgt = opensslDebianAesGcmLib.fnAddr E.pl "gcm_ghash_v8")
    (h0 : r 0#5 = E.c + 64#64) (h1 : r 1#5 = E.c + 96#64) (h2 : r 2#5 = q)
    (h3 : (r 3#5).toNat = bs.length) (hrun : sb.status = .Running)
    (hCL : E.P.CodeLoaded m) (hl : Lend E S k q bs) (hm : Mem E S cb k m)
    (hc : ∀ sf : State, Ret E.P r E.T v sf →
      Mem E S (AesGcmFw.splice cb 64 (ghashFrom E.H (sl cb 64 16) bs)) k sf.mem →
        Reach E.P sf Q) :
    Reach E.P (mkS sb tgt r E.T ps m v) Q := by
  obtain ⟨ro, G, hl⟩ := hl
  unfold Mem at hm
  rw [hl] at hm
  have hcb := hfix.len
  obtain ⟨G2, e1, e2⟩ := carve2 E.c cb 64 16 96 192 (by omega) (by omega)
  have hxl : (sl cb 64 16).length = 16 := sl_length _ _ _ (by omega)
  refine call_internal (false, ro, E.H, sl cb 64 16, bs) publicOk_gcm_ghash_v8.2 hE.env
    (off := 0x3820) (by decide +kernel) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ => rfl) (htgt.trans (AesGcm128.B.fn_ghash E.pl)) (G2 ∗ G) hrun hE.al hCL ?_ ?_
  · have e0 : (mkS sb tgt r E.T ps m v).readReg64 .x0 = E.c + 64#64 := h0
    have e1' : (mkS sb tgt r E.T ps m v).readReg64 .x1 = E.c + 96#64 := h1
    have e2' : (mkS sb tgt r E.T ps m v).readReg64 .x2 = q := h2
    have e3' : (mkS sb tgt r E.T ps m v).readReg64 .x3 = r 3#5 := rfl
    simp only [ghashSpec, e0, e1', e2', e3', sepConj_assoc]
    rw [sat_pure_sep]
    refine ⟨⟨hxl, h3, hn, hn3⟩, ?_⟩
    rw [e1, hfix.ht] at hm
    exact Satisfies.of_eq hm (by simp only [bytesIn, Bool.false_eq_true, if_false]; ac_rfl)
  · intro sf hret hpost
    refine hc sf hret ?_
    show _ ⊨ _
    rw [hl]
    have e0 : (mkS sb tgt r E.T ps m v).readReg64 .x0 = E.c + 64#64 := h0
    have e1' : (mkS sb tgt r E.T ps m v).readReg64 .x1 = E.c + 96#64 := h1
    have e2' : (mkS sb tgt r E.T ps m v).readReg64 .x2 = q := h2
    simp only [ghashSpec, e0, e1', e2', sepConj_assoc] at hpost
    rw [e2 _ (ghashFrom_length _ _ _), hfix.ht]
    exact Satisfies.of_eq hpost (by simp only [bytesIn, Bool.false_eq_true, if_false]; ac_rfl)

/-- `(ctx->block)(ctx->Yi, ctx->EKi, key)`. -/
theorem c_encrypt (hfix : Fixed E cb)
    (htgt : tgt = opensslDebianAesGcmLib.fnAddr E.pl "aes_v8_encrypt")
    (h0 : r 0#5 = E.c) (h1 : r 1#5 = E.c + 16#64) (h2 : r 2#5 = E.kp) (hrun : sb.status = .Running)
    (hCL : E.P.CodeLoaded m) (hm : Mem E S cb k m)
    (hc : ∀ sf : State, Ret E.P r E.T v sf →
      Mem E S (AesGcmFw.splice cb 16 (Fips197.encrypt E.key (sl cb 0 16))) k sf.mem →
        Reach E.P sf Q) :
    Reach E.P (mkS sb tgt r E.T ps m v) Q := by
  have hcb := hfix.len
  have hxl : (sl cb 0 16).length = 16 := sl_length _ _ _ (by omega)
  have hol : (sl cb 16 16).length = 16 := sl_length _ _ _ (by omega)
  have ec : E.c + BitVec.ofNat 64 0 = E.c := BitVec.add_zero _
  obtain ⟨G, e1, e2⟩ := carve2 E.c cb 16 16 32 0 (by omega) (by omega)
  have split : ∀ z : List (BitVec 8), z.length = 16 →
      (E.c ↦ₛ AesGcmFw.splice cb 16 z) = (E.c ↦ₛ sl cb 0 16) ∗
        ((E.c + BitVec.ofNat 64 16) ↦ₛ z) ∗ ((E.c + BitVec.ofNat 64 32) ↦ₛ cb.drop 32) := by
    intro z hz
    have e : AesGcmFw.splice cb 16 z = sl cb 0 16 ++ (z ++ cb.drop 32) := by
      unfold AesGcmFw.splice sl
      rw [List.drop_zero, hz, List.append_assoc]
    rw [e, pointsToBytes_append, pointsToBytes_append, hxl, hz, add_add_ofNat]
  have self : AesGcmFw.splice cb 16 (sl cb 16 16) = cb := by
    unfold AesGcmFw.splice
    rw [hol]
    unfold sl
    rw [List.append_assoc, show 16 + 16 = 16 + 16 from rfl, ← List.drop_drop,
      List.take_append_drop, List.take_append_drop]
  refine call_internal (some false, E.roK, E.key, E.ks, sl cb 0 16, sl cb 16 16)
    publicOk_aes_v8_encrypt.2 hE.env (off := 0x2a0) (by decide +kernel) (fun _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ => rfl) (htgt.trans (AesGcm128.B.fn_encrypt E.pl))
    (((E.c + BitVec.ofNat 64 32) ↦ₛ cb.drop 32) ∗ IOAt E.io E.inp E.out E.x E.y E.o k ∗
      Saved E.T E.s0.regs.regs ∗ S ∗
      memRegion (E.s0.sp - BitVec.ofNat 64 304) 192 ∗ E.R) hrun hE.al hCL ?_ ?_
  · have e0 : (mkS sb tgt r E.T ps m v).readReg64 .x0 = E.c := h0
    have e1' : (mkS sb tgt r E.T ps m v).readReg64 .x1 = E.c + 16#64 := h1
    have e2' : (mkS sb tgt r E.T ps m v).readReg64 .x2 = E.kp := h2
    simp only [encryptSpec, e0, e1', e2', ioPre, sepConj_assoc]
    rw [sat_pure_sep]
    refine ⟨⟨hE.ks, hxl, hol⟩, ?_⟩
    have hm' := hm
    unfold Mem at hm'
    rw [← self, split _ hol] at hm'
    exact Satisfies.of_eq hm' (by
      unfold Rest Rest0
      simp only [bytesIn, Bool.false_eq_true, if_false,
        show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl]
      ac_rfl)
  · intro sf hret hpost
    refine hc sf hret ?_
    have e0 : (mkS sb tgt r E.T ps m v).readReg64 .x0 = E.c := h0
    have e1' : (mkS sb tgt r E.T ps m v).readReg64 .x1 = E.c + 16#64 := h1
    have e2' : (mkS sb tgt r E.T ps m v).readReg64 .x2 = E.kp := h2
    simp only [encryptSpec, e0, e1', e2', ioPost, sepConj_assoc] at hpost
    show _ ⊨ _
    rw [split _ (encrypt_length _ _ _ hE.ks)]
    exact Satisfies.of_eq hpost (by
      unfold Rest Rest0
      simp only [bytesIn, Bool.false_eq_true, if_false,
        show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl]
      ac_rfl)

/-- `(*stream)(in + k, out + k, nb, key, ctx->Yi)`. -/
theorem c_ctr32 (hfix : Fixed E cb) (nb : Nat) (hnb : 1 ≤ nb) (hk : k + 16 * nb ≤ E.x.length)
    (hal16 : (E.C.length + k) % 16 = 0)
    (hyi : sl cb 0 16 = bytesOfBlock (incN (1 + (E.C.length + k) / 16) E.J))
    (htgt : tgt = E.stream)
    (h0 : r 0#5 = E.inp + BitVec.ofNat 64 k) (h1 : r 1#5 = E.out + BitVec.ofNat 64 k)
    (h2 : (r 2#5).toNat = nb) (h3 : r 3#5 = E.kp) (h4 : r 4#5 = E.c)
    (hrun : sb.status = .Running) (hCL : E.P.CodeLoaded m) (hm : Mem E S cb k m)
    (hc : ∀ sf : State, Ret E.P r E.T v sf → Mem E S cb (k + 16 * nb) sf.mem → Reach E.P sf Q) :
    Reach E.P (mkS sb tgt r E.T ps m v) Q := by
  have hcb := hfix.len
  have hxl : (sl cb 0 16).length = 16 := sl_length _ _ _ (by omega)
  have hsl : (sl E.x k (16 * nb)).length = 16 * nb := sl_length _ _ _ hk
  have hctr : gctr E.key (blockOfBytes (sl cb 0 16)) (sl E.x k (16 * nb)) =
      sl E.y k (16 * nb) := by
    rw [hyi, AesGcm128.blockOfBytes_bytesOfBlock,
      show 1 + (E.C.length + k) / 16 = (E.C.length + k) / 16 + 1 by omega]
    unfold Env.J Env.y sl
    rw [ctrBytes_gctr hE.ks E.iv (E.C.length + k) _ hal16,
      ctrBytes_slice hE.ks E.iv E.C.length E.x k (16 * nb) hk]
  obtain ⟨buf, hbl, G, e1, e2⟩ := io_seg (io := E.io) (inp := E.inp) (out := E.out) hE.yl hk hE.ol
  have cs : (E.c ↦ₛ cb) = (E.c ↦ₛ sl cb 0 16) ∗ ((E.c + BitVec.ofNat 64 16) ↦ₛ cb.drop 16) := by
    unfold sl; rw [List.drop_zero]; exact pointsToBytes_split _ _ 16 (by omega)
  have main : ∀ (frame : Nat) (_ : frame ≤ 192) (name : String) (off : Nat),
      lookup name opensslDebianAesGcmText.symbols = some off →
      tgt = E.pl.base + BitVec.ofNat 64 off →
      internalOk name (fun _ => ctr32Spec frame) →
      Reach E.P (mkS sb tgt r E.T ps m v) Q := by
    intro frame hfr name off hsym htg hI
    have eT : E.s0.sp - BitVec.ofNat 64 304 + BitVec.ofNat 64 (192 - frame) =
        E.T - BitVec.ofNat 64 frame := by
      unfold Env.T
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := E.s0.sp.isLt
      omega
    have stk : memRegion (E.s0.sp - BitVec.ofNat 64 304) 192 ⊢
        memRegion (E.s0.sp - BitVec.ofNat 64 304) (192 - frame) ∗
        memRegion (E.T - BitVec.ofNat 64 frame) frame := by
      have := memRegion_split (E.s0.sp - BitVec.ofNat 64 304) (192 - frame) frame (by omega)
      rwa [show 192 - frame + frame = 192 by omega, eT] at this
    have stk' : memRegion (E.s0.sp - BitVec.ofNat 64 304) (192 - frame) ∗
        memRegion (E.T - BitVec.ofNat 64 frame) frame ⊢
        memRegion (E.s0.sp - BitVec.ofNat 64 304) 192 := by
      have := memRegion_merge (E.s0.sp - BitVec.ofNat 64 304) _ (192 - frame) frame eT.symm
        (by omega) (by omega)
      rwa [show 192 - frame + frame = 192 by omega] at this
    have hm' : m ⊨ memRegion (E.s0.sp - BitVec.ofNat 64 304) 192 ∗
        (ioPre E.io (E.inp + BitVec.ofNat 64 k) (E.out + BitVec.ofNat 64 k) (sl E.x k (16 * nb))
          buf ∗ bytesIn E.roK E.kp E.ks ∗ (E.c ↦ₛ sl cb 0 16) ∗
          opensslDebianAesGcmLib.dataInit E.pl ∗ G ∗
          ((E.c + BitVec.ofNat 64 16) ↦ₛ cb.drop 16) ∗ Saved E.T E.s0.regs.regs ∗
          S ∗ E.R) := by
      unfold Mem Rest Rest0 at hm
      rw [e1, cs] at hm
      exact Satisfies.of_eq hm (by ac_rfl)
    have hpre := sat_sep_mono hm' stk
    refine call_internal (E.io, E.roK, false, E.key, E.ks, sl E.x k (16 * nb), buf, sl cb 0 16)
      hI hE.env (off := off) hsym (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ _ => rfl) htg (memRegion (E.s0.sp - BitVec.ofNat 64 304) (192 - frame) ∗ G ∗
        ((E.c + BitVec.ofNat 64 16) ↦ₛ cb.drop 16) ∗ Saved E.T E.s0.regs.regs ∗
        S ∗ E.R) hrun hE.al hCL ?_ ?_
    · have a0 : (mkS sb tgt r E.T ps m v).readReg64 .x0 = E.inp + BitVec.ofNat 64 k := h0
      have a1 : (mkS sb tgt r E.T ps m v).readReg64 .x1 = E.out + BitVec.ofNat 64 k := h1
      have a2 : (mkS sb tgt r E.T ps m v).readReg64 .x2 = r 2#5 := rfl
      have a3 : (mkS sb tgt r E.T ps m v).readReg64 .x3 = E.kp := h3
      have a4 : (mkS sb tgt r E.T ps m v).readReg64 .x4 = E.c := h4
      have asp : (mkS sb tgt r E.T ps m v).sp = E.T := rfl
      simp only [ctr32Spec, a0, a1, a2, a3, a4, stackFrame, asp, sepConj_assoc]
      rw [sat_pure_sep]
      refine ⟨⟨hE.ks, by omega, by rw [hsl, h2], by have := hE.xl; omega,
        by rw [hbl, hsl], hxl⟩, ?_⟩
      exact Satisfies.of_eq hpre (by
        simp only [bytesIn, Bool.false_eq_true, if_false]; ac_rfl)
    · intro sf hret hpost
      refine hc sf hret ?_
      have a0 : (mkS sb tgt r E.T ps m v).readReg64 .x0 = E.inp + BitVec.ofNat 64 k := h0
      have a1 : (mkS sb tgt r E.T ps m v).readReg64 .x1 = E.out + BitVec.ofNat 64 k := h1
      have a3 : (mkS sb tgt r E.T ps m v).readReg64 .x3 = E.kp := h3
      have a4 : (mkS sb tgt r E.T ps m v).readReg64 .x4 = E.c := h4
      have asp : (mkS sb tgt r E.T ps m v).sp = E.T := rfl
      simp only [ctr32Spec, a0, a1, a3, a4, stackFrame, asp, sepConj_assoc, hctr] at hpost
      have h5 : sf.mem ⊨ (memRegion (E.s0.sp - BitVec.ofNat 64 304) (192 - frame) ∗
          memRegion (E.T - BitVec.ofNat 64 frame) frame) ∗
          (ioPost E.io (E.inp + BitVec.ofNat 64 k) (E.out + BitVec.ofNat 64 k) (sl E.x k (16 * nb))
            (sl E.y k (16 * nb)) ∗ bytesIn E.roK E.kp E.ks ∗ (E.c ↦ₛ sl cb 0 16) ∗
            opensslDebianAesGcmLib.dataInit E.pl ∗ G ∗
            ((E.c + BitVec.ofNat 64 16) ↦ₛ cb.drop 16) ∗ Saved E.T E.s0.regs.regs ∗
            S ∗ E.R) :=
        Satisfies.of_eq hpost (by
          simp only [bytesIn, Bool.false_eq_true, if_false]; ac_rfl)
      have h6 := sat_sep_mono h5 stk'
      unfold Mem Rest Rest0
      rw [e2, cs]
      exact Satisfies.of_eq h6 (by ac_rfl)
  rcases hE.stream with hs | hs
  · exact main 16 (by omega) "aes_v8_ctr32_encrypt_blocks" _ sym_ctr1
      (htgt.trans (hs.trans (fnAddr_of sym_ctr1))) publicOk_aes_v8_ctr32_encrypt_blocks.2
  · exact main 192 (by omega) "aes_v8_ctr32_encrypt_blocks_unroll12_eor3" _ sym_ctr2
      (htgt.trans (hs.trans (fnAddr_of sym_ctr2)))
      publicOk_aes_v8_ctr32_encrypt_blocks_unroll12_eor3.2

end calls

end AesGcm128.C

end
end

section
section
/-! # The common epilogue of the `ctr32` functions, and the postcondition -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcm128.C

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw Sp80038D Fips197
open AesGcm128.B (sl sl_length uAt_sl)

def Env.ghost (E : Env) : CryptGhost :=
  (E.roK, E.kp, E.ks, E.key, E.iv, E.A, E.ct, E.io, E.x, E.o)

/-- The goal of every run. -/
abbrev Env.Goal (E : Env) (enc : Bool) : State → Prop :=
  Done E.pl (gcmCryptSpec enc true 304 gcmRep E.pl) E.ghost E.R E.s0

/-- The context at the end of a call that has absorbed the ciphertext `cph`. -/
structure Final (E : Env) (cb cph : List (BitVec 8)) : Prop where
  cl : cph.length = E.x.length
  fix : Fixed E cb
  yi : sl cb 0 16 =
    bytesOfBlock (incN (1 + (E.C.length + E.x.length + 15) / 16) E.J)
  eki : (E.C.length + E.x.length) % 16 ≠ 0 → sl cb 16 16 =
    Fips197.encrypt E.key (bytesOfBlock (incN ((E.C.length + E.x.length + 15) / 16) E.J))
  mlt : uAt 4 cb 376 < 32
  mmod : uAt 4 cb 376 % 16 = (E.C.length + E.x.length) % 16
  mzero : (E.C.length + E.x.length) % 16 = 0 → uAt 4 cb 376 = 0
  ares : uAt 4 cb 380 = 0
  pend : Pend E.H (sl cb 64 16) (sl cb 400 (uAt 4 cb 376)) (zeroPad16 E.A ++ (E.C ++ cph))

theorem Final.ctOk {E : Env} {cb cph : List (BitVec 8)} (h : Final E cb cph) :
    CtOk cb E.key E.iv E.A (E.C ++ cph) := by
  have e : (E.C ++ cph).length = E.C.length + E.x.length := by rw [List.length_append, h.cl]
  refine ⟨h.fix.ek0, h.fix.alen, by rw [e]; exact h.fix.clen, ?_, ?_, h.mlt, ?_, ?_, h.ares, h.pend⟩
  · rw [e]; exact h.yi
  · rw [e]; exact h.eki
  · rw [e]; exact h.mmod
  · rw [e]; exact h.mzero

theorem Final.rep {E : Env} {cb cph : List (BitVec 8)} (h : Final E cb cph) :
    gcmRep E.pl E.c E.kp cb ⟨E.key, some E.iv, E.A, some (E.C ++ cph)⟩ :=
  ⟨h.fix.ht, h.fix.ghash, h.fix.gmult, h.fix.block, h.fix.key, msgRep_of h.fix.len h.ctOk⟩

theorem Final.view {E : Env} {cb cph : List (BitVec 8)} (h : Final E cb cph)
    (hb : (E.C ++ cph).length % 16 = 0) :
    GcmView E.pl E.kp cb E.key E.iv E.A (E.C ++ cph) := by
  have e : (E.C ++ cph).length = E.C.length + E.x.length := by rw [List.length_append, h.cl]
  have hz : (E.C.length + E.x.length) % 16 = 0 := by omega
  have hm : uAt 4 cb 376 = 0 := h.mzero hz
  have hxi : sl cb 64 16 = bytesOfBlock (ghashBytes E.H (zeroPad16 E.A ++ (E.C ++ cph))) := by
    refine Pend.whole ?_ (sl_length _ _ _ (by rw [h.fix.len]; omega))
    have := h.pend
    rw [hm] at this
    exact this
  refine ⟨hb, ?_, h.fix.alen, by rw [e]; exact h.fix.clen, hxi, h.fix.ht, h.fix.ghash, hm, h.ares,
    h.fix.key⟩
  show sl cb 0 16 = _
  rw [h.yi, e, show (E.C.length + E.x.length + 15) / 16 = (E.C.length + E.x.length) / 16 by omega]
  rfl

/-- The instructions from `ldp x23, x24, [sp, #48]` to `ret`. -/
def epiC : List Instr :=
  [.ldp .W64 false (.gpr 23#5) (.gpr 24#5) (.Offset .sp 0x30#64),
   .moveWide .W32 .MOVZ (.gpr 0#5) 0x0000#16 0,
   .ldp .W64 false (.gpr 27#5) (.gpr 28#5) (.Offset .sp 0x50#64),
   .ldp .W64 false (.gpr 19#5) (.gpr 20#5) (.Offset .sp 0x10#64),
   .ldp .W64 false (.gpr 21#5) (.gpr 22#5) (.Offset .sp 0x20#64),
   .ldp .W64 false (.gpr 25#5) (.gpr 26#5) (.Offset .sp 0x40#64),
   .ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 0x70#64),
   .hint 0x1d#7,
   .moveWide .W64 .MOVZ (.gpr 1#5) 0x0000#16 0,
   .moveWide .W64 .MOVZ (.gpr 2#5) 0x0000#16 0,
   .moveWide .W64 .MOVZ (.gpr 3#5) 0x0000#16 0,
   .moveWide .W64 .MOVZ (.gpr 4#5) 0x0000#16 0,
   .moveWide .W64 .MOVZ (.gpr 5#5) 0x0000#16 0,
   .moveWide .W64 .MOVZ (.gpr 16#5) 0x0000#16 0,
   .moveWide .W64 .MOVZ (.gpr 17#5) 0x0000#16 0,
   .ret (.gpr 30#5)]

/-- Fetching the instructions `I` placed at the block offset `F`. -/
def Fetches (E : Env) (F : Nat) (I : List Instr) : Prop :=
  ∀ (m : Memory), E.P.CodeLoaded m → ∀ (i off : Nat) (ins : Instr), I[i]? = some ins →
    off = F + 4 * i → E.P.fetchMem m (E.pl.base + BitVec.ofNat 64 off) = some ins

theorem done_ctr {E : Env} (hE : E.Ok) (enc : Bool) {F : Nat} (hf : Fetches E F epiC)
    {sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {cb : List (BitVec 8)}
    (hCL : E.P.CodeLoaded m) (hv : VK E v)
    (h : Final E cb (if enc then E.y else E.x)) (hm : Mem E E.slot cb E.x.length m) :
    Reach E.P (mkS sb (E.pl.base + BitVec.ofNat 64 F) r E.T ps m v) (E.Goal enc) := by
  have hal := hE.al
  generalize hr0 : E.s0.regs.regs = r0
  have hs : m ⊨ Saved E.T r0 ∗ ((E.c ↦ₛ cb) ∗ opensslDebianAesGcmLib.dataInit E.pl ∗
      IOAt E.io E.inp E.out E.x E.y E.o E.x.length ∗ bytesIn E.roK E.kp E.ks ∗
      memRegion (E.T + 96#64) 16 ∗ memRegion (E.s0.sp - BitVec.ofNat 64 304) 192 ∗ E.R) :=
    Satisfies.of_eq hm (by unfold Rest Rest0 Env.slot; rw [hr0]; ac_rfl)
  unfold Saved at hs
  simp only [sepConj_assoc] at hs
  generalize hG : (E.c ↦ₛ cb) ∗ opensslDebianAesGcmLib.dataInit E.pl ∗
      IOAt E.io E.inp E.out E.x E.y E.o E.x.length ∗ bytesIn E.roK E.kp E.ks ∗
      memRegion (E.T + 96#64) 16 ∗ memRegion (E.s0.sp - BitVec.ofNat 64 304) 192 ∗ E.R = G at hs
  have f : ∀ (i : Nat) (ins : Instr), epiC[i]? = some ins →
      E.P.fetchMem m (E.pl.base + BitVec.ofNat 64 (F + 4 * i)) = some ins :=
    fun i ins hi => hf m hCL i _ ins hi rfl
  have p3 := AesGcm128.A.ldp_pair (a := E.T + 48#64) (b := E.T + 56#64) (u := r0 23#5)
    (w := r0 24#5) (F := (E.T ↦₆₄ r0 29#5) ∗ ((E.T + 8#64) ↦₆₄ r0 30#5) ∗
      ((E.T + 16#64) ↦₆₄ r0 19#5) ∗ ((E.T + 24#64) ↦₆₄ r0 20#5) ∗ ((E.T + 32#64) ↦₆₄ r0 21#5) ∗
      ((E.T + 40#64) ↦₆₄ r0 22#5) ∗ ((E.T + 64#64) ↦₆₄ r0 25#5) ∗ ((E.T + 72#64) ↦₆₄ r0 26#5) ∗
      ((E.T + 80#64) ↦₆₄ r0 27#5) ∗ ((E.T + 88#64) ↦₆₄ r0 28#5) ∗ G)
    (Satisfies.of_eq hs (by ac_rfl)) (by rw [BitVec.add_assoc]; rfl)
  have p5 := AesGcm128.A.ldp_pair (a := E.T + 80#64) (b := E.T + 88#64) (u := r0 27#5)
    (w := r0 28#5) (F := (E.T ↦₆₄ r0 29#5) ∗ ((E.T + 8#64) ↦₆₄ r0 30#5) ∗
      ((E.T + 16#64) ↦₆₄ r0 19#5) ∗ ((E.T + 24#64) ↦₆₄ r0 20#5) ∗ ((E.T + 32#64) ↦₆₄ r0 21#5) ∗
      ((E.T + 40#64) ↦₆₄ r0 22#5) ∗ ((E.T + 48#64) ↦₆₄ r0 23#5) ∗ ((E.T + 56#64) ↦₆₄ r0 24#5) ∗
      ((E.T + 64#64) ↦₆₄ r0 25#5) ∗ ((E.T + 72#64) ↦₆₄ r0 26#5) ∗ G)
    (Satisfies.of_eq hs (by ac_rfl)) (by rw [BitVec.add_assoc]; rfl)
  have p1 := AesGcm128.A.ldp_pair (a := E.T + 16#64) (b := E.T + 24#64) (u := r0 19#5)
    (w := r0 20#5) (F := (E.T ↦₆₄ r0 29#5) ∗ ((E.T + 8#64) ↦₆₄ r0 30#5) ∗
      ((E.T + 32#64) ↦₆₄ r0 21#5) ∗ ((E.T + 40#64) ↦₆₄ r0 22#5) ∗ ((E.T + 48#64) ↦₆₄ r0 23#5) ∗
      ((E.T + 56#64) ↦₆₄ r0 24#5) ∗ ((E.T + 64#64) ↦₆₄ r0 25#5) ∗ ((E.T + 72#64) ↦₆₄ r0 26#5) ∗
      ((E.T + 80#64) ↦₆₄ r0 27#5) ∗ ((E.T + 88#64) ↦₆₄ r0 28#5) ∗ G)
    (Satisfies.of_eq hs (by ac_rfl)) (by rw [BitVec.add_assoc]; rfl)
  have p2 := AesGcm128.A.ldp_pair (a := E.T + 32#64) (b := E.T + 40#64) (u := r0 21#5)
    (w := r0 22#5) (F := (E.T ↦₆₄ r0 29#5) ∗ ((E.T + 8#64) ↦₆₄ r0 30#5) ∗
      ((E.T + 16#64) ↦₆₄ r0 19#5) ∗ ((E.T + 24#64) ↦₆₄ r0 20#5) ∗ ((E.T + 48#64) ↦₆₄ r0 23#5) ∗
      ((E.T + 56#64) ↦₆₄ r0 24#5) ∗ ((E.T + 64#64) ↦₆₄ r0 25#5) ∗ ((E.T + 72#64) ↦₆₄ r0 26#5) ∗
      ((E.T + 80#64) ↦₆₄ r0 27#5) ∗ ((E.T + 88#64) ↦₆₄ r0 28#5) ∗ G)
    (Satisfies.of_eq hs (by ac_rfl)) (by rw [BitVec.add_assoc]; rfl)
  have p4 := AesGcm128.A.ldp_pair (a := E.T + 64#64) (b := E.T + 72#64) (u := r0 25#5)
    (w := r0 26#5) (F := (E.T ↦₆₄ r0 29#5) ∗ ((E.T + 8#64) ↦₆₄ r0 30#5) ∗
      ((E.T + 16#64) ↦₆₄ r0 19#5) ∗ ((E.T + 24#64) ↦₆₄ r0 20#5) ∗ ((E.T + 32#64) ↦₆₄ r0 21#5) ∗
      ((E.T + 40#64) ↦₆₄ r0 22#5) ∗ ((E.T + 48#64) ↦₆₄ r0 23#5) ∗ ((E.T + 56#64) ↦₆₄ r0 24#5) ∗
      ((E.T + 80#64) ↦₆₄ r0 27#5) ∗ ((E.T + 88#64) ↦₆₄ r0 28#5) ∗ G)
    (Satisfies.of_eq hs (by ac_rfl)) (by rw [BitVec.add_assoc]; rfl)
  have p0 := AesGcm128.A.ldp_pair (a := E.T) (b := E.T + 8#64) (u := r0 29#5) (w := r0 30#5)
    (F := ((E.T + 16#64) ↦₆₄ r0 19#5) ∗ ((E.T + 24#64) ↦₆₄ r0 20#5) ∗
      ((E.T + 32#64) ↦₆₄ r0 21#5) ∗ ((E.T + 40#64) ↦₆₄ r0 22#5) ∗ ((E.T + 48#64) ↦₆₄ r0 23#5) ∗
      ((E.T + 56#64) ↦₆₄ r0 24#5) ∗ ((E.T + 64#64) ↦₆₄ r0 25#5) ∗ ((E.T + 72#64) ↦₆₄ r0 26#5) ∗
      ((E.T + 80#64) ↦₆₄ r0 27#5) ∗ ((E.T + 88#64) ↦₆₄ r0 28#5) ∗ G)
    (Satisfies.of_eq hs (by ac_rfl)) rfl
  refine Reach.mk hrun (f 0 _ rfl) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hal p3.1 p3.2.1, p3.2.2.1, p3.2.2.2, pc4]
  refine Reach.mk hrun (f 1 _ rfl) ?_
  rw [ex_movz32 _ (by decide), pc4]
  refine Reach.mk hrun (f 2 _ rfl) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hal p5.1 p5.2.1, p5.2.2.1, p5.2.2.2, pc4]
  refine Reach.mk hrun (f 3 _ rfl) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hal p1.1 p1.2.1, p1.2.2.1, p1.2.2.2, pc4]
  refine Reach.mk hrun (f 4 _ rfl) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hal p2.1 p2.2.1, p2.2.2.1, p2.2.2.2, pc4]
  refine Reach.mk hrun (f 5 _ rfl) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hal p4.1 p4.2.1, p4.2.2.1, p4.2.2.2, pc4]
  refine Reach.mk hrun (f 6 _ rfl) ?_
  rw [ex_ldp64_post_sp _ _ (by decide) (by decide) _ hal p0.1 p0.2.1, p0.2.2.1, p0.2.2.2, pc4]
  refine Reach.mk hrun (f 7 _ rfl) ?_
  rw [ex_hint, pc4]
  rw [show F + 4 * 0 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 = F + 32 by omega]
  refine AesGcm128.A.zero_run hrun [1#5, 2#5, 3#5, 4#5, 5#5, 16#5, 17#5] (F + 32) _
    (fun j hj => ?_) (fun r' hr' => ?_)
  · have hj : j < 7 := hj
    have e : F + 32 + 4 * j = F + 4 * (8 + j) := by omega
    rw [e]
    interval_cases j <;> exact ⟨by simp, f _ _ rfl⟩
  have e15 : F + 32 + 4 * [1#5, 2#5, 3#5, 4#5, 5#5, 16#5, 17#5].length = F + 4 * 15 := by
    simp
  rw [e15]
  refine Reach.mk hrun (f 15 _ rfl) ?_
  rw [ex_ret]
  have e30 : r' 30#5 = r0 30#5 := by
    rw [hr' 30#5 (by decide)]; simp (config := { decide := true }) [upd_apply]
  have e0 : r' 0#5 = 0#64 := by
    rw [hr' 0#5 (by decide)]; simp (config := { decide := true }) [upd_apply]
  rw [e30]
  have esp : E.T + 0x70#64 = E.s0.sp := by
    unfold Env.T; exact BitVec.sub_add_cancel _ _
  rw [esp]
  refine Reach.done (done_of_mkS hrun (by rw [hr0]) rfl ?_ hv ?_)
  · intro k h1 h2
    rw [hr0]
    have : k = 19#5 ∨ k = 20#5 ∨ k = 21#5 ∨ k = 22#5 ∨ k = 23#5 ∨ k = 24#5 ∨ k = 25#5 ∨
        k = 26#5 ∨ k = 27#5 ∨ k = 28#5 ∨ k = 29#5 := by
      have hk : k = BitVec.ofNat 5 k.toNat := by simp
      generalize hj : k.toNat = j at hk h1 h2
      subst hk
      interval_cases j <;> simp
    rcases this with h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      (rw [hr' _ (by decide)]; simp (config := { decide := true }) [upd_apply])
  have eC : E.ct.getD [] = E.C := rfl
  have e0' : E.s0.readReg64 .x0 = E.c := rfl
  have e1' : E.s0.readReg64 .x1 = E.inp := rfl
  have e2' : E.s0.readReg64 .x2 = E.out := rfl
  have ey : ctrBytes E.key E.iv E.C.length E.x = E.y := rfl
  simp only [gcmCryptSpec, Env.ghost, eC, e0', e1', e2', ey, gcmCtxV, sepConj_assoc]
  rw [sat_pure_sep]
  refine ⟨by simp [State.readReg32, Reg.x0, e0], ?_⟩
  rw [sepExists_sepConj, sat_sepExists]
  refine ⟨cb, ?_⟩
  rw [sepConj_assoc, sat_pure_sep]
  refine ⟨⟨h.fix.len, h.rep, h.view⟩, ?_⟩
  have hio : m ⊨ IOAt E.io E.inp E.out E.x E.y E.o E.x.length ∗ ((E.c ↦ₛ cb) ∗
      opensslDebianAesGcmLib.dataInit E.pl ∗ bytesIn E.roK E.kp E.ks ∗ Saved E.T r0 ∗
      memRegion (E.T + 96#64) 16 ∗ memRegion (E.s0.sp - BitVec.ofNat 64 304) 192 ∗ E.R) :=
    Satisfies.of_eq hm (by unfold Rest Rest0 Env.slot; rw [hr0]; ac_rfl)
  have hpost := IOAt_full _ _ _ _ _ _ hE.yl hE.ol hio
  have back : Saved E.T r0 ∗ memRegion (E.T + 96#64) 16 ∗
      memRegion (E.s0.sp - BitVec.ofNat 64 304) 192 ⊢
      memRegion (E.s0.sp - BitVec.ofNat 64 304) 304 := by
    have c6 := AesGcm128.A.uncarve_pair E.T (r0 29#5) (r0 30#5) 0 0 16 rfl (by omega)
    have sv : Saved E.T r0 ⊢ memRegion E.T 96 := by
      have q0 := AesGcm128.A.uncarve_pair E.T (r0 29#5) (r0 30#5) 0 0 16 rfl (by omega)
      have q1 := AesGcm128.A.uncarve_pair E.T (r0 19#5) (r0 20#5) 16 0 32 rfl (by omega)
      have q2 := AesGcm128.A.uncarve_pair E.T (r0 21#5) (r0 22#5) 32 0 48 rfl (by omega)
      have q3 := AesGcm128.A.uncarve_pair E.T (r0 23#5) (r0 24#5) 48 0 64 rfl (by omega)
      have q4 := AesGcm128.A.uncarve_pair E.T (r0 25#5) (r0 26#5) 64 0 80 rfl (by omega)
      have q5 := AesGcm128.A.uncarve_pair E.T (r0 27#5) (r0 28#5) 80 0 96 rfl (by omega)
      simp only [AesGcm128.A.memRegion_zero, emp_sepConj, sepConj_emp,
        show E.T + BitVec.ofNat 64 0 = E.T from BitVec.add_zero _, Nat.zero_add, Nat.reduceAdd]
        at q0 q1 q2 q3 q4 q5
      unfold Saved
      refine Entails.trans (Entails.of_eq (Q := ((E.T + 80#64) ↦₆₄ r0 27#5) ∗
        ((E.T + 88#64) ↦₆₄ r0 28#5) ∗ (((E.T + 64#64) ↦₆₄ r0 25#5) ∗
        ((E.T + 72#64) ↦₆₄ r0 26#5) ∗ (((E.T + 48#64) ↦₆₄ r0 23#5) ∗
        ((E.T + 56#64) ↦₆₄ r0 24#5) ∗ (((E.T + 32#64) ↦₆₄ r0 21#5) ∗
        ((E.T + 40#64) ↦₆₄ r0 22#5) ∗ (((E.T + 16#64) ↦₆₄ r0 19#5) ∗
        ((E.T + 24#64) ↦₆₄ r0 20#5) ∗ ((E.T ↦₆₄ r0 29#5) ∗ ((E.T + 8#64) ↦₆₄ r0 30#5)))))))
        (by ac_rfl)) ?_
      exact Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
        (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
          (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
            (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
              (Entails.trans (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
                q0)) q1))) q2))) q3))) q4))) q5
    have m1 := memRegion_merge E.T (E.T + 96#64) 96 16 rfl (by omega) (by omega)
    have eT : E.T = E.s0.sp - BitVec.ofNat 64 304 + BitVec.ofNat 64 192 := by
      unfold Env.T; bv_omega
    have m2 := memRegion_merge (E.s0.sp - BitVec.ofNat 64 304) E.T 192 112 eT (by omega)
      (by omega)
    rw [← sepConj_assoc]
    refine Entails.trans (sepConj_mono (Entails.trans (sepConj_mono sv (Entails.refl _)) m1)
      (Entails.refl _)) ?_
    rw [sepConj_comm]
    exact m2
  have h2 : m ⊨ (Saved E.T r0 ∗ memRegion (E.T + 96#64) 16 ∗
      memRegion (E.s0.sp - BitVec.ofNat 64 304) 192) ∗ ((E.c ↦ₛ cb) ∗
      bytesIn E.roK E.kp E.ks ∗ ioPost E.io E.inp E.out E.x E.y ∗
      opensslDebianAesGcmLib.dataInit E.pl ∗ E.R) := Satisfies.of_eq hpost (by ac_rfl)
  have h3 := sat_sep_mono h2 back
  exact Satisfies.of_eq h3 (by simp only [stackFrame, mkS_mem]; ac_rfl)

end AesGcm128.C

end
end

section
section
/-! # States shared by the two `ctr32` functions: block boundaries, the store of `mres`, and the
byte accesses of the two byte loops -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcm128.C

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw Sp80038D Fips197
open AesGcm128.B (sl sl_length sl_splice_ne sl_splice_same uAt_splice_ne read64_uAt read32_uAt
  read64_fn)

/-! ## Slices after stores -/

theorem sl_splice_off {cb new : List (BitVec 8)} {off a n : Nat}
    (h : off + new.length ≤ cb.length) (hd : a + n ≤ off ∨ off + new.length ≤ a) :
    sl (AesGcmFw.splice cb off new) a n = sl cb a n := sl_splice_ne _ _ _ _ _ h hd

theorem uAt_splice_off {cb new : List (BitVec 8)} {off a n : Nat}
    (h : off + new.length ≤ cb.length) (hd : a + n ≤ off ∨ off + new.length ≤ a) :
    uAt n (AesGcmFw.splice cb off new) a = uAt n cb a := uAt_splice_ne _ _ _ _ _ h hd

theorem splice_nil (cb : List (BitVec 8)) (off : Nat) : AesGcmFw.splice cb off [] = cb := by
  simp [AesGcmFw.splice]

theorem splice_snoc (cb w : List (BitVec 8)) (off : Nat) (b : BitVec 8)
    (h : off + w.length < cb.length) :
    AesGcmFw.splice (AesGcmFw.splice cb off w) (off + w.length) [b] =
      AesGcmFw.splice cb off (w ++ [b]) := by
  have l1 : (cb.take off ++ w).length = off + w.length := by simp; omega
  unfold AesGcmFw.splice
  have e1 : (cb.take off ++ w ++ cb.drop (off + w.length)).take (off + w.length) =
      cb.take off ++ w := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have e2 : (cb.take off ++ w ++ cb.drop (off + w.length)).drop (off + w.length + [b].length) =
      cb.drop (off + (w ++ [b]).length) := by
    rw [show off + w.length + [b].length = (cb.take off ++ w).length + 1 by simp [l1],
      List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_drop]
    congr 1
    simp; omega
  rw [e1, e2]
  simp [List.append_assoc]

/-- The bytes of `Xn` after `w` is stored behind its first `m` bytes. -/
theorem xn_splice (cb w : List (BitVec 8)) (m : Nat) (h : 400 + m + w.length ≤ cb.length) :
    sl (AesGcmFw.splice cb (400 + m) w) 400 (m + w.length) = sl cb 400 m ++ w := by
  rw [AesGcm128.B.sl_append_sl, sl_splice_off (by omega) (by omega),
    sl_splice_same _ _ _ _ (by omega) rfl]

/-- The first `j` bytes of `x` after the `Xn` store: one more byte. -/
theorem take_snoc' (x : List (BitVec 8)) (k j : Nat) (h : k + j < x.length) :
    sl x k (j + 1) = sl x k j ++ [x.getD (k + j) 0] := by
  unfold sl
  rw [take_succ_getD _ _ (by simp; omega)]
  simp [List.getD_eq_getElem?_getD]

/-! ## Block boundaries -/

/-- `k` bytes of the call are done, the message is at a block boundary, `Xn` holds `m0` bytes still
to be hashed (`m0 = 16` only on the first call after the AAD, before anything is processed), and
`cph` is the ciphertext of the whole call. -/
structure Bd (E : Env) (cph : List (BitVec 8)) (k m0 : Nat) (cb : List (BitVec 8)) : Prop where
  hk : k ≤ E.x.length
  al : (E.C.length + k) % 16 = 0
  cl : cph.length = E.x.length
  fix : Fixed E cb
  yi : sl cb 0 16 = bytesOfBlock (incN (1 + (E.C.length + k) / 16) E.J)
  m0v : m0 = 0 ∨ (m0 = 16 ∧ k = 0 ∧ 0 < E.x.length ∧ E.x.length ≤ 15)
  ares : uAt 4 cb 380 = 0
  pend : Pend E.H (sl cb 64 16) (sl cb 400 m0) (zeroPad16 E.A ++ (E.C ++ cph.take k))

/-- The state at the store of `mres`: as `Final`, `mres = n` not yet stored. -/
structure PreFinal (E : Env) (cb cph : List (BitVec 8)) (n : Nat) : Prop where
  cl : cph.length = E.x.length
  fix : Fixed E cb
  yi : sl cb 0 16 =
    bytesOfBlock (incN (1 + (E.C.length + E.x.length + 15) / 16) E.J)
  eki : (E.C.length + E.x.length) % 16 ≠ 0 → sl cb 16 16 =
    Fips197.encrypt E.key (bytesOfBlock (incN ((E.C.length + E.x.length + 15) / 16) E.J))
  mlt : n < 32
  mmod : n % 16 = (E.C.length + E.x.length) % 16
  mzero : (E.C.length + E.x.length) % 16 = 0 → n = 0
  ares : uAt 4 cb 380 = 0
  pend : Pend E.H (sl cb 64 16) (sl cb 400 n) (zeroPad16 E.A ++ (E.C ++ cph))

theorem PreFinal.store {E : Env} {cb cph : List (BitVec 8)} {n : Nat} (h : PreFinal E cb cph n)
    (w : BitVec 32) (hw : w.toNat = n) :
    Final E (AesGcmFw.splice cb 376 (leBytes 4 w)) cph := by
  have hl := h.fix.len
  have hb : 376 + (leBytes 4 w).length ≤ cb.length := by rw [leBytes_length]; omega
  have hn : uAt 4 (AesGcmFw.splice cb 376 (leBytes 4 w)) 376 = n := by
    rw [uAt_splice_same32 _ _ (by omega), hw]
  have s : ∀ a k, (a + k ≤ 376 ∨ 380 ≤ a) →
      sl (AesGcmFw.splice cb 376 (leBytes 4 w)) a k = sl cb a k :=
    fun a k hd => sl_splice_off hb (by rw [leBytes_length]; omega)
  have hm := h.mlt
  refine ⟨h.cl, h.fix.splice _ _ (by rw [leBytes_length]; unfold Free; omega), ?_, ?_,
    by rw [hn]; exact h.mlt, by rw [hn]; exact h.mmod, by rw [hn]; exact h.mzero, ?_, ?_⟩
  · rw [s 0 16 (by omega)]; exact h.yi
  · rw [s 16 16 (by omega)]; exact h.eki
  · rw [uAt_splice_off hb (by rw [leBytes_length]; omega)]; exact h.ares
  · rw [hn, s 64 16 (by omega), s 400 n (by omega)]; exact h.pend

/-- At a block boundary with nothing left: the state at the store of `mres`. -/
theorem Bd.done {E : Env} {cph cb : List (BitVec 8)} {m0 : Nat} (h : Bd E cph E.x.length m0 cb) :
    PreFinal E cb cph 0 := by
  have hm : m0 = 0 := by rcases h.m0v with h | h <;> omega
  have al := h.al
  refine ⟨h.cl, h.fix, ?_, fun c => absurd al c, by omega, by omega, fun _ => rfl, h.ares, ?_⟩
  · rw [h.yi, show (E.C.length + E.x.length + 15) / 16 = (E.C.length + E.x.length) / 16 by omega]
  · have := h.pend
    rwa [hm, ← h.cl, List.take_length] at this

/-- `str w<rm>, [x19, #376]; b <epilogue>`. -/
theorem exit_mres {E : Env} (hE : E.Ok) (enc : Bool) (rm : BitVec 5) (hrm : rm ≠ 31#5)
    {F Fe : Nat} {off : BitVec 64}
    (hf : Fetches E F [.str .W32 (.gpr rm) (.Offset (.gpr 19#5) 0x178#64), .b off])
    (hepi : Fetches E Fe epiC) (hbr : BitVec.ofNat 64 (F + 4) + off = BitVec.ofNat 64 Fe)
    {sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {cb : List (BitVec 8)}
    (hCL : E.P.CodeLoaded m) (hv : VK E v) (h19 : r 19#5 = E.c) (n : Nat)
    (hn : ((r rm).truncate 32).toNat = n)
    (h : PreFinal E cb (if enc then E.y else E.x) n) (hm : Mem E E.slot cb E.x.length m) :
    Reach E.P (mkS sb (E.pl.base + BitVec.ofNat 64 F) r E.T ps m v) (E.Goal enc) := by
  have hl := h.fix.len
  have s := hm.w32 376 (by omega) ((r rm).truncate 32)
  have ea : r 19#5 + 0x178#64 = E.c + BitVec.ofNat 64 376 := by rw [h19]
  refine Reach.mkC hrun hCL (hf m hCL 0 F _ rfl rfl) ?_
  rw [AesGcm128.A.ex_strw _ _ hrm (by decide) _ (by rw [ea]; exact s.1), ea, pc4]
  intro hCL1
  simp only [mkS_mem] at hCL1
  have hm1 := s.2
  generalize Memory.write32 m (E.c + BitVec.ofNat 64 376) ((r rm).truncate 32) = m1 at hm1 hCL1 ⊢
  refine Reach.mk hrun (hf m1 hCL1 1 (F + 4) _ rfl rfl) ?_
  rw [ex_b, AesGcm128.A.br_to _ _ _ Fe hbr]
  exact done_ctr hE enc hepi hrun hCL1 hv (h.store _ hn) hm1

/-! ## A partial block left by the previous call -/

/-- The context when the previous call left `n ≠ 0` bytes of a block: `m` is `mres`. -/
structure Hd (E : Env) (m n : Nat) (cb : List (BitVec 8)) : Prop where
  fix : Fixed E cb
  n0 : n ≠ 0
  nm : n = m % 16
  nc : n = E.C.length % 16
  mlt : m < 32
  yi : sl cb 0 16 = bytesOfBlock (incN (1 + (E.C.length + 15) / 16) E.J)
  eki : sl cb 16 16 = Fips197.encrypt E.key
    (bytesOfBlock (incN ((E.C.length + 15) / 16) E.J))
  ares : uAt 4 cb 380 = 0
  pend : Pend E.H (sl cb 64 16) (sl cb 400 m) (zeroPad16 E.A ++ E.C)

/-- `h` bytes of the head are done and the call ends inside the block. -/
theorem Hd.partialEnd {E : Env} {m n : Nat} {cb : List (BitVec 8)} (h : Hd E m n cb)
    (hx : n + E.x.length < 16) (w : List (BitVec 8)) (hw : w.length = E.x.length) :
    PreFinal E (AesGcmFw.splice cb (400 + m) w) w (m + E.x.length) := by
  have hl := h.fix.len
  have hm := h.mlt
  have n0 := h.n0
  have nm := h.nm
  have nc := h.nc
  have hb : 400 + m + w.length ≤ cb.length := by omega
  have keep : ∀ a k, a + k ≤ 400 → sl (AesGcmFw.splice cb (400 + m) w) a k = sl cb a k :=
    fun a k hd => sl_splice_off hb (by omega)
  have e : (E.C.length + E.x.length + 15) / 16 = (E.C.length + 15) / 16 := by omega
  refine ⟨hw, h.fix.splice _ _ (by unfold Free; omega), by rw [keep 0 16 (by omega), e]; exact h.yi,
    fun _ => by rw [keep 16 16 (by omega), e]; exact h.eki, by omega, by omega,
    fun c => by omega, by rw [uAt_splice_off hb (by omega)]; exact h.ares, ?_⟩
  rw [keep 64 16 (by omega), ← hw, xn_splice cb w m hb, ← List.append_assoc]
  exact h.pend.append w

/-! ## The byte loops -/

/-- The input byte at `j`, before output byte `j` is written. -/
theorem Mem.read_in {E : Env} (hE : E.Ok) {S : SepProp} {cb : List (BitVec 8)} {j : Nat}
    {m : Memory} (h : Mem E S cb j m) (hj : j < E.x.length) :
    m.canRead (E.inp + BitVec.ofNat 64 j) 1 = true ∧
      m.read8 (E.inp + BitVec.ofNat 64 j) = E.x.getD j 0 := by
  obtain ⟨buf, hb, G, e1, _⟩ := io_seg (io := E.io) (inp := E.inp) (out := E.out) hE.yl
    (k := j) (n := 1) (by omega) hE.ol
  have h1 : m ⊨ ioPre E.io (E.inp + BitVec.ofNat 64 j) (E.out + BitVec.ofNat 64 j) (sl E.x j 1)
      buf ∗ (G ∗ (E.c ↦ₛ cb) ∗ opensslDebianAesGcmLib.dataInit E.pl ∗
      bytesIn E.roK E.kp E.ks ∗ Saved E.T E.s0.regs.regs ∗ S ∗
      memRegion (E.s0.sp - BitVec.ofNat 64 304) 192 ∗ E.R) := by
    unfold Mem Rest Rest0 at h
    rw [e1] at h
    exact Satisfies.of_eq h (by ac_rfl)
  have hl : (sl E.x j 1).length = 1 := sl_length _ _ _ (by omega)
  have rd := (ioPre_split h1 (by rw [hb, hl])).1
  have c := canRead_slice rd 0 1 (by omega)
  have v := read8_of rd 0 (by omega)
  rw [show E.inp + BitVec.ofNat 64 j + BitVec.ofNat 64 0 = E.inp + BitVec.ofNat 64 j from
    BitVec.add_zero _] at c v
  refine ⟨c, ?_⟩
  rw [v]
  simp [sl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

/-- Writing output byte `j`. -/
theorem Mem.write_out {E : Env} (hE : E.Ok) {S : SepProp} {cb : List (BitVec 8)} {j : Nat}
    {m : Memory} (h : Mem E S cb j m) (hj : j < E.x.length) (b : BitVec 8)
    (hb : b = E.y.getD j 0) :
    m.canWrite (E.out + BitVec.ofNat 64 j) 1 = true ∧
      Mem E S cb (j + 1) (m.write8 (E.out + BitVec.ofNat 64 j) b) := by
  obtain ⟨buf, hbl, G, e1, e2⟩ := io_seg (io := E.io) (inp := E.inp) (out := E.out) hE.yl
    (k := j) (n := 1) (by omega) hE.ol
  have h1 : m ⊨ ioPre E.io (E.inp + BitVec.ofNat 64 j) (E.out + BitVec.ofNat 64 j) (sl E.x j 1)
      buf ∗ (G ∗ (E.c ↦ₛ cb) ∗ opensslDebianAesGcmLib.dataInit E.pl ∗
      bytesIn E.roK E.kp E.ks ∗ Saved E.T E.s0.regs.regs ∗ S ∗
      memRegion (E.s0.sp - BitVec.ofNat 64 304) 192 ∗ E.R) := by
    unfold Mem Rest Rest0 at h
    rw [e1] at h
    exact Satisfies.of_eq h (by ac_rfl)
  have hl : (sl E.x j 1).length = 1 := sl_length _ _ _ (by omega)
  obtain ⟨_, buf2, hb2, G2, h2, back⟩ := ioPre_split h1 (by rw [hbl, hl])
  have w := AesGcm128.A.sat_write8 h2 0 (by omega) b
  rw [show E.out + BitVec.ofNat 64 j + BitVec.ofNat 64 0 = E.out + BitVec.ofNat 64 j from
    BitVec.add_zero _] at w
  have e : buf2.set 0 b = sl E.y j 1 := by
    have ly : (sl E.y j 1).length = 1 := sl_length _ _ _ (by rw [hE.yl]; omega)
    apply List.ext_getElem
    · rw [List.length_set]; omega
    · intro i h1 h2
      have : i = 0 := by omega
      subst this
      rw [List.getElem_set_self, hb]
      simp [sl, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (show j < E.y.length by rw [hE.yl]; omega)]
  have h3 := w.2
  rw [e] at h3
  have h4 := back _ _ h3
  refine ⟨w.1, ?_⟩
  unfold Mem Rest Rest0
  rw [e2]
  exact Satisfies.of_eq h4 (by ac_rfl)

/-- Output byte `p` is input byte `p` XOR byte `(|C| + p) % 16` of the key stream block. -/
theorem y_byte {E : Env} (hE : E.Ok) (p : Nat) (hp : p < E.x.length) (a i : Nat)
    (ha : a = (E.C.length + p) / 16 + 1) (hi : i = (E.C.length + p) % 16) :
    E.y.getD p 0 = E.x.getD p 0 ^^^
      (Fips197.encrypt E.key (bytesOfBlock (incN a E.J))).getD i 0 := by
  unfold Env.y
  rw [ctrBytes_get hE.ks E.iv E.C.length E.x p hp]
  unfold kbyte Env.J
  rw [ha, hi]

/-! ## The counter -/

/-- `str w, [x19, #12]` with the byte-reversed counter. -/
theorem ctr_store {E : Env} {S : SepProp} {cb : List (BitVec 8)} {k : Nat} {m : Memory}
    (hm : Mem E S cb k m) (hfix : Fixed E cb) (a b : Nat)
    (hyi : sl cb 0 16 = bytesOfBlock (incN a E.J)) (w : BitVec 32)
    (hw : w = brev32 ((incN b E.J).extractLsb' 0 32)) :
    m.canWrite (E.c + BitVec.ofNat 64 12) 4 = true ∧
      ∃ cb' : List (BitVec 8), Mem E S cb' k (m.write32 (E.c + BitVec.ofNat 64 12) w) ∧
        Fixed E cb' ∧ sl cb' 0 16 = bytesOfBlock (incN b E.J) ∧
        (∀ o n, (o + n ≤ 12 ∨ 16 ≤ o) → sl cb' o n = sl cb o n) ∧
        (∀ o n, (o + n ≤ 12 ∨ 16 ≤ o) → uAt n cb' o = uAt n cb o) := by
  have hl := hfix.len
  have s := hm.w32 12 (by omega) w
  have b4 : 12 + (leBytes 4 w).length ≤ cb.length := by rw [leBytes_length]; omega
  refine ⟨s.1, _, s.2, hfix.splice _ _ (by rw [leBytes_length]; unfold Free; omega), ?_, ?_, ?_⟩
  · rw [hw]; exact yi_store cb a b E.J (by omega) hyi
  · intro o n h; exact sl_splice_off b4 (by rw [leBytes_length]; omega)
  · intro o n h; exact uAt_splice_off b4 (by rw [leBytes_length]; omega)

/-- `REV` of the counter register, as the register holds it. -/
theorem rev_ctr (E : Env) (a : Nat) :
    (((rev32_64 (((E.ctr a).truncate 32).zeroExtend 64)).truncate 32).zeroExtend 64).truncate 32 =
      brev32 ((incN a E.J).extractLsb' 0 32) := by
  rw [ctr_trunc]
  unfold brev32
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi, show i < 64 by omega]

/-! ## Register arithmetic -/

theorem w32_add_ofNat (a b : Nat) (h : a + b < 2 ^ 32) :
    ((((BitVec.ofNat 64 a).truncate 32 : BitVec 32) +
      (BitVec.ofNat 64 b).truncate 32).zeroExtend 64) = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add]
  omega

theorem w32_toNat (a : Nat) (h : a < 2 ^ 32) :
    ((BitVec.ofNat 64 a).truncate 32 : BitVec 32).toNat = a := by
  simp
  omega

end AesGcm128.C

end
end

section
section
/-! # The code of `CRYPTO_gcm128_encrypt_ctr32` (block offset 61796) -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcm128.C

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw

def W_ectr : List (BitVec 32) :=
  [0xd503233f, 0xa9b97bfd, 0x910003fd, 0xa90153f3, 0xaa0003f3, 0xa9025bf5, 0xaa0103f6, 0xb27b7be1,
   0xa9046bf9, 0xf9401c00, 0xf940c67a, 0xab030000, 0xfa413002, 0x54001568, 0xa90363f7, 0xaa0303f4,
   0xaa0203f5, 0xa90573fb, 0xaa0403f9, 0xb9417e61, 0xf9001e60, 0x340002e1, 0xb5001023, 0xf940ba62,
   0x91018261, 0x91010260, 0xd63f0040, 0xb9017e7f, 0xa94363f7, 0x52800000, 0xa94573fb, 0xa94153f3,
   0xa9425bf5, 0xa9446bf9, 0xa8c77bfd, 0xd50323bf, 0xd2800001, 0xd2800002, 0xd2800003, 0xd2800004,
   0xd2800005, 0xd2800010, 0xd2800011, 0xd65f03c0, 0xb9417a63, 0xb9400e78, 0x72000c77, 0x5ac00b18,
   0x54000fc0, 0xb4001014, 0x8b374262, 0x384016c0, 0x8b234261, 0x110006f7, 0xd1000694, 0x72000ef7,
   0x39404042, 0xfa401a84, 0x11000463, 0x4a020000, 0x12001c00, 0x380016a0, 0x39064020, 0x54fffe61,
   0x35000e37, 0xf940b664, 0x91064262, 0x91018261, 0x91010260, 0xd63f0080, 0x9101827c, 0x9101027b,
   0xf12ffe9f, 0x540002a9, 0xaa1503e1, 0xaa1603e0, 0xaa1303e4, 0xaa1a03e3, 0xd2801802, 0xd63f0320,
   0xf940b664, 0x11030318, 0x5ac00b00, 0xb9000e60, 0xaa1503e2, 0xd1300294, 0xaa1c03e1, 0x913002b5,
   0x913002d6, 0xaa1b03e0, 0xd2818003, 0xd63f0080, 0xf12ffe9f, 0x54fffda8, 0xf27cee85, 0x540003e1,
   0xb4000394, 0xf940c263, 0x91004279, 0xaa1903e1, 0xaa1303e0, 0xaa1a03e2, 0x11000718, 0xd63f0060,
   0xd1000681, 0xd2800000, 0x5ac00b18, 0xb9000e78, 0xd503201f, 0xd503201f, 0xd503201f, 0x38606ac2,
   0xb0002e3, 0x38606b24, 0x8b030263, 0x4a040042, 0x12001c42, 0x38206aa2, 0x91000400, 0x39064062,
   0xeb14001f, 0x54fffec1, 0x110006f7, 0xb0102f7, 0xb9017a77, 0x17ffff9f, 0x9101827c, 0x9101027b,
   0xd344fe82, 0xa90617e2, 0xaa1503e1, 0xaa1603e0, 0xaa1303e4, 0xaa1a03e3, 0xd63f0320, 0xa94617e2,
   0xaa1c03e1, 0xf940b664, 0xf90033e5, 0xb020318, 0x8b0502d6, 0x5ac00b00, 0xb9000e60, 0xcb050294,
   0xaa0503e3, 0xaa1503e2, 0xaa1b03e0, 0xd63f0080, 0xf94033e5, 0x8b0502b5, 0x17ffffca, 0xa9441664,
   0x52800020, 0x52800203, 0xa9047e7f, 0xb9400e78, 0xb9017e7f, 0xa9191664, 0x5ac00b18, 0x7100001f,
   0xfa4f1a80, 0x54000249, 0xf940b664, 0x9101827c, 0x9101027b, 0x2a0303e3, 0xaa1c03e1, 0xaa1b03e0,
   0x91064262, 0xd63f0080, 0xf12ffe9f, 0x54000149, 0x52800017, 0x17ffff9d, 0x7100007f, 0x1a9f07e0,
   0x17ffffef, 0xb9017a63, 0x17ffff6a, 0x2a0303f7, 0x17ffff92, 0x927cee85, 0x52800017, 0x17ffffc9,
   0x12800000, 0x17ffff66]

def I_ectr : List Instr :=
  [Arm64.Instr.hint 0x19#7,
   Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PreIndex (Arm64.Reg.sp) 0xffffffffffffff90#64),
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.sp) 0x000#12 false,
   Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x14#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64),
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x16#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64),
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) 0x0000000fffffffe0#64,
   Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x19#5) (Arm64.Reg.gpr 0x1a#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000040#64),
   Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x00#5) 0x0000000000000038#64),
   Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x1a#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000188#64),
   Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADDS) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x03#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.condCompareReg (Arm64.RegWidth.W64) true (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x01#5) 0x2#4 (Arm64.CondCode.CC),
   Arm64.Instr.bCond (Arm64.CondCode.HI) 0x00000000000002ac#64,
   Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x18#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64),
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x03#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x02#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x1b#5) (Arm64.Reg.gpr 0x1c#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000050#64),
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x19#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.W32) false (Arm64.Reg.gpr 0x01#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x000000000000017c#64),
   Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000038#64),
   Arm64.Instr.cbz (Arm64.RegWidth.W32) false (Arm64.Reg.gpr 0x01#5) 0x000000000000005c#64,
   Arm64.Instr.cbz (Arm64.RegWidth.W64) true (Arm64.Reg.gpr 0x03#5) 0x0000000000000204#64,
   Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x02#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000170#64),
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x13#5) 0x060#12 false,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x13#5) 0x040#12 false,
   Arm64.Instr.blr (Arm64.Reg.gpr 0x02#5),
   Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x000000000000017c#64),
   Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x18#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000030#64),
   Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0000#16 0,
   Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1b#5) (Arm64.Reg.gpr 0x1c#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000050#64),
   Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x14#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000010#64),
   Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x16#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000020#64),
   Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x19#5) (Arm64.Reg.gpr 0x1a#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000040#64),
   Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x1d#5) (Arm64.Reg.gpr 0x1e#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.sp) 0x0000000000000070#64),
   Arm64.Instr.hint 0x1d#7,
   Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x01#5) 0x0000#16 0,
   Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x02#5) 0x0000#16 0,
   Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x03#5) 0x0000#16 0,
   Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x04#5) 0x0000#16 0,
   Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x05#5) 0x0000#16 0,
   Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x10#5) 0x0000#16 0,
   Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x11#5) 0x0000#16 0,
   Arm64.Instr.ret (Arm64.Reg.gpr 0x1e#5),
   Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.W32) false (Arm64.Reg.gpr 0x03#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000178#64),
   Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.W32) false (Arm64.Reg.gpr 0x18#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x000000000000000c#64),
   Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.ANDS) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x03#5) 0x0000000f0000000f#64,
   Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x18#5),
   Arm64.Instr.bCond (Arm64.CondCode.EQ) 0x00000000000001f8#64,
   Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x14#5) 0x0000000000000200#64,
   Arm64.Instr.addSubExt (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x17#5) (Arm64.ExtendType.UXTW) 0,
   Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.B8) false (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x16#5) 0x0000000000000001#64),
   Arm64.Instr.addSubExt (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x03#5) (Arm64.ExtendType.UXTW) 0,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x17#5) 0x001#12 false,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) 0x001#12 false,
   Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.ANDS) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x17#5) 0x0000000f0000000f#64,
   Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.B8) false (Arm64.Reg.gpr 0x02#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x02#5) 0x0000000000000010#64),
   Arm64.Instr.condCompareImm (Arm64.RegWidth.W64) true (Arm64.Reg.gpr 0x14#5) 0x00#5 0x4#4 (Arm64.CondCode.NE),
   Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x03#5) 0x001#12 false,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x02#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x00#5) 0x000000ff000000ff#64,
   Arm64.Instr.str (Arm64.MemWidth.B8) (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.PostIndex (Arm64.Reg.gpr 0x15#5) 0x0000000000000001#64),
   Arm64.Instr.str (Arm64.MemWidth.B8) (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x01#5) 0x0000000000000190#64),
   Arm64.Instr.bCond (Arm64.CondCode.NE) 0xffffffffffffffcc#64,
   Arm64.Instr.cbz (Arm64.RegWidth.W32) true (Arm64.Reg.gpr 0x17#5) 0x00000000000001c4#64,
   Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x04#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000168#64),
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x13#5) 0x190#12 false,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x13#5) 0x060#12 false,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x13#5) 0x040#12 false,
   Arm64.Instr.blr (Arm64.Reg.gpr 0x04#5),
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1c#5) (Arm64.Reg.gpr 0x13#5) 0x060#12 false,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1b#5) (Arm64.Reg.gpr 0x13#5) 0x040#12 false,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x14#5) 0xbff#12 false,
   Arm64.Instr.bCond (Arm64.CondCode.LS) 0x0000000000000054#64,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x16#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x1a#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x02#5) 0x00c0#16 0,
   Arm64.Instr.blr (Arm64.Reg.gpr 0x19#5),
   Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x04#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000168#64),
   Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x18#5) 0x0c0#12 false,
   Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x18#5),
   Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x000000000000000c#64),
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) 0xc00#12 false,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x1c#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) 0xc00#12 false,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x16#5) 0xc00#12 false,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x1b#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x03#5) 0x0c00#16 0,
   Arm64.Instr.blr (Arm64.Reg.gpr 0x04#5),
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x14#5) 0xbff#12 false,
   Arm64.Instr.bCond (Arm64.CondCode.HI) 0xffffffffffffffb4#64,
   Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.ANDS) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x14#5) 0xfffffffffffffff0#64,
   Arm64.Instr.bCond (Arm64.CondCode.NE) 0x000000000000007c#64,
   Arm64.Instr.cbz (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x14#5) 0x0000000000000070#64,
   Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x03#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000180#64),
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x19#5) (Arm64.Reg.gpr 0x13#5) 0x010#12 false,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x19#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x1a#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x18#5) 0x001#12 false,
   Arm64.Instr.blr (Arm64.Reg.gpr 0x03#5),
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.gpr 0x14#5) 0x001#12 false,
   Arm64.Instr.moveWide (Arm64.RegWidth.W64) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0000#16 0,
   Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x18#5),
   Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.gpr 0x18#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x000000000000000c#64),
   Arm64.Instr.nop,
   Arm64.Instr.nop,
   Arm64.Instr.nop,
   Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.B8) false (Arm64.Reg.gpr 0x02#5) (Arm64.AddrMode.RegOffset (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ExtendType.UXTX) 0),
   Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.B8) false (Arm64.Reg.gpr 0x04#5) (Arm64.AddrMode.RegOffset (Arm64.Reg.gpr 0x19#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ExtendType.UXTX) 0),
   Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.gpr 0x13#5) (Arm64.Reg.gpr 0x03#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.EOR) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x04#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalImm (Arm64.RegWidth.W32) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x02#5) 0x000000ff000000ff#64,
   Arm64.Instr.str (Arm64.MemWidth.B8) (Arm64.Reg.gpr 0x02#5) (Arm64.AddrMode.RegOffset (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x00#5) (Arm64.ExtendType.UXTX) 0),
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x00#5) 0x001#12 false,
   Arm64.Instr.str (Arm64.MemWidth.B8) (Arm64.Reg.gpr 0x02#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x03#5) 0x0000000000000190#64),
   Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x14#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.bCond (Arm64.CondCode.NE) 0xffffffffffffffd8#64,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x17#5) 0x001#12 false,
   Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.gpr 0x01#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.gpr 0x17#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000178#64),
   Arm64.Instr.b 0xfffffffffffffe7c#64,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1c#5) (Arm64.Reg.gpr 0x13#5) 0x060#12 false,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1b#5) (Arm64.Reg.gpr 0x13#5) 0x040#12 false,
   Arm64.Instr.bitfield (Arm64.RegWidth.W64) (Arm64.BitfieldOp.UBFM) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x14#5) 4 63,
   Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x05#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000060#64),
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x16#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x13#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x1a#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.blr (Arm64.Reg.gpr 0x19#5),
   Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x05#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000060#64),
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x1c#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x04#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000168#64),
   Arm64.Instr.str (Arm64.MemWidth.X64) (Arm64.Reg.gpr 0x05#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000060#64),
   Arm64.Instr.addSubShift (Arm64.RegWidth.W32) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x02#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x16#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.gpr 0x18#5),
   Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.gpr 0x00#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x000000000000000c#64),
   Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUB) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x14#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x15#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x1b#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.blr (Arm64.Reg.gpr 0x04#5),
   Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x05#5) (Arm64.AddrMode.Offset (Arm64.Reg.sp) 0x0000000000000060#64),
   Arm64.Instr.addSubShift (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x15#5) (Arm64.Reg.gpr 0x05#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.b 0xffffffffffffff28#64,
   Arm64.Instr.ldp (Arm64.RegWidth.W64) false (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x05#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000040#64),
   Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x00#5) 0x0001#16 0,
   Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x03#5) 0x0010#16 0,
   Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000040#64),
   Arm64.Instr.ldr (Arm64.RegWidth.W32) (Arm64.MemWidth.W32) false (Arm64.Reg.gpr 0x18#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x000000000000000c#64),
   Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.xzr) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x000000000000017c#64),
   Arm64.Instr.stp (Arm64.RegWidth.W64) (Arm64.Reg.gpr 0x04#5) (Arm64.Reg.gpr 0x05#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000190#64),
   Arm64.Instr.dataProc1 (Arm64.RegWidth.W32) (Arm64.DataProc1Op.REV) (Arm64.Reg.gpr 0x18#5) (Arm64.Reg.gpr 0x18#5),
   Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x00#5) 0x000#12 false,
   Arm64.Instr.condCompareImm (Arm64.RegWidth.W64) true (Arm64.Reg.gpr 0x14#5) 0x0f#5 0x0#4 (Arm64.CondCode.NE),
   Arm64.Instr.bCond (Arm64.CondCode.LS) 0x0000000000000048#64,
   Arm64.Instr.ldr (Arm64.RegWidth.W64) (Arm64.MemWidth.X64) false (Arm64.Reg.gpr 0x04#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000168#64),
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1c#5) (Arm64.Reg.gpr 0x13#5) 0x060#12 false,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x1b#5) (Arm64.Reg.gpr 0x13#5) 0x040#12 false,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x03#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x03#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x01#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x1c#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W64) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x1b#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.ADD) (Arm64.Reg.gpr 0x02#5) (Arm64.Reg.gpr 0x13#5) 0x190#12 false,
   Arm64.Instr.blr (Arm64.Reg.gpr 0x04#5),
   Arm64.Instr.addSubImm (Arm64.RegWidth.W64) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x14#5) 0xbff#12 false,
   Arm64.Instr.bCond (Arm64.CondCode.LS) 0x0000000000000028#64,
   Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x17#5) 0x0000#16 0,
   Arm64.Instr.b 0xfffffffffffffe74#64,
   Arm64.Instr.addSubImm (Arm64.RegWidth.W32) (Arm64.AddSubOp.SUBS) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x03#5) 0x000#12 false,
   Arm64.Instr.condSelect (Arm64.RegWidth.W32) (Arm64.CondSelectOp.CSINC) (Arm64.Reg.gpr 0x00#5) (Arm64.Reg.xzr) (Arm64.Reg.xzr) (Arm64.CondCode.EQ),
   Arm64.Instr.b 0xffffffffffffffbc#64,
   Arm64.Instr.str (Arm64.MemWidth.W32) (Arm64.Reg.gpr 0x03#5) (Arm64.AddrMode.Offset (Arm64.Reg.gpr 0x13#5) 0x0000000000000178#64),
   Arm64.Instr.b 0xfffffffffffffda8#64,
   Arm64.Instr.logicalShift (Arm64.RegWidth.W32) (Arm64.LogicalOp.ORR) (Arm64.Reg.gpr 0x17#5) (Arm64.Reg.xzr) (Arm64.Reg.gpr 0x03#5) (Arm64.ShiftType.LSL) 0,
   Arm64.Instr.b 0xfffffffffffffe48#64,
   Arm64.Instr.logicalImm (Arm64.RegWidth.W64) (Arm64.LogicalOp.AND) (Arm64.Reg.gpr 0x05#5) (Arm64.Reg.gpr 0x14#5) 0xfffffffffffffff0#64,
   Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVZ) (Arm64.Reg.gpr 0x17#5) 0x0000#16 0,
   Arm64.Instr.b 0xffffffffffffff24#64,
   Arm64.Instr.moveWide (Arm64.RegWidth.W32) (Arm64.MoveWideOp.MOVN) (Arm64.Reg.gpr 0x00#5) 0x0000#16 0,
   Arm64.Instr.b 0xfffffffffffffd98#64]

theorem sl_ectr : Slice 61796 W_ectr := by unfold Slice W_ectr; decide +kernel

theorem nr_ectr : AesGcm128.A.noRel 61796 (4 * W_ectr.length) = true := by
  unfold AesGcm128.A.noRel; decide +kernel

theorem dc_ectr : W_ectr.map decode = I_ectr.map some := by rfl

/-- Instruction `i` of the function. -/
theorem fE {E : Env} (hE : E.Ok) {m : Memory} (hCL : E.P.CodeLoaded m) (i off : Nat) (ins : Instr)
    (hi : I_ectr[i]? = some ins) (hoff : off = 61796 + 4 * i) :
    E.P.fetchMem m (E.pl.base + BitVec.ofNat 64 off) = some ins :=
  AesGcm128.A.fetch_list (placeable hE.env) hCL sl_ectr nr_ectr dc_ectr (by decide) i off ins hi
    hoff

end AesGcm128.C

end
end

section
section
/-! # `CRYPTO_gcm128_encrypt_ctr32`: the trailing partial block -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcm128.C

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw Sp80038D Fips197
open AesGcm128.B (sl sl_length sl_splice_ne sl_splice_same uAt_splice_ne read64_uAt read32_uAt
  read64_fn)

theorem epiE {E : Env} (hE : E.Ok) : Fetches E 61908 epiC := by
  intro m hCL i off ins hi hoff
  refine fE hE hCL (28 + i) off ins ?_ (by omega)
  have hl : i < 16 := by
    have := (List.getElem?_eq_some_iff.mp hi).1
    exact this
  rw [← hi]
  interval_cases i <;> rfl

theorem exitE23 {E : Env} (hE : E.Ok) : Fetches E 62292
    [.str .W32 (.gpr 23#5) (.Offset (.gpr 19#5) 0x178#64), .b 0xfffffffffffffe7c#64] := by
  intro m hCL i off ins hi hoff
  refine fE hE hCL (124 + i) off ins ?_ (by omega)
  have hl : i < 2 := (List.getElem?_eq_some_iff.mp hi).1
  rw [← hi]
  interval_cases i <;> rfl

theorem and_ff_bytes (a b : BitVec 8) :
    (((((((((a.zeroExtend 64).truncate 32 : BitVec 32) ^^^
      ((b.zeroExtend 64).truncate 32 : BitVec 32)).zeroExtend 64).truncate 32 : BitVec 32) &&&
      ((0x000000ff000000ff#64 : BitVec 64).truncate 32)).zeroExtend 64)).truncate 8 : BitVec 8) =
      a ^^^ b := by
  rw [show (0x000000ff000000ff#64 : BitVec 64).truncate 32 = (BitVec.allOnes 8).setWidth 32 from rfl]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_allOnes]
  simp [hi, show i < 32 by omega, show i < 64 by omega]

/-- The byte loop of the trailing block: `i` bytes of it done. -/
theorem e_tail_loop {E : Env} (hE : E.Ok) {cb2 : List (BitVec 8)} (hfix : Fixed E cb2)
    (k m0 rem : Nat) (hrem : rem ≤ 15) (hm0 : m0 ≤ 16) (hk : k + rem = E.x.length)
    (hal : (E.C.length + k) % 16 = 0)
    (hek : sl cb2 16 16 = Fips197.encrypt E.key
      (bytesOfBlock (incN (1 + (E.C.length + k) / 16) E.J))) :
    ∀ (n i : Nat), i + n = rem → 1 ≤ n → ∀ (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState)
      (m : Memory) (v : BitVec 5 → BitVec 128) (Q : State → Prop), sb.status = .Running →
      E.P.CodeLoaded m → VK E v → r 0#5 = BitVec.ofNat 64 i → r 19#5 = E.c →
      r 20#5 = BitVec.ofNat 64 rem → r 22#5 = E.inp + BitVec.ofNat 64 k →
      r 21#5 = E.out + BitVec.ofNat 64 k → r 23#5 = BitVec.ofNat 64 m0 →
      r 25#5 = E.c + 16#64 →
      Mem E E.slot (AesGcmFw.splice cb2 (400 + m0) (sl E.y k i)) (k + i) m →
      (∀ (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory), E.P.CodeLoaded m' →
        r' 1#5 = r 1#5 → r' 19#5 = E.c → r' 23#5 = BitVec.ofNat 64 m0 →
        Mem E E.slot (AesGcmFw.splice cb2 (400 + m0) (sl E.y k rem)) E.x.length m' →
        Reach E.P (mkS sb (E.pl.base + BitVec.ofNat 64 62284) r' E.T ps' m' v) Q) →
      Reach E.P (mkS sb (E.pl.base + BitVec.ofNat 64 62240) r E.T ps m v) Q := by
  intro n
  induction n with
  | zero => intro i _ h1; omega
  | succ n ih =>
    intro i hin _ sb r ps m v Q hrun hCL hv h0 h19 h20 h22 h21 h23 h25 hm hc
    have hi : i < rem := by omega
    have hl := hfix.len
    have yl := hE.yl
    have hsi : (sl E.y k i).length = i := sl_length _ _ _ (by omega)
    -- 111: ldrb w2, [x22, x0]
    have rd := hm.read_in hE (by omega)
    have ea : E.inp + BitVec.ofNat 64 k + BitVec.ofNat 64 i = E.inp + BitVec.ofNat 64 (k + i) :=
      add_add_ofNat _ _ _
    refine Reach.mk hrun (fE hE hCL 111 _ _ rfl rfl) ?_
    rw [ex_ldrb_reg _ _ _ (by decide) (by decide) (by decide) (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h22, h0]
      rw [ea]; exact rd.1), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h22, h0]
    rw [ea, rd.2]
    -- 112: add w3, w23, w0
    refine Reach.mk hrun (fE hE hCL 112 _ _ rfl rfl) ?_
    rw [ex_add32 _ _ _ (by decide) (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h23, h0]
    rw [w32_add_ofNat _ _ (by omega)]
    -- 113: ldrb w4, [x25, x0]
    have ec : E.c + 16#64 + BitVec.ofNat 64 i = E.c + BitVec.ofNat 64 (16 + i) := by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]
    have c2 := hm.canRead (16 + i) 1 (by rw [splice_length _ _ _ (by rw [hsi]; omega)]; omega)
    have v2 := read8_of hm.readable (16 + i) (by
      rw [splice_length _ _ _ (by rw [hsi]; omega)]; omega)
    have ekb : (AesGcmFw.splice cb2 (400 + m0) (sl E.y k i))[16 + i]'(by
        rw [splice_length _ _ _ (by rw [hsi]; omega)]; omega) =
        (Fips197.encrypt E.key
          (bytesOfBlock (incN (1 + (E.C.length + k) / 16) E.J))).getD i 0 := by
      have e := sl_splice_off (cb := cb2) (new := sl E.y k i) (off := 400 + m0) (a := 16)
        (n := 16) (by rw [hsi]; omega) (by omega)
      rw [hek] at e
      rw [← e, List.getD_eq_getElem?_getD, AesGcm128.B.sl_getElem?, if_pos (by omega),
        List.getElem?_eq_getElem (by rw [splice_length _ _ _ (by rw [hsi]; omega)]; omega),
        Option.getD_some]
    rw [ekb] at v2
    refine Reach.mk hrun (fE hE hCL 113 _ _ rfl rfl) ?_
    rw [ex_ldrb_reg _ _ _ (by decide) (by decide) (by decide) (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h25, h0]
      rw [ec]; exact c2), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h25, h0]
    rw [ec, v2]
    -- 114: add x3, x19, x3
    refine Reach.mk hrun (fE hE hCL 114 _ _ rfl rfl) ?_
    rw [ex_add_shift0 _ _ _ (by decide) (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h19]
    -- 115, 116: eor w2, w2, w4; and w2, w2, #255
    refine Reach.mk hrun (fE hE hCL 115 _ _ rfl rfl) ?_
    rw [AesGcm128.A.ex_eor32 _ _ _ (by decide) (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    refine Reach.mk hrun (fE hE hCL 116 _ _ rfl rfl) ?_
    rw [AesGcm128.B.ex_and32 _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    -- 117: strb w2, [x21, x0]
    have eo : E.out + BitVec.ofNat 64 k + BitVec.ofNat 64 i = E.out + BitVec.ofNat 64 (k + i) :=
      add_add_ofNat _ _ _
    have yb := y_byte hE (k + i) (by omega) (1 + (E.C.length + k) / 16) i (by omega) (by omega)
    refine Reach.mkC hrun hCL (fE hE hCL 117 _ _ rfl rfl) ?_
    have w := fun b hb => hm.write_out hE (j := k + i) (by omega) b hb
    rw [ex_strb_reg _ _ _ (by decide) (by decide) (by decide) (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h21, h0]
      rw [eo]; exact (w _ rfl).1), pc4]
    intro hCL1
    simp (config := { decide := true }) only [mkS_mem, upd_apply, if_false, if_true, h21, h0,
      and_ff_bytes] at hCL1 ⊢
    rw [eo, ← yb] at hCL1 ⊢
    have hm1 := (w _ rfl).2
    generalize Memory.write8 m (E.out + BitVec.ofNat 64 (k + i)) (E.y.getD (k + i) 0) = m1
      at hm1 hCL1 ⊢
    -- 118: add x0, x0, #1
    refine Reach.mk hrun (fE hE hCL1 118 _ _ rfl rfl) ?_
    rw [ex_add_imm _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h0]
    rw [show BitVec.ofNat 64 i + (0x001#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 (i + 1)
      from by rw [BitVec.ofNat_add]; rfl]
    -- 119: strb w2, [x3, #400]
    have eb : E.c + BitVec.ofNat 64 (m0 + i) + 0x190#64 = E.c + BitVec.ofNat 64 (400 + m0 + i) := by
      rw [show (0x190#64 : BitVec 64) = BitVec.ofNat 64 400 from rfl, add_add_ofNat]
      congr 2; omega
    have s := hm1.w8 (400 + m0 + i) (by rw [splice_length _ _ _ (by rw [hsi]; omega)]; omega)
      (E.y.getD (k + i) 0)
    have esp : AesGcmFw.splice (AesGcmFw.splice cb2 (400 + m0) (sl E.y k i)) (400 + m0 + i)
        [E.y.getD (k + i) 0] = AesGcmFw.splice cb2 (400 + m0) (sl E.y k (i + 1)) := by
      rw [take_snoc' _ _ _ (by omega)]
      have := splice_snoc cb2 (sl E.y k i) (400 + m0) (E.y.getD (k + i) 0) (by rw [hsi]; omega)
      rwa [hsi] at this
    refine Reach.mkC hrun hCL1 (fE hE hCL1 119 _ _ rfl rfl) ?_
    rw [ex_strb_off _ _ (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      rw [eb]; exact s.1), pc4]
    intro hCL2
    simp (config := { decide := true }) only [mkS_mem, upd_apply, if_false, if_true,
      and_ff_bytes] at hCL2 ⊢
    rw [eb, ← yb] at hCL2 ⊢
    have hm2 := s.2
    rw [esp] at hm2
    generalize Memory.write8 m1 (E.c + BitVec.ofNat 64 (400 + m0 + i)) (E.y.getD (k + i) 0) = m2
      at hm2 hCL2 ⊢
    -- 120: cmp x0, x20
    refine Reach.mk hrun (fE hE hCL2 120 _ _ rfl rfl) ?_
    rw [ex_cmp_reg _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h20]
    -- 121: b.ne
    refine Reach.mk hrun (fE hE hCL2 121 _ _ rfl rfl) ?_
    rw [ex_bcond, ne_cmp]
    have eb2 : (BitVec.ofNat 64 (i + 1) ≠ BitVec.ofNat 64 rem) ↔ i + 1 ≠ rem := by
      rw [Ne, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
      omega
    by_cases hlast : i + 1 = rem
    · rw [if_neg (by rw [decide_eq_true_eq, eb2]; omega), pc4]
      have e1 : k + i + 1 = E.x.length := by omega
      rw [hlast, e1] at hm2
      refine hc _ _ _ hCL2 ?_ ?_ ?_ hm2
      · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      · simp (config := { decide := true }) only [upd_apply, if_false, if_true, h19]
      · simp (config := { decide := true }) only [upd_apply, if_false, if_true, h23]
    · rw [if_pos (by rw [decide_eq_true_eq, eb2]; exact hlast),
        AesGcm128.A.br_to _ _ _ 62240 (by rfl)]
      rw [show k + i + 1 = k + (i + 1) by omega] at hm2
      refine ih (i + 1) (by omega) (by omega) sb _ _ m2 v Q hrun hCL2 hv ?_ ?_ ?_ ?_ ?_ ?_ ?_ hm2
        (fun r' ps' m' hCL' h1' h19' h23' hm' => hc r' ps' m' hCL' (by
          rw [h1']; simp (config := { decide := true }) only [upd_apply, if_false, if_true])
          h19' h23' hm')
      all_goals
        simp (config := { decide := true }) only [upd_apply, if_false, if_true, h19, h20, h21, h22,
          h23, h25]

/-- From `ldr x3, [x19, #384]`: the trailing `1 … 15` bytes, then the return. -/
theorem e_tail {E : Env} (hE : E.Ok) {k m0 : Nat} {cb : List (BitVec 8)}
    (h : Bd E E.y k m0 cb) (h1 : 1 ≤ E.x.length - k) (h2 : E.x.length - k ≤ 15)
    {sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hCL : E.P.CodeLoaded m) (hv : VK E v)
    (hrg : Rg E 22#5 21#5 k r) (h23 : r 23#5 = BitVec.ofNat 64 m0)
    (h24 : r 24#5 = E.ctr (1 + (E.C.length + k) / 16)) (hm : Mem E E.slot cb k m) :
    Reach E.P (mkS sb (E.pl.base + BitVec.ofNat 64 62184) r E.T ps m v) (E.Goal true) := by
  obtain ⟨rem, hrem⟩ : ∃ rem, k + rem = E.x.length := ⟨E.x.length - k, by have := h.hk; omega⟩
  have hl := h.fix.len
  have hm0 : m0 ≤ 16 := by rcases h.m0v with h | h <;> omega
  have h20 : r 20#5 = BitVec.ofNat 64 rem := by
    rw [hrg.x20]; congr 1; omega
  -- 97: ldr x3, [x19, #384]
  have c1 := hm.canRead 384 8 (by omega)
  have v1 := read64_fn hm.readable 384 (by omega) h.fix.block
  have e1 : r 19#5 + 0x180#64 = E.c + BitVec.ofNat 64 384 := by rw [hrg.x19]
  refine Reach.mk hrun (fE hE hCL 97 _ _ rfl rfl) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by rw [e1]; exact c1), e1, v1, pc4]
  -- 98 .. 104
  refine Reach.mk hrun (fE hE hCL 98 _ _ rfl rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fE hE hCL 99 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fE hE hCL 100 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fE hE hCL 101 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  -- 102: add w24, w24, #1
  refine Reach.mk hrun (fE hE hCL 102 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_add_imm32 _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, h24, hrg.x19, hrg.x26]
  rw [show (0x001#12 : BitVec 12).zeroExtend 32 = BitVec.ofNat 32 1 from rfl, ctr_add]
  -- 103: blr x3
  refine Reach.mk hrun (fE hE hCL 103 _ _ rfl rfl) ?_
  rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  refine c_encrypt hE h.fix ?_ ?_ ?_ ?_ hrun hCL hm (fun sf hret hmf => ?_)
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    rfl
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  rw [← mkS_self sf, hret.pc, hret.sp]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  have kp : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → sf.regs.regs j = _ := hret.kept
  have k19 := kp 19#5 (by decide) (by decide)
  have k20 := kp 20#5 (by decide) (by decide)
  have k21 := kp 21#5 (by decide) (by decide)
  have k22 := kp 22#5 (by decide) (by decide)
  have k23 := kp 23#5 (by decide) (by decide)
  have k24 := kp 24#5 (by decide) (by decide)
  have k25 := kp 25#5 (by decide) (by decide)
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, hrg.x19, h20, hrg.xin,
    hrg.xout, h23] at k19 k20 k21 k22 k23 k24 k25
  have hrunf := hret.running
  have hCLf : E.P.CodeLoaded sf.mem := hret.code
  have hvf := Ret.vk hret hv
  generalize sf.regs.regs = rf at *
  generalize sf.pstate = psf
  generalize sf.vregs.regs = vf at *
  generalize sf.mem = mf at *
  -- the context after the call
  generalize hcb1 : AesGcmFw.splice cb 16 (Fips197.encrypt E.key (sl cb 0 16)) = cb1 at hmf
  have hel := encrypt_length E.key E.ks (sl cb 0 16) hE.ks
  have hfix1 : Fixed E cb1 := hcb1 ▸ h.fix.splice _ _ (by rw [hel]; unfold Free; omega)
  have hl1 := hfix1.len
  have yi1 : sl cb1 0 16 = bytesOfBlock (incN (1 + (E.C.length + k) / 16) E.J) := by
    rw [← hcb1, sl_splice_off (by rw [hel]; omega) (by omega)]; exact h.yi
  have ek1 : sl cb1 16 16 = Fips197.encrypt E.key
      (bytesOfBlock (incN (1 + (E.C.length + k) / 16) E.J)) := by
    rw [← hcb1, sl_splice_same _ _ _ _ (by rw [hel]; omega) hel, h.yi]
  -- 104 .. 109
  refine Reach.mk hrunf (fE hE hCLf 104 _ _ rfl rfl) ?_
  rw [ex_sub_imm _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrunf (fE hE hCLf 105 _ _ rfl rfl) ?_
  rw [ex_movz64 _ (by decide), pc4]
  refine Reach.mk hrunf (fE hE hCLf 106 _ _ rfl rfl) ?_
  rw [AesGcm128.B.ex_rev_w _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, k24, k20]
  rw [ctr_trunc E (1 + (1 + (E.C.length + k) / 16))]
  -- 107: str w24, [x19, #12]
  have s := hmf.w32 12 (by omega)
    (brev32 ((incN (1 + (1 + (E.C.length + k) / 16)) E.J).extractLsb' 0 32))
  have e2 : rf 19#5 + 0xc#64 = E.c + BitVec.ofNat 64 12 := by rw [k19]
  refine Reach.mkC hrunf hCLf (fE hE hCLf 107 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_strw _ _ (by decide) (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    rw [e2]; exact s.1), pc4]
  intro hCL1
  simp (config := { decide := true }) only [mkS_mem, upd_apply, if_false, if_true] at hCL1 ⊢
  rw [e2] at hCL1 ⊢
  have etr : (((rev32_64 (((incN (1 + (1 + (E.C.length + k) / 16)) E.J).extractLsb' 0 32).zeroExtend
      64)).truncate 32).zeroExtend 64).truncate 32 =
      brev32 ((incN (1 + (1 + (E.C.length + k) / 16)) E.J).extractLsb' 0 32) := by
    unfold brev32
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [hi, show i < 64 by omega]
  rw [etr] at hCL1 ⊢
  have hm1 := s.2
  have yi2 := yi_store cb1 (1 + (E.C.length + k) / 16) (1 + (1 + (E.C.length + k) / 16)) E.J
    (by omega) yi1
  generalize hcb2 : AesGcmFw.splice cb1 12 (leBytes 4
    (brev32 ((incN (1 + (1 + (E.C.length + k) / 16)) E.J).extractLsb' 0 32))) = cb2 at hm1 yi2
  generalize Memory.write32 mf (E.c + BitVec.ofNat 64 12) _ = m1 at hm1 hCL1 ⊢
  have hfix2 : Fixed E cb2 := hcb2 ▸ hfix1.splice _ _ (by rw [leBytes_length]; unfold Free; omega)
  have b4 : 12 + (leBytes 4 (brev32 ((incN (1 + (1 + (E.C.length + k) / 16)) E.J).extractLsb' 0
      32))).length ≤ cb1.length := by rw [leBytes_length]; omega
  have ek2 : sl cb2 16 16 = Fips197.encrypt E.key
      (bytesOfBlock (incN (1 + (E.C.length + k) / 16) E.J)) := by
    rw [← hcb2, sl_splice_off b4 (by rw [leBytes_length]; omega)]; exact ek1
  have keep2 : ∀ a n, (a + n ≤ 12 ∨ 32 ≤ a) → sl cb2 a n = sl cb a n := by
    intro a n hd
    rw [← hcb2, sl_splice_off b4 (by rw [leBytes_length]; omega), ← hcb1,
      sl_splice_off (by rw [hel]; omega) (by rw [hel]; omega)]
  have ares2 : uAt 4 cb2 380 = 0 := by
    rw [← hcb2, uAt_splice_off b4 (by rw [leBytes_length]; omega), ← hcb1,
      uAt_splice_off (by rw [hel]; omega) (by rw [hel]; omega)]
    exact h.ares
  have hm1' : Mem E E.slot (AesGcmFw.splice cb2 (400 + m0) (sl E.y k 0)) (k + 0) m1 := by
    rw [show sl E.y k 0 = [] from rfl, splice_nil]; exact hm1
  refine Reach.mk hrunf (fE hE hCL1 108 _ _ rfl rfl) ?_
  rw [ex_nop, pc4]
  refine Reach.mk hrunf (fE hE hCL1 109 _ _ rfl rfl) ?_
  rw [ex_nop, pc4]
  refine Reach.mk hrunf (fE hE hCL1 110 _ _ rfl rfl) ?_
  rw [ex_nop, pc4]
  refine e_tail_loop hE hfix2 k m0 rem (by omega) hm0 hrem h.al ek2 rem 0 (by omega) (by omega)
    sf _ _ m1 vf _ hrunf hCL1 hvf ?_ ?_ ?_ ?_ ?_ ?_ ?_ hm1' (fun r' ps' m' hCL' hr1 hr19 hr23 hm' => ?_)
  iterate 7
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, k19, k20, k21, k22,
      k23, k25, hrg.x19, BitVec.reduceOfNat, BitVec.reduceSetWidth, BitVec.reduceShiftLeft]
    try rfl
  -- 122, 122
  have e1' : r' 1#5 = BitVec.ofNat 64 (rem - 1) := by
    rw [hr1]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, k20]
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub]
    omega
  refine Reach.mk hrunf (fE hE hCL' 122 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_add_imm32 _ _ (by decide) (by decide), pc4, hr23,
    show (0x001#12 : BitVec 12).zeroExtend 32 = (BitVec.ofNat 64 1).truncate 32 from rfl,
    w32_add_ofNat _ _ (by omega)]
  refine Reach.mk hrunf (fE hE hCL' 123 _ _ rfl rfl) ?_
  rw [ex_add32 _ _ _ (by decide) (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, e1']
  rw [w32_add_ofNat _ _ (by omega), show m0 + 1 + (rem - 1) = m0 + rem by omega]
  -- the store of `mres`
  have hsr : (sl E.y k rem).length = rem := sl_length _ _ _ (by have := hE.yl; omega)
  have hbx : 400 + m0 + (sl E.y k rem).length ≤ cb2.length := by rw [hsr, hfix2.len]; omega
  have keep3 : ∀ a n, a + n ≤ 400 → sl (AesGcmFw.splice cb2 (400 + m0) (sl E.y k rem)) a n =
      sl cb2 a n := fun a n hd => sl_splice_off hbx (by omega)
  have eL : (E.C.length + E.x.length + 15) / 16 = 1 + (E.C.length + k) / 16 := by
    have := h.al; omega
  have pre : PreFinal E (AesGcmFw.splice cb2 (400 + m0) (sl E.y k rem))
      (if true then E.y else E.x) (m0 + rem) := by
    refine ⟨hE.yl, hfix2.splice _ _ (by rw [hsr]; unfold Free; omega), ?_, ?_, by omega, ?_, ?_, ?_,
      ?_⟩
    · rw [keep3 0 16 (by omega), yi2, eL]
    · intro _
      rw [keep3 16 16 (by omega), ek2, eL]
    · have := h.al
      rcases h.m0v with h | h <;> omega
    · intro c; have := h.al; omega
    · rw [uAt_splice_off hbx (by omega)]; exact ares2
    · rw [keep3 64 16 (by omega), keep2 64 16 (by omega)]
      have x1 := xn_splice cb2 (sl E.y k rem) m0 hbx
      rw [hsr] at x1
      rw [x1, keep2 400 m0 (by omega)]
      have := h.pend.append (sl E.y k rem)
      have e : zeroPad16 E.A ++ (E.C ++ E.y.take k) ++ sl E.y k rem =
          zeroPad16 E.A ++ (E.C ++ E.y) := by
        have : sl E.y k rem = E.y.drop k := by
          unfold sl; rw [List.take_of_length_le (by have := hE.yl; simp; omega)]
        rw [this, List.append_assoc, List.append_assoc, List.take_append_drop]
      rwa [e] at this
  refine exit_mres hE true 23#5 (by decide) (exitE23 hE) (epiE hE) (by rfl) hrunf hCL' hvf ?_
    (m0 + rem) ?_ pre hm'
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr19]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    exact w32_toNat _ (by omega)

end AesGcm128.C

end
end

section
section
/-! # `CRYPTO_gcm128_encrypt_ctr32`: the whole blocks, the 3072-byte chunks, and the way to the
tail -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcm128.C

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw Sp80038D Fips197
open AesGcm128.B (sl sl_length sl_splice_ne sl_splice_same uAt_splice_ne read64_uAt read32_uAt
  read64_fn)

/-- The registers at a block boundary. -/
structure BdRE (E : Env) (k m0 : Nat) (r : BitVec 5 → BitVec 64) : Prop where
  rg : Rg E 22#5 21#5 k r
  x23 : r 23#5 = BitVec.ofNat 64 m0
  x24 : r 24#5 = E.ctr (1 + (E.C.length + k) / 16)

/-- The run from a block boundary at the block offset `pc`. -/
def FromE (E : Env) (pc k m0 : Nat) : Prop :=
  ∀ (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
    (v : BitVec 5 → BitVec 128) (cb : List (BitVec 8)), sb.status = .Running → E.P.CodeLoaded m →
    VK E v → Bd E E.y k m0 cb → BdRE E k m0 r → Mem E E.slot cb k m →
    Reach E.P (mkS sb (E.pl.base + BitVec.ofNat 64 pc) r E.T ps m v) (E.Goal true)

/-- `cbz x20, …` at the end: fewer than 16 bytes left. -/
theorem e_96 {E : Env} (hE : E.Ok) {k m0 : Nat} (h2 : E.x.length - k ≤ 15) :
    FromE E 62180 k m0 := by
  intro sb r ps m v cb hrun hCL hv h hr hm
  have hk := h.hk
  have hx := hE.xl
  refine Reach.mk hrun (fE hE hCL 96 _ _ rfl rfl) ?_
  rw [ex_cbz _ (by decide), hr.rg.x20]
  have e : (BitVec.ofNat 64 (E.x.length - k) = 0#64) ↔ E.x.length - k = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod]
    omega
  by_cases hz : E.x.length - k = 0
  · rw [if_pos (e.mpr hz), AesGcm128.A.br_to _ _ _ 62292 (by rfl)]
    have ek : k = E.x.length := by omega
    subst ek
    have hm0 : m0 = 0 := by rcases h.m0v with h | h <;> omega
    refine exit_mres hE true 23#5 (by decide) (exitE23 hE) (epiE hE) (by rfl) hrun hCL hv
      hr.rg.x19 0 (by rw [hr.x23, hm0]; rfl) h.done hm
  · rw [if_neg (fun c => hz (e.mp c)), pc4]
    exact e_tail hE h (by omega) h2 hrun hCL hv hr.rg hr.x23 hr.x24 hm

/-- The whole blocks that remain: `ctr32`, then `GHASH` over the output. -/
theorem e_blocks {E : Env} (hE : E.Ok) {k m0 nb : Nat} (hnb : nb = (E.x.length - k) / 16)
    (h1 : 1 ≤ nb) (h3 : E.x.length - k < 3072)
    {sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {cb : List (BitVec 8)} (hCL : E.P.CodeLoaded m)
    (hv : VK E v) (h : Bd E E.y k m0 cb) (hr : BdRE E k m0 r)
    (h5 : r 5#5 = BitVec.ofNat 64 (16 * nb)) (h27 : r 27#5 = E.c + 64#64)
    (h28 : r 28#5 = E.c + 96#64) (hm : Mem E E.slot cb k m) :
    Reach E.P (mkS sb (E.pl.base + BitVec.ofNat 64 62308) r E.T ps m v) (E.Goal true) := by
  have hk := h.hk
  have hx := hE.xl
  have yl := hE.yl
  have hl := h.fix.len
  have hkn : k + 16 * nb ≤ E.x.length := by omega
  have m00 : m0 = 0 := by rcases h.m0v with h | h <;> omega
  have hsl : (sl E.y k (16 * nb)).length = 16 * nb := sl_length _ _ _ (by omega)
  have lsr : ∀ d : BitVec 64, evalBitfield .W64 .UBFM d (BitVec.ofNat 64 (E.x.length - k)) 4 63 =
      BitVec.ofNat 64 nb := by
    intro d
    have : ∀ y : BitVec 64, evalBitfield .W64 .UBFM d y 4 63 = y >>> 4 := by
      intro y
      have key : (y >>> 4) &&& 1152921504606846975#64 = y >>> 4 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        interval_cases i <;> simp
      simp (config := { decide := true }) [evalBitfield, key]
    rw [this, hnb]
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftRight_eq_div_pow]
    omega
  -- 128: lsr x2, x20, #4
  refine Reach.mk hrun (fE hE hCL 128 _ _ rfl rfl) ?_
  rw [ex_bitfield _ _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.rg.x20, lsr]
  -- 129: stp x2, x5, [sp, #96]
  have hm0 : Mem E (memRegion (E.T + 96#64) 8 ∗ memRegion (E.T + 104#64) 8) cb k m :=
    hm.slot (by
      have := memRegion_split (E.T + 96#64) 8 8 (by omega)
      rwa [show E.T + 96#64 + BitVec.ofNat 64 8 = E.T + 104#64 from by
        rw [BitVec.add_assoc]; rfl] at this)
  obtain ⟨u, w, hm1⟩ : ∃ u w : BitVec 64,
      Mem E (((E.T + 96#64) ↦₆₄ u) ∗ ((E.T + 104#64) ↦₆₄ w)) cb k m := by
    have h1 : m ⊨ memRegion (E.T + 96#64) 8 ∗ (memRegion (E.T + 104#64) 8 ∗ (E.c ↦ₛ cb) ∗
        opensslDebianAesGcmLib.dataInit E.pl ∗ IOAt E.io E.inp E.out E.x E.y E.o k ∗
        bytesIn E.roK E.kp E.ks ∗ Saved E.T E.s0.regs.regs ∗
        memRegion (E.s0.sp - BitVec.ofNat 64 304) 192 ∗ E.R) :=
      Satisfies.of_eq hm0 (by unfold Rest Rest0; ac_rfl)
    have h2 := sat_sep_mono h1 (AesGcm128.A.region_cell (E.T + 96#64))
    rw [sepExists_sepConj, sat_sepExists] at h2
    obtain ⟨u, h2⟩ := h2
    have h3 : m ⊨ memRegion (E.T + 104#64) 8 ∗ (((E.T + 96#64) ↦₆₄ u) ∗ (E.c ↦ₛ cb) ∗
        opensslDebianAesGcmLib.dataInit E.pl ∗ IOAt E.io E.inp E.out E.x E.y E.o k ∗
        bytesIn E.roK E.kp E.ks ∗ Saved E.T E.s0.regs.regs ∗
        memRegion (E.s0.sp - BitVec.ofNat 64 304) 192 ∗ E.R) :=
      Satisfies.of_eq h2 (by ac_rfl)
    have h4 := sat_sep_mono h3 (AesGcm128.A.region_cell (E.T + 104#64))
    rw [sepExists_sepConj, sat_sepExists] at h4
    obtain ⟨w, h4⟩ := h4
    exact ⟨u, w, Satisfies.of_eq h4 (by unfold Rest Rest0; ac_rfl)⟩
  have h1' : m ⊨ ((E.T + 96#64) ↦₆₄ u) ∗ ((E.T + 104#64) ↦₆₄ w) ∗ ((E.c ↦ₛ cb) ∗
      opensslDebianAesGcmLib.dataInit E.pl ∗ IOAt E.io E.inp E.out E.x E.y E.o k ∗
      bytesIn E.roK E.kp E.ks ∗ Saved E.T E.s0.regs.regs ∗
      memRegion (E.s0.sp - BitVec.ofNat 64 304) 192 ∗ E.R) :=
    Satisfies.of_eq hm1 (by unfold Rest Rest0; ac_rfl)
  have s := AesGcm128.A.stp_pair (a := E.T + 96#64) (b := E.T + 104#64) h1'
    (by rw [BitVec.add_assoc]; rfl) (BitVec.ofNat 64 nb) (BitVec.ofNat 64 (16 * nb))
  refine Reach.mkC hrun hCL (fE hE hCL 129 _ _ rfl rfl) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ hE.al
    (by rw [show (0x60#64 : BitVec 64) = 96#64 from rfl]; exact s.1)
    (by rw [show (0x60#64 : BitVec 64) = 96#64 from rfl]; exact s.2.1), pc4]
  intro hCL1
  simp (config := { decide := true }) only [mkS_mem, upd_apply, if_false, if_true, h5] at hCL1 ⊢
  rw [show (0x60#64 : BitVec 64) = 96#64 from rfl] at hCL1 ⊢
  have hm2 : Mem E (((E.T + 96#64) ↦₆₄ BitVec.ofNat 64 nb) ∗
      ((E.T + 104#64) ↦₆₄ BitVec.ofNat 64 (16 * nb))) cb k
      ((m.write64 (E.T + 96#64) (BitVec.ofNat 64 nb)).write64 (E.T + 96#64 + 8#64)
        (BitVec.ofNat 64 (16 * nb))) :=
    Satisfies.of_eq s.2.2 (by unfold Rest Rest0; ac_rfl)
  generalize (m.write64 (E.T + 96#64) (BitVec.ofNat 64 nb)).write64 (E.T + 96#64 + 8#64)
    (BitVec.ofNat 64 (16 * nb)) = m1 at hm2 hCL1 ⊢
  refine Reach.mk hrun (fE hE hCL1 130 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fE hE hCL1 131 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fE hE hCL1 132 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fE hE hCL1 133 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  -- 134: blr x25 (ctr32)
  refine Reach.mk hrun (fE hE hCL1 134 _ _ rfl rfl) ?_
  rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  refine c_ctr32 hE h.fix nb h1 hkn h.al h.yi ?_ ?_ ?_ ?_ ?_ ?_ hrun hCL1 hm2
    (fun sf hret hmf => ?_)
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.rg.x25]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.rg.xin]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.rg.xout]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    rw [BitVec.toNat_ofNat]; omega
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.rg.x26]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.rg.x19]
  rw [← mkS_self sf, hret.pc, hret.sp]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  have kp : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → sf.regs.regs j = _ := hret.kept
  have k19 := kp 19#5 (by decide) (by decide)
  have k20 := kp 20#5 (by decide) (by decide)
  have k21 := kp 21#5 (by decide) (by decide)
  have k22 := kp 22#5 (by decide) (by decide)
  have k23 := kp 23#5 (by decide) (by decide)
  have k24 := kp 24#5 (by decide) (by decide)
  have k25 := kp 25#5 (by decide) (by decide)
  have k26 := kp 26#5 (by decide) (by decide)
  have k27 := kp 27#5 (by decide) (by decide)
  have k28 := kp 28#5 (by decide) (by decide)
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.rg.x19, hr.rg.x20,
    hr.rg.xin, hr.rg.xout, hr.x23, hr.x24, hr.rg.x25, hr.rg.x26, h27, h28]
    at k19 k20 k21 k22 k23 k24 k25 k26 k27 k28
  have hrunsf := hret.running
  have hCLsf : E.P.CodeLoaded sf.mem := hret.code
  have hvsf := Ret.vk hret hv
  generalize sf.regs.regs = rsf at *
  generalize sf.pstate = pssf
  generalize sf.vregs.regs = vsf at *
  generalize sf.mem = msf at *
  -- 135: ldp x2, x5, [sp, #96]
  have h2' : msf ⊨ ((E.T + 96#64) ↦₆₄ BitVec.ofNat 64 nb) ∗
      ((E.T + 104#64) ↦₆₄ BitVec.ofNat 64 (16 * nb)) ∗ ((E.c ↦ₛ cb) ∗
      opensslDebianAesGcmLib.dataInit E.pl ∗ IOAt E.io E.inp E.out E.x E.y E.o (k + 16 * nb) ∗
      bytesIn E.roK E.kp E.ks ∗ Saved E.T E.s0.regs.regs ∗
      memRegion (E.s0.sp - BitVec.ofNat 64 304) 192 ∗ E.R) :=
    Satisfies.of_eq hmf (by unfold Rest Rest0; ac_rfl)
  have lp := AesGcm128.A.ldp_pair (a := E.T + 96#64) (b := E.T + 104#64) h2'
    (by rw [BitVec.add_assoc]; rfl)
  refine Reach.mk hrunsf (fE hE hCLsf 135 _ _ rfl rfl) ?_
  rw [ex_ldp64_sp _ _ (by decide) (by decide) _ hE.al
    (by rw [show (0x60#64 : BitVec 64) = 96#64 from rfl]; exact lp.1)
    (by rw [show (0x60#64 : BitVec 64) = 96#64 from rfl]; exact lp.2.1),
    show (0x60#64 : BitVec 64) = 96#64 from rfl, lp.2.2.1, lp.2.2.2, pc4]
  refine Reach.mk hrunsf (fE hE hCLsf 136 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  -- 137: ldr x4, [x19, #360]
  have c1 := hmf.canRead 360 8 (by omega)
  have v1 := read64_fn hmf.readable 360 (by omega) h.fix.ghash
  have e1 : rsf 19#5 + 0x168#64 = E.c + BitVec.ofNat 64 360 := by rw [k19]
  refine Reach.mk hrunsf (fE hE hCLsf 137 _ _ rfl rfl) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    rw [e1]; exact c1), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  rw [e1, v1]
  -- 138: str x5, [sp, #96]
  have h3' : msf ⊨ ((E.T + 96#64) ↦₆₄ BitVec.ofNat 64 nb) ∗
      (((E.T + 104#64) ↦₆₄ BitVec.ofNat 64 (16 * nb)) ∗ (E.c ↦ₛ cb) ∗
      opensslDebianAesGcmLib.dataInit E.pl ∗ IOAt E.io E.inp E.out E.x E.y E.o (k + 16 * nb) ∗
      bytesIn E.roK E.kp E.ks ∗ Saved E.T E.s0.regs.regs ∗
      memRegion (E.s0.sp - BitVec.ofNat 64 304) 192 ∗ E.R) :=
    Satisfies.of_eq h2' (by ac_rfl)
  have sw := (sat64_read h3').2.2
  have s3 := sat64_write h3' (BitVec.ofNat 64 (16 * nb))
  refine Reach.mkC hrunsf hCLsf (fE hE hCLsf 138 _ _ rfl rfl) ?_
  rw [ex_str64_sp _ (by decide) _ hE.al
    (by rw [show (0x60#64 : BitVec 64) = 96#64 from rfl]; exact sw), pc4]
  intro hCL3
  simp (config := { decide := true }) only [mkS_mem, upd_apply, if_false, if_true] at hCL3 ⊢
  rw [show (0x60#64 : BitVec 64) = 96#64 from rfl] at hCL3 ⊢
  have hm3 : Mem E (((E.T + 96#64) ↦₆₄ BitVec.ofNat 64 (16 * nb)) ∗
      ((E.T + 104#64) ↦₆₄ BitVec.ofNat 64 (16 * nb))) cb (k + 16 * nb)
      (msf.write64 (E.T + 96#64) (BitVec.ofNat 64 (16 * nb))) :=
    Satisfies.of_eq s3 (by unfold Rest Rest0; ac_rfl)
  generalize msf.write64 (E.T + 96#64) (BitVec.ofNat 64 (16 * nb)) = m3 at hm3 hCL3 ⊢
  -- 139: add w24, w24, w2
  refine Reach.mk hrunsf (fE hE hCL3 139 _ _ rfl rfl) ?_
  rw [ex_add32 _ _ _ (by decide) (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, k24]
  rw [show (BitVec.ofNat 64 nb).truncate 32 = BitVec.ofNat 32 nb from by
    apply BitVec.eq_of_toNat_eq; simp, ctr_add]
  -- 140: add x22, x22, x5
  refine Reach.mk hrunsf (fE hE hCL3 140 _ _ rfl rfl) ?_
  rw [ex_add_shift0 _ _ _ (by decide) (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, k22]
  -- 141: rev w0, w24
  refine Reach.mk hrunsf (fE hE hCL3 141 _ _ rfl rfl) ?_
  rw [AesGcm128.B.ex_rev_w _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  -- 142: str w0, [x19, #12]
  obtain ⟨cw, cb1, hm4, hfix1, yi1, ksl, kua⟩ := ctr_store hm3 h.fix _
    (nb + (1 + (E.C.length + k) / 16)) h.yi _ (rev_ctr E (nb + (1 + (E.C.length + k) / 16)))
  refine Reach.mkC hrunsf hCL3 (fE hE hCL3 142 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_strw _ _ (by decide) (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, k19]
    exact cw), pc4]
  intro hCL4
  simp (config := { decide := true }) only [mkS_mem, upd_apply, if_false, if_true, k19] at hCL4 ⊢
  rw [show (0xc#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl] at hCL4 ⊢
  generalize Memory.write32 m3 (E.c + BitVec.ofNat 64 12) _ = m4 at hm4 hCL4 ⊢
  -- 143: sub x20, x20, x5
  refine Reach.mk hrunsf (fE hE hCL4 143 _ _ rfl rfl) ?_
  rw [ex_sub_shift0 _ _ _ (by decide) (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, k20]
  refine Reach.mk hrunsf (fE hE hCL4 144 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrunsf (fE hE hCL4 145 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrunsf (fE hE hCL4 146 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  -- 147: blr x4 (ghash)
  refine Reach.mk hrunsf (fE hE hCL4 147 _ _ rfl rfl) ?_
  rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  refine c_ghash hE hfix1 (E.out + BitVec.ofNat 64 k) (sl E.y k (16 * nb)) (by omega) (by omega)
    ?_ ?_ ?_ ?_ ?_ hrunsf hCL4 (lend_out hE hkn) hm4 (fun sg hret2 hmg => ?_)
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, k27]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, k28]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, k21]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    rw [hsl, BitVec.toNat_ofNat]; omega
  rw [← mkS_self sg, hret2.pc, hret2.sp]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  have qp : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → sg.regs.regs j = _ := hret2.kept
  have q19 := qp 19#5 (by decide) (by decide)
  have q20 := qp 20#5 (by decide) (by decide)
  have q21 := qp 21#5 (by decide) (by decide)
  have q22 := qp 22#5 (by decide) (by decide)
  have q23 := qp 23#5 (by decide) (by decide)
  have q24 := qp 24#5 (by decide) (by decide)
  have q25 := qp 25#5 (by decide) (by decide)
  have q26 := qp 26#5 (by decide) (by decide)
  have q27 := qp 27#5 (by decide) (by decide)
  have q28 := qp 28#5 (by decide) (by decide)
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, k19, k20, k21, k22,
    k23, k24, k25, k26, k27, k28]
    at q19 q20 q21 q22 q23 q24 q25 q26 q27 q28
  have hrunsg := hret2.running
  have hCLsg : E.P.CodeLoaded sg.mem := hret2.code
  have hvsg := Ret.vk hret2 hvsf
  generalize sg.regs.regs = rsg at *
  generalize sg.pstate = pssg
  generalize sg.vregs.regs = vsg at *
  generalize sg.mem = msg at *
  generalize hcb2 : AesGcmFw.splice cb1 64 (ghashFrom E.H (sl cb1 64 16) (sl E.y k (16 * nb))) = cb2
    at hmg
  have hgl := ghashFrom_length E.H (sl cb1 64 16) (sl E.y k (16 * nb))
  have l1 := hfix1.len
  have b64 : 64 + (ghashFrom E.H (sl cb1 64 16) (sl E.y k (16 * nb))).length ≤ cb1.length := by
    rw [hgl]; omega
  have hfix2 : Fixed E cb2 := hcb2 ▸ hfix1.splice _ _ (by rw [hgl]; unfold Free; omega)
  have yi2 : sl cb2 0 16 = bytesOfBlock (incN (nb + (1 + (E.C.length + k) / 16)) E.J) := by
    rw [← hcb2, sl_splice_off b64 (by omega)]; exact yi1
  have xi2 : sl cb2 64 16 = ghashFrom E.H (sl cb 64 16) (sl E.y k (16 * nb)) := by
    rw [← hcb2, sl_splice_same _ _ _ _ b64 hgl, ksl 64 16 (by omega)]
  have ares2 : uAt 4 cb2 380 = 0 := by
    rw [← hcb2, uAt_splice_off b64 (by omega), kua 380 4 (by omega)]; exact h.ares
  -- 148: ldr x5, [sp, #96]
  have h4' : msg ⊨ ((E.T + 96#64) ↦₆₄ BitVec.ofNat 64 (16 * nb)) ∗
      (((E.T + 104#64) ↦₆₄ BitVec.ofNat 64 (16 * nb)) ∗ (E.c ↦ₛ cb2) ∗
      opensslDebianAesGcmLib.dataInit E.pl ∗ IOAt E.io E.inp E.out E.x E.y E.o (k + 16 * nb) ∗
      bytesIn E.roK E.kp E.ks ∗ Saved E.T E.s0.regs.regs ∗
      memRegion (E.s0.sp - BitVec.ofNat 64 304) 192 ∗ E.R) :=
    Satisfies.of_eq hmg (by unfold Rest Rest0; ac_rfl)
  have rd := sat64_read h4'
  have hm5 : Mem E E.slot cb2 (k + 16 * nb) msg := hmg.slot (by
    refine Entails.trans (sepConj_mono (AesGcm128.A.cell_region _ _)
      (AesGcm128.A.cell_region _ _)) ?_
    exact memRegion_merge (E.T + 96#64) (E.T + 104#64) 8 8
      (by rw [BitVec.add_assoc]; rfl) (by omega) (by omega))
  refine Reach.mk hrunsg (fE hE hCLsg 148 _ _ rfl rfl) ?_
  rw [ex_ldr64_sp _ (by decide) _ hE.al
    (by rw [show (0x60#64 : BitVec 64) = 96#64 from rfl]; exact rd.2.1),
    show (0x60#64 : BitVec 64) = 96#64 from rfl, rd.1, pc4]
  -- 149: add x21, x21, x5
  refine Reach.mk hrunsg (fE hE hCLsg 149 _ _ rfl rfl) ?_
  rw [ex_add_shift0 _ _ _ (by decide) (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, q21]
  -- 150: b
  refine Reach.mk hrunsg (fE hE hCLsg 150 _ _ rfl rfl) ?_
  rw [ex_b, AesGcm128.A.br_to _ _ _ 62180 (by rfl)]
  have e2 : 1 + (E.C.length + (k + 16 * nb)) / 16 = nb + (1 + (E.C.length + k) / 16) := by omega
  refine e_96 hE (k := k + 16 * nb) (m0 := m0) (by omega) _ _ _ _ _ cb2 hrunsg hCLsg hvsg ?_ ?_ hm5
  · refine ⟨hkn, by have := h.al; omega, h.cl, hfix2, by rw [e2]; exact yi2, Or.inl m00, ares2, ?_⟩
    rw [xi2, m00]
    have p := h.pend
    rw [m00] at p
    have p' := p.absorb (sl E.y k (16 * nb)) (by omega)
    have e : zeroPad16 E.A ++ (E.C ++ E.y.take k) ++ sl E.y k (16 * nb) =
        zeroPad16 E.A ++ (E.C ++ E.y.take (k + 16 * nb)) := by
      rw [take_add_slice E.y k (16 * nb)]; simp only [List.append_assoc]
    rw [e] at p'
    exact p'
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, q19, q20, q22, q23,
        q24, q25, q26]
    all_goals first
      | exact add_add_ofNat _ _ _
      | (rw [e2])
      | (apply BitVec.eq_of_toNat_eq
         simp [BitVec.toNat_sub]
         omega)

/-- `ands x5, x20, #-16`: whole blocks remain, or only the tail. -/
theorem e_94 {E : Env} (hE : E.Ok) {k m0 : Nat} (h3 : E.x.length - k < 3072) :
    FromE E 62172 k m0 := by
  intro sb r ps m v cb hrun hCL hv h hr hm
  have hk := h.hk
  have hx := hE.xl
  have e5 : BitVec.ofNat 64 (E.x.length - k) &&& 0xfffffffffffffff0#64 =
      BitVec.ofNat 64 (16 * ((E.x.length - k) / 16)) := by
    have m16 : ∀ y : BitVec 64, y &&& 0xfffffffffffffff0#64 = (y >>> 4) <<< 4 := by
      intro y
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      interval_cases i <;> simp
    rw [m16]
    apply BitVec.eq_of_toNat_eq
    simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    omega
  refine Reach.mk hrun (fE hE hCL 94 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_ands64 _ _ (by decide) (by decide), pc4, hr.rg.x20, e5]
  refine Reach.mk hrun (fE hE hCL 95 _ _ rfl rfl) ?_
  rw [ex_bcond]
  have cnd : ∀ y : BitVec 64, ConditionHolds CondCode.NE
      ({ n := y.msb, z := y == 0#64, c := false, v := false } : PState) = !(y == 0#64) :=
    fun _ => rfl
  rw [cnd]
  have ez : (BitVec.ofNat 64 (16 * ((E.x.length - k) / 16)) == 0#64) = true ↔
      (E.x.length - k) / 16 = 0 := by
    rw [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod]
    omega
  have hr' : ∀ y : BitVec 64, BdRE E k m0 (upd r 5#5 y) := by
    intro y
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    · exact hr.rg.x19
    · exact hr.rg.x20
    · exact hr.rg.xin
    · exact hr.rg.xout
    · exact hr.rg.x25
    · exact hr.rg.x26
    · exact hr.x23
    · exact hr.x24
  by_cases hz : (E.x.length - k) / 16 = 0
  · rw [if_neg (by rw [ez.mpr hz]; decide), pc4]
    exact e_96 hE (by omega) _ _ _ _ _ cb hrun hCL hv h (hr' _) hm
  · have : (BitVec.ofNat 64 (16 * ((E.x.length - k) / 16)) == 0#64) = false := by
      rw [Bool.eq_false_iff]; exact fun c => hz (ez.mp c)
    rw [if_pos (by rw [this]; decide), AesGcm128.A.br_to _ _ _ 62300 (by rfl)]
    -- 126, 127
    refine Reach.mk hrun (fE hE hCL 126 _ _ rfl rfl) ?_
    rw [ex_add_imm _ _ (by decide) (by decide), pc4]
    refine Reach.mk hrun (fE hE hCL 127 _ _ rfl rfl) ?_
    rw [ex_add_imm _ _ (by decide) (by decide), pc4]
    refine e_blocks hE (nb := (E.x.length - k) / 16) rfl (by omega) h3 hrun hCL hv h ?_ ?_ ?_ ?_ hm
    · have b := hr' (BitVec.ofNat 64 (16 * ((E.x.length - k) / 16)))
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      all_goals
        simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      · exact hr.rg.x19
      · exact hr.rg.x20
      · exact hr.rg.xin
      · exact hr.rg.xout
      · exact hr.rg.x25
      · exact hr.rg.x26
      · exact hr.x23
      · exact hr.x24
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.rg.x19]
      rfl
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.rg.x19]
      rfl

end AesGcm128.C

end
end

section
section
/-! # `CRYPTO_gcm128_encrypt_ctr32`: the 3072-byte chunks -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcm128.C

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw Sp80038D Fips197
open AesGcm128.B (sl sl_length sl_splice_ne sl_splice_same uAt_splice_ne read64_uAt read32_uAt
  read64_fn)

/-- One chunk: from the head of the loop to the loop test's two targets. -/
theorem e_chunk_step {E : Env} (hE : E.Ok) {k : Nat} (h3 : 3072 ≤ E.x.length - k)
    {sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {cb : List (BitVec 8)} (hCL : E.P.CodeLoaded m)
    (hv : VK E v) (h : Bd E E.y k 0 cb) (hr : BdRE E k 0 r) (h27 : r 27#5 = E.c + 64#64)
    (h28 : r 28#5 = E.c + 96#64) (hm : Mem E E.slot cb k m)
    (hc : ∀ (sb' : State) (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory)
      (v' : BitVec 5 → BitVec 128) (cb' : List (BitVec 8)), sb'.status = .Running →
      E.P.CodeLoaded m' → VK E v' → Bd E E.y (k + 3072) 0 cb' → BdRE E (k + 3072) 0 r' →
      r' 27#5 = E.c + 64#64 → r' 28#5 = E.c + 96#64 → Mem E E.slot cb' (k + 3072) m' →
      Reach E.P (mkS sb' (E.pl.base + BitVec.ofNat 64
        (if 3072 ≤ E.x.length - (k + 3072) then 62092 else 62172)) r' E.T ps' m' v') (E.Goal true)) :
    Reach E.P (mkS sb (E.pl.base + BitVec.ofNat 64 62092) r E.T ps m v) (E.Goal true) := by
  have hk := h.hk
  have hx := hE.xl
  have yl := hE.yl
  have hl := h.fix.len
  have hkn : k + 16 * 192 ≤ E.x.length := by omega
  have hsl : (sl E.y k (16 * 192)).length = 16 * 192 := sl_length _ _ _ (by omega)
  refine Reach.mk hrun (fE hE hCL 74 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fE hE hCL 75 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fE hE hCL 76 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fE hE hCL 77 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fE hE hCL 78 _ _ rfl rfl) ?_
  rw [ex_movz64 _ (by decide), pc4]
  -- 79: blr x25 (ctr32)
  refine Reach.mk hrun (fE hE hCL 79 _ _ rfl rfl) ?_
  rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  refine c_ctr32 hE h.fix 192 (by omega) hkn h.al h.yi ?_ ?_ ?_ ?_ ?_ ?_ hrun hCL hm
    (fun sf hret hmf => ?_)
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.rg.x25]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.rg.xin]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.rg.xout]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    try rfl
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.rg.x26]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.rg.x19]
  rw [← mkS_self sf, hret.pc, hret.sp]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  have kp : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → sf.regs.regs j = _ := hret.kept
  have k19 := kp 19#5 (by decide) (by decide)
  have k20 := kp 20#5 (by decide) (by decide)
  have k21 := kp 21#5 (by decide) (by decide)
  have k22 := kp 22#5 (by decide) (by decide)
  have k23 := kp 23#5 (by decide) (by decide)
  have k24 := kp 24#5 (by decide) (by decide)
  have k25 := kp 25#5 (by decide) (by decide)
  have k26 := kp 26#5 (by decide) (by decide)
  have k27 := kp 27#5 (by decide) (by decide)
  have k28 := kp 28#5 (by decide) (by decide)
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.rg.x19, hr.rg.x20,
    hr.rg.xin, hr.rg.xout, hr.x23, hr.x24, hr.rg.x25, hr.rg.x26, h27, h28]
    at k19 k20 k21 k22 k23 k24 k25 k26 k27 k28
  have hrunsf := hret.running
  have hCLsf : E.P.CodeLoaded sf.mem := hret.code
  have hvsf := Ret.vk hret hv
  generalize sf.regs.regs = rsf at *
  generalize sf.pstate = pssf
  generalize sf.vregs.regs = vsf at *
  generalize sf.mem = msf at *
  -- 80: ldr x4, [x19, #360]
  have c1 := hmf.canRead 360 8 (by omega)
  have v1 := read64_fn hmf.readable 360 (by omega) h.fix.ghash
  have e1 : rsf 19#5 + 0x168#64 = E.c + BitVec.ofNat 64 360 := by rw [k19]
  refine Reach.mk hrunsf (fE hE hCLsf 80 _ _ rfl rfl) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by rw [e1]; exact c1), e1, v1, pc4]
  -- 81: add w24, w24, #192
  refine Reach.mk hrunsf (fE hE hCLsf 81 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_add_imm32 _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, k24]
  rw [show (0x0c0#12 : BitVec 12).zeroExtend 32 = BitVec.ofNat 32 192 from rfl, ctr_add]
  -- 82: rev w0, w24
  refine Reach.mk hrunsf (fE hE hCLsf 82 _ _ rfl rfl) ?_
  rw [AesGcm128.B.ex_rev_w _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  -- 83: str w0, [x19, #12]
  obtain ⟨cw, cb1, hm4, hfix1, yi1, ksl, kua⟩ := ctr_store hmf h.fix _
    (192 + (1 + (E.C.length + k) / 16)) h.yi _ (rev_ctr E (192 + (1 + (E.C.length + k) / 16)))
  refine Reach.mkC hrunsf hCLsf (fE hE hCLsf 83 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_strw _ _ (by decide) (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, k19]
    exact cw), pc4]
  intro hCL4
  simp (config := { decide := true }) only [mkS_mem, upd_apply, if_false, if_true, k19] at hCL4 ⊢
  rw [show (0xc#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl] at hCL4 ⊢
  generalize Memory.write32 msf (E.c + BitVec.ofNat 64 12) _ = m4 at hm4 hCL4 ⊢
  refine Reach.mk hrunsf (fE hE hCL4 84 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  -- 85: sub x20, x20, #3072
  refine Reach.mk hrunsf (fE hE hCL4 85 _ _ rfl rfl) ?_
  rw [ex_sub_imm _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, k20]
  refine Reach.mk hrunsf (fE hE hCL4 86 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrunsf (fE hE hCL4 87 _ _ rfl rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, k21]
  refine Reach.mk hrunsf (fE hE hCL4 88 _ _ rfl rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, k22]
  refine Reach.mk hrunsf (fE hE hCL4 89 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrunsf (fE hE hCL4 90 _ _ rfl rfl) ?_
  rw [ex_movz64 _ (by decide), pc4]
  -- 91: blr x4 (ghash)
  refine Reach.mk hrunsf (fE hE hCL4 91 _ _ rfl rfl) ?_
  rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  refine c_ghash hE hfix1 (E.out + BitVec.ofNat 64 k) (sl E.y k (16 * 192)) (by omega) (by omega)
    ?_ ?_ ?_ ?_ ?_ hrunsf hCL4 (lend_out hE hkn) hm4 (fun sg hret2 hmg => ?_)
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, k27]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, k28]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, k21]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    rw [hsl]; rfl
  rw [← mkS_self sg, hret2.pc, hret2.sp]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  have qp : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → sg.regs.regs j = _ := hret2.kept
  have q19 := qp 19#5 (by decide) (by decide)
  have q20 := qp 20#5 (by decide) (by decide)
  have q21 := qp 21#5 (by decide) (by decide)
  have q22 := qp 22#5 (by decide) (by decide)
  have q23 := qp 23#5 (by decide) (by decide)
  have q24 := qp 24#5 (by decide) (by decide)
  have q25 := qp 25#5 (by decide) (by decide)
  have q26 := qp 26#5 (by decide) (by decide)
  have q27 := qp 27#5 (by decide) (by decide)
  have q28 := qp 28#5 (by decide) (by decide)
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, k19, k20, k21, k22,
    k23, k24, k25, k26, k27, k28]
    at q19 q20 q21 q22 q23 q24 q25 q26 q27 q28
  have hrunsg := hret2.running
  have hCLsg : E.P.CodeLoaded sg.mem := hret2.code
  have hvsg := Ret.vk hret2 hvsf
  generalize sg.regs.regs = rsg at *
  generalize sg.pstate = pssg
  generalize sg.vregs.regs = vsg at *
  generalize sg.mem = msg at *
  generalize hcb2 : AesGcmFw.splice cb1 64 (ghashFrom E.H (sl cb1 64 16) (sl E.y k (16 * 192))) = cb2
    at hmg
  have hgl := ghashFrom_length E.H (sl cb1 64 16) (sl E.y k (16 * 192))
  have l1 := hfix1.len
  have b64 : 64 + (ghashFrom E.H (sl cb1 64 16) (sl E.y k (16 * 192))).length ≤ cb1.length := by
    rw [hgl]; omega
  have hfix2 : Fixed E cb2 := hcb2 ▸ hfix1.splice _ _ (by rw [hgl]; unfold Free; omega)
  have yi2 : sl cb2 0 16 = bytesOfBlock (incN (192 + (1 + (E.C.length + k) / 16)) E.J) := by
    rw [← hcb2, sl_splice_off b64 (by omega)]; exact yi1
  have xi2 : sl cb2 64 16 = ghashFrom E.H (sl cb 64 16) (sl E.y k (16 * 192)) := by
    rw [← hcb2, sl_splice_same _ _ _ _ b64 hgl, ksl 64 16 (by omega)]
  have ares2 : uAt 4 cb2 380 = 0 := by
    rw [← hcb2, uAt_splice_off b64 (by omega), kua 380 4 (by omega)]; exact h.ares
  -- 92: cmp x20, #0xbff
  refine Reach.mk hrunsg (fE hE hCLsg 92 _ _ rfl rfl) ?_
  rw [ex_cmp_imm _ (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, q20]
  have e20 : BitVec.ofNat 64 (E.x.length - k) - (0xc00#12 : BitVec 12).zeroExtend 64 =
      BitVec.ofNat 64 (E.x.length - (k + 3072)) := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_sub]
    omega
  rw [e20]
  -- 93: b.hi
  refine Reach.mk hrunsg (fE hE hCLsg 93 _ _ rfl rfl) ?_
  rw [ex_bcond, hi_cmp]
  have cond : decide (((0xbff#12 : BitVec 12).zeroExtend 64).toNat <
      (BitVec.ofNat 64 (E.x.length - (k + 3072))).toNat) =
      decide (3072 ≤ E.x.length - (k + 3072)) := by
    rw [decide_eq_decide, BitVec.toNat_ofNat]
    simp
    omega
  rw [cond]
  have epc : ∀ (b : BitVec 64) (n : Nat), n = 62168 →
      (if decide (3072 ≤ E.x.length - (k + 3072)) = true
        then b + BitVec.ofNat 64 n + 0xffffffffffffffb4#64
        else b + BitVec.ofNat 64 n + 4#64) =
      b + BitVec.ofNat 64 (if 3072 ≤ E.x.length - (k + 3072) then 62092 else 62172) := by
    intro b n hn
    subst hn
    by_cases c : 3072 ≤ E.x.length - (k + 3072)
    · rw [if_pos (decide_eq_true c), if_pos c, AesGcm128.A.br_to _ _ _ 62092 (by rfl)]
    · rw [if_neg (by rw [decide_eq_true_eq]; exact c), if_neg c, pc4]
  rw [epc _ _ (by rfl)]
  have e2 : 1 + (E.C.length + (k + 3072)) / 16 = 192 + (1 + (E.C.length + k) / 16) := by omega
  refine hc _ _ _ _ _ cb2 hrunsg hCLsg hvsg ?_ ?_ ?_ ?_ hmg
  · refine ⟨by omega, by have := h.al; omega, h.cl, hfix2, by rw [e2]; exact yi2, Or.inl rfl,
      ares2, ?_⟩
    rw [xi2]
    have p := h.pend
    have p' := p.absorb (sl E.y k (16 * 192)) (by omega)
    have e : zeroPad16 E.A ++ (E.C ++ E.y.take k) ++ sl E.y k (16 * 192) =
        zeroPad16 E.A ++ (E.C ++ E.y.take (k + 3072)) := by
      rw [take_add_slice E.y k 3072]; simp only [List.append_assoc]
    rw [e] at p'
    exact p'
  · refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, q19, q20, q21, q22,
        q23, q24, q25, q26]
    all_goals first
      | exact e20
      | (rw [show (0xc00#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 3072 from rfl,
          add_add_ofNat])
      | (rw [e2])
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, q27]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, q28]

theorem e_chunk {E : Env} (hE : E.Ok) :
    ∀ (n k : Nat), E.x.length - k = n → 3072 ≤ n →
    ∀ (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState) (m : Memory)
      (v : BitVec 5 → BitVec 128) (cb : List (BitVec 8)), sb.status = .Running → E.P.CodeLoaded m →
      VK E v → Bd E E.y k 0 cb → BdRE E k 0 r → r 27#5 = E.c + 64#64 → r 28#5 = E.c + 96#64 →
      Mem E E.slot cb k m →
      Reach E.P (mkS sb (E.pl.base + BitVec.ofNat 64 62092) r E.T ps m v) (E.Goal true) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hn h3 sb r ps m v cb hrun hCL hv h hr h27 h28 hm
    refine e_chunk_step hE (k := k) (by omega) hrun hCL hv h hr h27 h28 hm
      (fun sb' r' ps' m' v' cb' hrun' hCL' hv' h' hr' h27' h28' hm' => ?_)
    by_cases c : 3072 ≤ E.x.length - (k + 3072)
    · rw [if_pos c]
      exact ih (E.x.length - (k + 3072)) (by omega) (k + 3072) rfl c sb' r' ps' m' v' cb' hrun'
        hCL' hv' h' hr' h27' h28' hm'
    · rw [if_neg c]
      exact e_94 hE (by omega) sb' r' ps' m' v' cb' hrun' hCL' hv' h' hr' hm'

/-- After the `Xn` flush: `x28`, `x27`, and the chunk loop if enough remains. -/
theorem e_70 {E : Env} (hE : E.Ok) {k m0 : Nat} : FromE E 62076 k m0 := by
  intro sb r ps m v cb hrun hCL hv h hr hm
  have hx := hE.xl
  refine Reach.mk hrun (fE hE hCL 70 _ _ rfl rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fE hE hCL 71 _ _ rfl rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fE hE hCL 72 _ _ rfl rfl) ?_
  rw [ex_cmp_imm _ (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, hr.rg.x20, hr.rg.x19]
  refine Reach.mk hrun (fE hE hCL 73 _ _ rfl rfl) ?_
  rw [ex_bcond, ls_cmp]
  have cond : decide ((BitVec.ofNat 64 (E.x.length - k)).toNat ≤
      ((0xbff#12 : BitVec 12).zeroExtend 64).toNat) = decide (E.x.length - k < 3072) := by
    rw [decide_eq_decide, BitVec.toNat_ofNat]
    simp
    omega
  rw [cond]
  have hr' : ∀ a b : BitVec 64, BdRE E k m0 (upd (upd r 28#5 a) 27#5 b) := by
    intro a b
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    all_goals
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    · exact hr.rg.x19
    · exact hr.rg.x20
    · exact hr.rg.xin
    · exact hr.rg.xout
    · exact hr.rg.x25
    · exact hr.rg.x26
    · exact hr.x23
    · exact hr.x24
  by_cases c : E.x.length - k < 3072
  · rw [if_pos (decide_eq_true c), AesGcm128.A.br_to _ _ _ 62172 (by rfl)]
    exact e_94 hE c _ _ _ _ _ cb hrun hCL hv h (hr' _ _) hm
  · rw [if_neg (by rw [decide_eq_true_eq]; exact c), pc4]
    have m00 : m0 = 0 := by rcases h.m0v with h | h <;> omega
    subst m00
    refine e_chunk hE _ k rfl (by omega) _ _ _ _ _ cb hrun hCL hv h (hr' _ _) ?_ ?_ hm
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      rfl
    · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      rfl

end AesGcm128.C

end
end

section
section
/-! # `CRYPTO_gcm128_encrypt_ctr32`: completing a partial block left by the previous call -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcm128.C

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw Sp80038D Fips197
open AesGcm128.B (sl sl_length sl_splice_ne sl_splice_same uAt_splice_ne read64_uAt read32_uAt
  read64_fn)

theorem exitE3 {E : Env} (hE : E.Ok) : Fetches E 62504
    [.str .W32 (.gpr 3#5) (.Offset (.gpr 19#5) 0x178#64), .b 0xfffffffffffffda8#64] := by
  intro m hCL i off ins hi hoff
  refine fE hE hCL (177 + i) off ins ?_ (by omega)
  have hl : i < 2 := (List.getElem?_eq_some_iff.mp hi).1
  rw [← hi]
  interval_cases i <;> rfl

/-- The byte loop of the head: `j` bytes of it done. -/
theorem e_head_loop {E : Env} (hE : E.Ok) {cb : List (BitVec 8)} {m0 n : Nat} (h : Hd E m0 n cb)
    (hh : Nat) (h16 : hh ≤ 16 - n) (hx : hh ≤ E.x.length)
    (hmin : hh = 16 - n ∨ hh = E.x.length) :
    ∀ (d j : Nat), j + d = hh → 1 ≤ d → ∀ (sb : State) (r : BitVec 5 → BitVec 64) (ps : PState)
      (m : Memory) (v : BitVec 5 → BitVec 128) (Q : State → Prop), sb.status = .Running →
      E.P.CodeLoaded m → VK E v → r 19#5 = E.c → r 3#5 = BitVec.ofNat 64 (m0 + j) →
      r 23#5 = BitVec.ofNat 64 (n + j) → r 20#5 = BitVec.ofNat 64 (E.x.length - j) →
      r 22#5 = E.inp + BitVec.ofNat 64 j → r 21#5 = E.out + BitVec.ofNat 64 j →
      Mem E E.slot (AesGcmFw.splice cb (400 + m0) (sl E.y 0 j)) j m →
      (∀ (r' : BitVec 5 → BitVec 64) (ps' : PState) (m' : Memory), E.P.CodeLoaded m' →
        (∀ k : BitVec 5, k = 19#5 ∨ k = 24#5 ∨ k = 25#5 ∨ k = 26#5 → r' k = r k) →
        r' 3#5 = BitVec.ofNat 64 (m0 + hh) → r' 23#5 = BitVec.ofNat 64 ((n + hh) % 16) →
        r' 20#5 = BitVec.ofNat 64 (E.x.length - hh) →
        r' 22#5 = E.inp + BitVec.ofNat 64 hh → r' 21#5 = E.out + BitVec.ofNat 64 hh →
        Mem E E.slot (AesGcmFw.splice cb (400 + m0) (sl E.y 0 hh)) hh m' →
        Reach E.P (mkS sb (E.pl.base + BitVec.ofNat 64 62052) r' E.T ps' m' v) Q) →
      Reach E.P (mkS sb (E.pl.base + BitVec.ofNat 64 61996) r E.T ps m v) Q := by
  intro d
  induction d with
  | zero => intro j _ h1; omega
  | succ d ih =>
    intro j hjd _ sb r ps m v Q hrun hCL hv h19 h3 h23 h20 h22 h21 hm hc
    have hj : j < hh := by omega
    have hl := h.fix.len
    have hm0 := h.mlt
    have n0 := h.n0
    have nm := h.nm
    have nc := h.nc
    have hxl := hE.xl
    have yl := hE.yl
    have hsj : (sl E.y 0 j).length = j := sl_length _ _ _ (by omega)
    -- 50: add x2, x19, w23, uxtw
    refine Reach.mk hrun (fE hE hCL 50 _ _ rfl rfl) ?_
    rw [AesGcm128.A.ex_add_uxtw _ _ _ (by decide) (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h19, h23]
    rw [show ((BitVec.ofNat 64 (n + j)).truncate 32).zeroExtend 64 = BitVec.ofNat 64 (n + j) from by
        apply BitVec.eq_of_toNat_eq; simp; omega]
    -- 51: ldrb w0, [x22], #1
    have rd := hm.read_in hE (by omega)
    refine Reach.mk hrun (fE hE hCL 51 _ _ rfl rfl) ?_
    rw [AesGcm128.A.ex_ldrb_post1 _ _ (by decide) (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h22]
      exact rd.1), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h22]
    rw [rd.2, show E.inp + BitVec.ofNat 64 j + 1#64 = E.inp + BitVec.ofNat 64 (j + 1) from
      add_add_ofNat _ _ 1]
    -- 52: add x1, x19, w3, uxtw
    refine Reach.mk hrun (fE hE hCL 52 _ _ rfl rfl) ?_
    rw [AesGcm128.A.ex_add_uxtw _ _ _ (by decide) (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h19, h3]
    rw [show ((BitVec.ofNat 64 (m0 + j)).truncate 32).zeroExtend 64 = BitVec.ofNat 64 (m0 + j) from by
        apply BitVec.eq_of_toNat_eq; simp; omega]
    -- 53: add w23, w23, #1
    refine Reach.mk hrun (fE hE hCL 53 _ _ rfl rfl) ?_
    rw [AesGcm128.A.ex_add_imm32 _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h23]
    rw [show (0x001#12 : BitVec 12).zeroExtend 32 = (BitVec.ofNat 64 1).truncate 32 from rfl,
      w32_add_ofNat _ _ (by omega)]
    -- 54: sub x20, x20, #1
    refine Reach.mk hrun (fE hE hCL 54 _ _ rfl rfl) ?_
    rw [ex_sub_imm _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h20]
    rw [show BitVec.ofNat 64 (E.x.length - j) - (0x001#12 : BitVec 12).zeroExtend 64 =
      BitVec.ofNat 64 (E.x.length - (j + 1)) from by
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_sub]
        omega]
    -- 55: ands w23, w23, #15
    refine Reach.mk hrun (fE hE hCL 55 _ _ rfl rfl) ?_
    rw [AesGcm128.A.ex_ands32 _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    have eand : (BitVec.ofNat 64 (n + j + 1)).truncate 32 &&&
        (0x0000000f0000000f#64 : BitVec 64).truncate 32 =
        BitVec.ofNat 32 ((n + j + 1) % 16) := by
      rw [show (0x0000000f0000000f#64 : BitVec 64).truncate 32 = 15#32 from rfl]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and]
      simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        show (15 : Nat) % 2 ^ 32 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
    rw [eand, show (BitVec.ofNat 32 ((n + j + 1) % 16)).zeroExtend 64 =
      BitVec.ofNat 64 ((n + j + 1) % 16) from by
        apply BitVec.eq_of_toNat_eq; simp; omega]
    -- 56: ldrb w2, [x2, #16]
    have hl0 : (AesGcmFw.splice cb (400 + m0) (sl E.y 0 j)).length = 448 := by
      rw [splice_length _ _ _ (by rw [hsj]; omega), hl]
    have ec : E.c + BitVec.ofNat 64 (n + j) + 0x10#64 = E.c + BitVec.ofNat 64 (16 + (n + j)) := by
      rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_add_ofNat]
      congr 2; omega
    have c2 := hm.canRead (16 + (n + j)) 1 (by omega)
    have v2 := read8_of hm.readable (16 + (n + j)) (by omega)
    have ekb : (AesGcmFw.splice cb (400 + m0) (sl E.y 0 j))[16 + (n + j)]'(by omega) =
        (Fips197.encrypt E.key
          (bytesOfBlock (incN ((E.C.length + 15) / 16) E.J))).getD (n + j) 0 := by
      have e := sl_splice_off (cb := cb) (new := sl E.y 0 j) (off := 400 + m0) (a := 16)
        (n := 16) (by rw [hsj]; omega) (by omega)
      rw [h.eki] at e
      rw [← e, List.getD_eq_getElem?_getD, AesGcm128.B.sl_getElem?, if_pos (by omega),
        List.getElem?_eq_getElem (by omega), Option.getD_some]
    rw [ekb] at v2
    refine Reach.mk hrun (fE hE hCL 56 _ _ rfl rfl) ?_
    rw [AesGcm128.A.ex_ldrb_off _ _ (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      rw [ec]; exact c2), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    rw [ec, v2]
    -- 57: ccmp x20, #0, #4, ne
    refine Reach.mk hrun (fE hE hCL 57 _ _ rfl rfl) ?_
    rw [AesGcm128.A.ex_ccmpI0 _ (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    have hcond : ConditionHolds .NE
        (if ConditionHolds .NE
            ({ n := (BitVec.ofNat 32 ((n + j + 1) % 16)).msb,
               z := BitVec.ofNat 32 ((n + j + 1) % 16) == 0#32, c := false, v := false } : PState) =
              true
          then (AddWithCarry64 (BitVec.ofNat 64 (E.x.length - (j + 1))) (~~~0#64) true).2
          else PState.ofBits4 0x4#4) = decide (j + 1 < hh) := by
      have c1 : ConditionHolds .NE
          ({ n := (BitVec.ofNat 32 ((n + j + 1) % 16)).msb,
             z := BitVec.ofNat 32 ((n + j + 1) % 16) == 0#32, c := false, v := false } : PState) =
          decide ((n + j + 1) % 16 ≠ 0) := by
        show (!(BitVec.ofNat 32 ((n + j + 1) % 16) == 0#32)) = _
        by_cases c : (n + j + 1) % 16 = 0
        · rw [c]; rfl
        · rw [decide_eq_true c, Bool.not_eq_true', beq_eq_false_iff_ne, Ne, ← BitVec.toNat_inj,
            BitVec.toNat_ofNat]
          simp only [BitVec.toNat_ofNat, Nat.zero_mod]
          omega
      rw [c1]
      by_cases c : (n + j + 1) % 16 = 0
      · rw [if_neg (by simp [c]), show ConditionHolds .NE (PState.ofBits4 0x4#4) = false from by
          decide]
        symm; rw [decide_eq_false_iff_not]; omega
      · rw [if_pos (decide_eq_true c), ne_cmp, decide_eq_decide, Ne, ← BitVec.toNat_inj,
          BitVec.toNat_ofNat]
        simp only [BitVec.toNat_ofNat, Nat.zero_mod]
        omega
    generalize (if ConditionHolds .NE
        ({ n := (BitVec.ofNat 32 ((n + j + 1) % 16)).msb,
           z := BitVec.ofNat 32 ((n + j + 1) % 16) == 0#32, c := false, v := false } : PState) = true
      then (AddWithCarry64 (BitVec.ofNat 64 (E.x.length - (j + 1))) (~~~0#64) true).2
      else PState.ofBits4 0x4#4) = ps1 at hcond ⊢
    -- 58: add w3, w3, #1
    refine Reach.mk hrun (fE hE hCL 58 _ _ rfl rfl) ?_
    rw [AesGcm128.A.ex_add_imm32 _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true, h3]
    rw [show (0x001#12 : BitVec 12).zeroExtend 32 = (BitVec.ofNat 64 1).truncate 32 from rfl,
      w32_add_ofNat _ _ (by omega)]
    -- 59, 60: eor w0, w0, w2; and w0, w0, #255
    refine Reach.mk hrun (fE hE hCL 59 _ _ rfl rfl) ?_
    rw [AesGcm128.A.ex_eor32 _ _ _ (by decide) (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    refine Reach.mk hrun (fE hE hCL 60 _ _ rfl rfl) ?_
    rw [AesGcm128.B.ex_and32 _ _ (by decide) (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    -- 61: strb w0, [x21], #1
    have yb := y_byte hE j (by omega) ((E.C.length + 15) / 16) (n + j) (by omega) (by omega)
    have w := fun b hb => hm.write_out hE (j := j) (by omega) b hb
    refine Reach.mkC hrun hCL (fE hE hCL 61 _ _ rfl rfl) ?_
    rw [ex_strb_post1 _ _ (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, h21]
      exact (w _ rfl).1), pc4]
    intro hCL1
    simp (config := { decide := true }) only [mkS_mem, upd_apply, if_false, if_true, h21,
      and_ff_bytes] at hCL1 ⊢
    rw [show E.out + BitVec.ofNat 64 j + 1#64 = E.out + BitVec.ofNat 64 (j + 1) from
      add_add_ofNat _ _ 1]
    rw [← yb] at hCL1 ⊢
    have hm1 := (w _ rfl).2
    generalize Memory.write8 m (E.out + BitVec.ofNat 64 j) (E.y.getD j 0) = m1 at hm1 hCL1 ⊢
    -- 62: strb w0, [x1, #400]
    have eb : E.c + BitVec.ofNat 64 (m0 + j) + 0x190#64 = E.c + BitVec.ofNat 64 (400 + m0 + j) := by
      rw [show (0x190#64 : BitVec 64) = BitVec.ofNat 64 400 from rfl, add_add_ofNat]
      congr 2; omega
    have s := hm1.w8 (400 + m0 + j) (by rw [splice_length _ _ _ (by rw [hsj]; omega)]; omega)
      (E.y.getD j 0)
    have esp : AesGcmFw.splice (AesGcmFw.splice cb (400 + m0) (sl E.y 0 j)) (400 + m0 + j)
        [E.y.getD j 0] = AesGcmFw.splice cb (400 + m0) (sl E.y 0 (j + 1)) := by
      rw [take_snoc' _ _ _ (by omega), Nat.zero_add]
      have := splice_snoc cb (sl E.y 0 j) (400 + m0) (E.y.getD j 0) (by rw [hsj]; omega)
      rwa [hsj] at this
    refine Reach.mkC hrun hCL1 (fE hE hCL1 62 _ _ rfl rfl) ?_
    rw [ex_strb_off _ _ (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      rw [eb]; exact s.1), pc4]
    intro hCL2
    simp (config := { decide := true }) only [mkS_mem, upd_apply, if_false, if_true,
      and_ff_bytes] at hCL2 ⊢
    rw [eb, ← yb] at hCL2 ⊢
    have hm2 := s.2
    rw [esp] at hm2
    generalize Memory.write8 m1 (E.c + BitVec.ofNat 64 (400 + m0 + j)) (E.y.getD j 0) = m2
      at hm2 hCL2 ⊢
    -- 63: b.ne
    refine Reach.mk hrun (fE hE hCL2 63 _ _ rfl rfl) ?_
    rw [ex_bcond, hcond]
    by_cases hlast : j + 1 < hh
    · rw [if_pos (decide_eq_true hlast), AesGcm128.A.br_to _ _ _ 61996 (by rfl)]
      refine ih (j + 1) (by omega) (by omega) sb _ _ m2 v Q hrun hCL2 hv ?_ ?_ ?_ ?_ ?_ ?_ hm2
        (fun r' ps' m' hCL' hk' h3' h23' h20' h22' h21' hm' => hc r' ps' m' hCL' (fun k hk => by
          rw [hk' k hk]
          rcases hk with e | e | e | e <;> subst e <;>
            simp (config := { decide := true }) only [upd_apply, if_false, if_true])
          h3' h23' h20' h22' h21' hm')
      all_goals
        simp (config := { decide := true }) only [upd_apply, if_false, if_true, h19]
      · rw [show m0 + j + 1 = m0 + (j + 1) by omega]
      · rw [show (n + j + 1) % 16 = n + (j + 1) by omega]
    · rw [if_neg (by rw [decide_eq_true_eq]; exact hlast), pc4]
      have e1 : j + 1 = hh := by omega
      rw [e1] at hm2
      refine hc _ _ _ hCL2 (fun k hk => ?_) ?_ ?_ ?_ ?_ ?_ hm2
      · rcases hk with e | e | e | e <;> subst e <;>
          simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      all_goals
        simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      · rw [show m0 + j + 1 = m0 + hh by omega]
      · rw [show n + j + 1 = n + hh by omega]
      · rw [e1]
      · rw [e1]
      · rw [e1]

/-- From the head's test of `len`: the head, then the flush of `Xn` and the rest of the call. -/
theorem e_head {E : Env} (hE : E.Ok) {cb : List (BitVec 8)} {m0 n : Nat} (h : Hd E m0 n cb)
    {sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hCL : E.P.CodeLoaded m) (hv : VK E v)
    (hrg : Rg E 22#5 21#5 0 r) (h3 : r 3#5 = BitVec.ofNat 64 m0)
    (h23 : r 23#5 = BitVec.ofNat 64 n) (h24 : r 24#5 = E.ctr (1 + (E.C.length + 15) / 16))
    (hm : Mem E E.slot cb 0 m) :
    Reach E.P (mkS sb (E.pl.base + BitVec.ofNat 64 61992) r E.T ps m v) (E.Goal true) := by
  have hxl := hE.xl
  have hl := h.fix.len
  have hm0 := h.mlt
  have n0 := h.n0
  have nm := h.nm
  have nc := h.nc
  have h20 : r 20#5 = BitVec.ofNat 64 E.x.length := hrg.x20
  -- 49: cbz x20
  refine Reach.mk hrun (fE hE hCL 49 _ _ rfl rfl) ?_
  rw [ex_cbz _ (by decide), h20]
  have e : (BitVec.ofNat 64 E.x.length = 0#64) ↔ E.x.length = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_ofNat]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod]
    omega
  by_cases hz : E.x.length = 0
  · rw [if_pos (e.mpr hz), AesGcm128.A.br_to _ _ _ 62504 (by rfl)]
    have pre := h.partialEnd (by omega) E.y hE.yl
    have x0 : E.x = [] := List.eq_nil_of_length_eq_zero hz
    have y0 : E.y = [] := List.eq_nil_of_length_eq_zero (by rw [hE.yl]; exact hz)
    have es : AesGcmFw.splice cb (400 + m0) E.y = cb := by rw [y0, splice_nil]
    rw [es] at pre
    have hm' : Mem E E.slot cb E.x.length m := by rw [hz]; exact hm
    refine exit_mres hE true 3#5 (by decide) (exitE3 hE) (epiE hE) (by rfl) hrun hCL hv hrg.x19
      (m0 + E.x.length) ?_ pre hm'
    rw [h3, hz]; exact w32_toNat _ (by omega)
  rw [if_neg (fun c => hz (e.mp c)), pc4]
  obtain ⟨hh, h16, hx, hmin⟩ : ∃ hh : Nat, hh ≤ 16 - n ∧ hh ≤ E.x.length ∧
      (hh = 16 - n ∨ hh = E.x.length) :=
    ⟨min (16 - n) E.x.length, by omega, by omega, by omega⟩
  have hm' : Mem E E.slot (AesGcmFw.splice cb (400 + m0) (sl E.y 0 0)) 0 m := by
    rw [show sl E.y 0 0 = [] from rfl, splice_nil]; exact hm
  refine e_head_loop hE h hh h16 hx hmin hh 0 (by omega) (by omega) sb r ps m v _ hrun hCL hv
    hrg.x19 h3 h23 (by rw [Nat.sub_zero]; exact h20) hrg.xin hrg.xout hm'
    (fun r' ps' m' hCL' hk' h3' h23' h20' h22' h21' hm1 => ?_)
  have k19 : r' 19#5 = E.c := (hk' 19#5 (Or.inl rfl)).trans hrg.x19
  have k24 : r' 24#5 = E.ctr (1 + (E.C.length + 15) / 16) :=
    (hk' 24#5 (Or.inr (Or.inl rfl))).trans h24
  have k25 : r' 25#5 = E.stream := (hk' 25#5 (Or.inr (Or.inr (Or.inl rfl)))).trans hrg.x25
  have k26 : r' 26#5 = E.kp := (hk' 26#5 (Or.inr (Or.inr (Or.inr rfl)))).trans hrg.x26
  -- 64: cbnz w23
  refine Reach.mk hrun (fE hE hCL' 64 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_cbzW _ _ (by decide), h23']
  have e23 : ((BitVec.ofNat 64 ((n + hh) % 16)).truncate 32 = 0#32) ↔ (n + hh) % 16 = 0 := by
    rw [← BitVec.toNat_inj]
    simp
    omega
  by_cases hp : (n + hh) % 16 = 0
  rotate_left
  · rw [decide_eq_false (fun c => hp (e23.mp c)),
      if_pos (show (false != true) = true from rfl), AesGcm128.A.br_to _ _ _ 62504 (by rfl)]
    have ehh : hh = E.x.length := by omega
    have pre := h.partialEnd (by omega) E.y hE.yl
    have es : sl E.y 0 hh = E.y := by
      unfold sl; rw [ehh, List.drop_zero, List.take_of_length_le (by rw [hE.yl])]
    rw [es] at hm1
    rw [ehh] at hm1
    refine exit_mres hE true 3#5 (by decide) (exitE3 hE) (epiE hE) (by rfl) hrun hCL' hv k19
      (m0 + E.x.length) ?_ pre hm1
    rw [h3', ehh]; exact w32_toNat _ (by omega)
  rw [decide_eq_true (e23.mpr hp), if_neg (show ¬ ((true != true) = true) by decide), pc4]
  have ehh : n + hh = 16 := by omega
  have yl := hE.yl
  have hsh : (sl E.y 0 hh).length = hh := sl_length _ _ _ (by omega)
  have hbx : 400 + m0 + (sl E.y 0 hh).length ≤ cb.length := by rw [hsh]; omega
  generalize hcb1 : AesGcmFw.splice cb (400 + m0) (sl E.y 0 hh) = cb1 at hm1
  have hfix1 : Fixed E cb1 := hcb1 ▸ h.fix.splice _ _ (by rw [hsh]; unfold Free; omega)
  have hl1 := hfix1.len
  have keep : ∀ a k, a + k ≤ 400 → sl cb1 a k = sl cb a k := by
    intro a k hd; rw [← hcb1]; exact sl_splice_off hbx (by omega)
  have xn1 : sl cb1 400 (m0 + hh) = sl cb 400 m0 ++ sl E.y 0 hh := by
    have := xn_splice cb (sl E.y 0 hh) m0 hbx
    rwa [hsh, hcb1] at this
  have ares1 : uAt 4 cb1 380 = 0 := by
    rw [← hcb1, uAt_splice_off hbx (by omega)]; exact h.ares
  -- 65: ldr x4, [x19, #360]
  have c1 := hm1.canRead 360 8 (by omega)
  have v1 := read64_fn hm1.readable 360 (by omega) hfix1.ghash
  have e1 : r' 19#5 + 0x168#64 = E.c + BitVec.ofNat 64 360 := by rw [k19]
  refine Reach.mk hrun (fE hE hCL' 65 _ _ rfl rfl) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by rw [e1]; exact c1), e1, v1, pc4]
  -- 66 .. 70
  refine Reach.mk hrun (fE hE hCL' 66 _ _ rfl rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fE hE hCL' 67 _ _ rfl rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fE hE hCL' 68 _ _ rfl rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  -- 69: blr x4
  refine Reach.mk hrun (fE hE hCL' 69 _ _ rfl rfl) ?_
  rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  refine c_ghashXn hE hfix1 (m0 + hh) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ hrun hCL' hm1
    (fun sf hret hmf => ?_)
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, k19]
    rfl
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, k19]
    rfl
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, k19]
    rfl
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, h3']
    rw [BitVec.toNat_ofNat]; omega
  rw [← mkS_self sf, hret.pc, hret.sp]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  have kp : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → sf.regs.regs j = _ := hret.kept
  have q19 := kp 19#5 (by decide) (by decide)
  have q20 := kp 20#5 (by decide) (by decide)
  have q21 := kp 21#5 (by decide) (by decide)
  have q22 := kp 22#5 (by decide) (by decide)
  have q23 := kp 23#5 (by decide) (by decide)
  have q24 := kp 24#5 (by decide) (by decide)
  have q25 := kp 25#5 (by decide) (by decide)
  have q26 := kp 26#5 (by decide) (by decide)
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, k19, k24, k25, k26, h20',
    h21', h22', h23'] at q19 q20 q21 q22 q23 q24 q25 q26
  have hrunf := hret.running
  have hCLf : E.P.CodeLoaded sf.mem := hret.code
  have hvf := Ret.vk hret hv
  generalize sf.regs.regs = rf at *
  generalize sf.pstate = psf
  generalize sf.vregs.regs = vf at *
  generalize sf.mem = mf at *
  have hgl := ghashFrom_length E.H (sl cb1 64 16) (sl cb1 400 (m0 + hh))
  have b64 : 64 + (ghashFrom E.H (sl cb1 64 16) (sl cb1 400 (m0 + hh))).length ≤ cb1.length := by
    rw [hgl]; omega
  refine e_70 hE (k := hh) (m0 := 0) _ _ _ _ _ _ hrunf hCLf hvf ?_ ?_ hmf
  · have e2 : 1 + (E.C.length + hh) / 16 = 1 + (E.C.length + 15) / 16 := by omega
    refine ⟨hx, by omega, hE.yl, hfix1.splice _ _ (by rw [hgl]; unfold Free; omega), ?_,
      Or.inl rfl, by rw [uAt_splice_off b64 (by omega)]; exact ares1, ?_⟩
    · rw [sl_splice_off b64 (by omega), keep 0 16 (by omega), e2]; exact h.yi
    · rw [sl_splice_same _ _ _ _ b64 hgl, xn1, keep 64 16 (by omega)]
      have p := (h.pend.append (sl E.y 0 hh)).flush (by
        rw [List.length_append, sl_length _ _ _ (show 400 + m0 ≤ cb.length by omega), hsh]; omega)
      have e : zeroPad16 E.A ++ E.C ++ sl E.y 0 hh = zeroPad16 E.A ++ (E.C ++ E.y.take hh) := by
        rw [List.append_assoc]; rfl
      rw [e] at p
      exact p
  · refine ⟨⟨q19, q20, q22, q21, q25, q26⟩, ?_, ?_⟩
    · rw [q23, hp]
    · rw [q24, show 1 + (E.C.length + hh) / 16 = 1 + (E.C.length + 15) / 16 by omega]

end AesGcm128.C

end
end

section
section
/-! # The entry of the `ctr32` functions: the frame, and context facts used on the way in -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcm128.C

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw Sp80038D Fips197
open AesGcm128.B (sl sl_length sl_splice_ne sl_splice_same uAt_splice_ne read64_uAt read32_uAt
  read64_fn)

/-- The frame: six 16-byte pairs and the two free words. -/
theorem frame6 {m : Memory} {T : BitVec 64} {F : SepProp} (h : m ⊨ memRegion T 112 ∗ F) :
    ∃ u : BitVec 5 → BitVec 64, m ⊨ Saved T u ∗ memRegion (T + 96#64) 16 ∗ F := by
  obtain ⟨a11, a12, h⟩ := AesGcm128.A.carve_pair h 80 16 (by omega) (by omega)
  obtain ⟨a9, a10, h⟩ := AesGcm128.A.carve_pair (a := T) (n := 80) (Satisfies.of_eq h
    (Q := memRegion T 80 ∗ (((T + BitVec.ofNat 64 80) ↦₆₄ a11) ∗
      ((T + BitVec.ofNat 64 (80 + 8)) ↦₆₄ a12) ∗ memRegion (T + BitVec.ofNat 64 (80 + 16)) 16 ∗
      F)) (by ac_rfl)) 64 0 (by omega) (by omega)
  rw [AesGcm128.A.memRegion_zero, emp_sepConj] at h
  obtain ⟨a7, a8, h⟩ := AesGcm128.A.carve_pair (a := T) (n := 64) (Satisfies.of_eq h
    (Q := memRegion T 64 ∗ (((T + BitVec.ofNat 64 64) ↦₆₄ a9) ∗
      ((T + BitVec.ofNat 64 (64 + 8)) ↦₆₄ a10) ∗ ((T + BitVec.ofNat 64 80) ↦₆₄ a11) ∗
      ((T + BitVec.ofNat 64 (80 + 8)) ↦₆₄ a12) ∗ memRegion (T + BitVec.ofNat 64 (80 + 16)) 16 ∗
      F)) (by ac_rfl)) 48 0 (by omega) (by omega)
  rw [AesGcm128.A.memRegion_zero, emp_sepConj] at h
  obtain ⟨a5, a6, h⟩ := AesGcm128.A.carve_pair (a := T) (n := 48) (Satisfies.of_eq h
    (Q := memRegion T 48 ∗ (((T + BitVec.ofNat 64 48) ↦₆₄ a7) ∗
      ((T + BitVec.ofNat 64 (48 + 8)) ↦₆₄ a8) ∗ ((T + BitVec.ofNat 64 64) ↦₆₄ a9) ∗
      ((T + BitVec.ofNat 64 (64 + 8)) ↦₆₄ a10) ∗ ((T + BitVec.ofNat 64 80) ↦₆₄ a11) ∗
      ((T + BitVec.ofNat 64 (80 + 8)) ↦₆₄ a12) ∗ memRegion (T + BitVec.ofNat 64 (80 + 16)) 16 ∗
      F)) (by ac_rfl)) 32 0 (by omega) (by omega)
  rw [AesGcm128.A.memRegion_zero, emp_sepConj] at h
  obtain ⟨a3, a4, h⟩ := AesGcm128.A.carve_pair (a := T) (n := 32) (Satisfies.of_eq h
    (Q := memRegion T 32 ∗ (((T + BitVec.ofNat 64 32) ↦₆₄ a5) ∗
      ((T + BitVec.ofNat 64 (32 + 8)) ↦₆₄ a6) ∗ ((T + BitVec.ofNat 64 48) ↦₆₄ a7) ∗
      ((T + BitVec.ofNat 64 (48 + 8)) ↦₆₄ a8) ∗ ((T + BitVec.ofNat 64 64) ↦₆₄ a9) ∗
      ((T + BitVec.ofNat 64 (64 + 8)) ↦₆₄ a10) ∗ ((T + BitVec.ofNat 64 80) ↦₆₄ a11) ∗
      ((T + BitVec.ofNat 64 (80 + 8)) ↦₆₄ a12) ∗ memRegion (T + BitVec.ofNat 64 (80 + 16)) 16 ∗
      F)) (by ac_rfl)) 16 0 (by omega) (by omega)
  rw [AesGcm128.A.memRegion_zero, emp_sepConj] at h
  obtain ⟨a1, a2, h⟩ := AesGcm128.A.carve_pair (a := T) (n := 16) (Satisfies.of_eq h
    (Q := memRegion T 16 ∗ (((T + BitVec.ofNat 64 16) ↦₆₄ a3) ∗
      ((T + BitVec.ofNat 64 (16 + 8)) ↦₆₄ a4) ∗ ((T + BitVec.ofNat 64 32) ↦₆₄ a5) ∗
      ((T + BitVec.ofNat 64 (32 + 8)) ↦₆₄ a6) ∗ ((T + BitVec.ofNat 64 48) ↦₆₄ a7) ∗
      ((T + BitVec.ofNat 64 (48 + 8)) ↦₆₄ a8) ∗ ((T + BitVec.ofNat 64 64) ↦₆₄ a9) ∗
      ((T + BitVec.ofNat 64 (64 + 8)) ↦₆₄ a10) ∗ ((T + BitVec.ofNat 64 80) ↦₆₄ a11) ∗
      ((T + BitVec.ofNat 64 (80 + 8)) ↦₆₄ a12) ∗ memRegion (T + BitVec.ofNat 64 (80 + 16)) 16 ∗
      F)) (by ac_rfl)) 0 0 (by omega) (by omega)
  rw [AesGcm128.A.memRegion_zero, emp_sepConj, AesGcm128.A.memRegion_zero, emp_sepConj] at h
  refine ⟨fun k => if k = 29#5 then a1 else if k = 30#5 then a2 else if k = 19#5 then a3 else
    if k = 20#5 then a4 else if k = 21#5 then a5 else if k = 22#5 then a6 else
    if k = 23#5 then a7 else if k = 24#5 then a8 else if k = 25#5 then a9 else
    if k = 26#5 then a10 else if k = 27#5 then a11 else a12, Satisfies.of_eq h ?_⟩
  unfold Saved
  simp (config := { decide := true }) only [if_false, if_true, sepConj_assoc,
    show T + BitVec.ofNat 64 0 = T from BitVec.add_zero T, Nat.zero_add, Nat.reduceAdd,
    BitVec.reduceOfNat]

theorem leBytes_read64 {m : Memory} {a : BitVec 64} {bs : List (BitVec 8)} (h : Readable m a bs)
    (off : Nat) (hn : off + 8 ≤ bs.length) :
    leBytes 8 (m.read64 (a + BitVec.ofNat 64 off)) = sl bs off 8 := by
  apply List.ext_getElem
  · rw [leBytes_length, sl_length _ _ _ hn]
  · intro j h1 h2
    rw [leBytes_length] at h1
    rw [leBytes_getElem, read64_of h off hn j h1]
    simp [sl]

theorem zeros16 : leBytes 8 (0#64) ++ leBytes 8 (0#64) = bytesOfBlock 0#128 := by decide

/-- Two eight-byte stores at `off`, `off + 8`. -/
theorem sl_two (cb a b : List (BitVec 8)) (off : Nat) (ha : a.length = 8) (hb : b.length = 8)
    (h : off + 16 ≤ cb.length) :
    sl (AesGcmFw.splice (AesGcmFw.splice cb off a) (off + 8) b) off 16 = a ++ b := by
  have l1 : (AesGcmFw.splice cb off a).length = cb.length := splice_length _ _ _ (by omega)
  rw [show (16 : Nat) = 8 + 8 from rfl, AesGcm128.B.sl_append_sl,
    sl_splice_off (by omega) (by omega), sl_splice_same _ _ _ _ (by omega) ha,
    sl_splice_same _ _ _ _ (by omega) hb]

/-- The context facts at entry: `Fixed` after the new message length has been stored. -/
theorem fixed_entry {E : Env} {cb : List (BitVec 8)} (hl : cb.length = 448)
    (h : gcmRep E.pl E.c E.kp cb ⟨E.key, some E.iv, E.A, E.ct⟩) (w : BitVec 64)
    (hw : w.toNat = E.C.length + E.x.length) :
    Fixed E (AesGcmFw.splice cb 56 (leBytes 8 w)) ∧ MsgIn cb E.key E.iv E.A E.ct := by
  obtain ⟨ht, hg, hm, hb, hk, hM⟩ := h
  have M := msgRep_cases hl hM
  refine ⟨?_, M⟩
  have b8 : 56 + (leBytes 8 w).length ≤ cb.length := by rw [leBytes_length]; omega
  have s : ∀ a n, (a + n ≤ 56 ∨ 64 ≤ a) → sl (AesGcmFw.splice cb 56 (leBytes 8 w)) a n =
      sl cb a n := fun a n hd => sl_splice_off b8 (by rw [leBytes_length]; omega)
  have u : ∀ n a, (a + n ≤ 56 ∨ 64 ≤ a) → uAt n (AesGcmFw.splice cb 56 (leBytes 8 w)) a =
      uAt n cb a := fun n a hd => uAt_splice_off b8 (by rw [leBytes_length]; omega)
  have u8 : uAt 8 (leBytes 8 w) 0 = w.toNat := by
    rw [← unpack64_eq_leBytes]; exact AesGcm128.A.uAt8_unpack w
  refine ⟨by rw [splice_length _ _ _ b8, hl], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [s 32 16 (by omega)]; exact M.ek0
  · rw [u 8 48 (by omega)]; exact M.alen
  · rw [← AesGcm128.B.uAt_sl 8 _ 56 8 (Nat.le_refl _),
      sl_splice_same _ _ _ _ b8 (leBytes_length _ _), u8, hw]
  · rw [s 96 192 (by omega)]; exact ht
  · rw [u 8 360 (by omega)]; exact hg
  · rw [u 8 368 (by omega)]; exact hm
  · rw [u 8 384 (by omega)]; exact hb
  · rw [u 8 392 (by omega)]; exact hk

/-- Before the first processing at a block boundary: `Xn` holds `m0` bytes (16: the AAD block that
was in `Xi`). -/
structure PreM (E : Env) (m0 : Nat) (cb : List (BitVec 8)) : Prop where
  al : E.C.length % 16 = 0
  fix : Fixed E cb
  yi : sl cb 0 16 = bytesOfBlock (incN (1 + E.C.length / 16) E.J)
  m0v : m0 = 0 ∨ (m0 = 16 ∧ 0 < E.x.length)
  ares : uAt 4 cb 380 = 0
  pend : Pend E.H (sl cb 64 16) (sl cb 400 m0) (zeroPad16 E.A ++ E.C)

theorem PreM.bd {E : Env} {m0 : Nat} {cb : List (BitVec 8)} (h : PreM E m0 cb)
    (hm : m0 = 16 → E.x.length ≤ 15) (cph : List (BitVec 8)) (hc : cph.length = E.x.length) :
    Bd E cph 0 m0 cb := by
  refine ⟨Nat.zero_le _, by simpa using h.al, hc, h.fix, by simpa using h.yi, ?_, h.ares, ?_⟩
  · rcases h.m0v with c | ⟨c, d⟩
    · exact Or.inl c
    · exact Or.inr ⟨c, rfl, d, hm c⟩
  · rw [List.take_zero, List.append_nil]; exact h.pend

end AesGcm128.C

end
end

section
section
/-! # `CRYPTO_gcm128_encrypt_ctr32`: the first call after the AAD, and the choice of the path -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcm128.C

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw Sp80038D Fips197
open AesGcm128.B (sl sl_length sl_splice_ne sl_splice_same uAt_splice_ne read64_uAt read32_uAt
  read64_fn)

/-- `cmp w0, #0; ccmp x20, #15, #0, ne; b.ls`: flush `Xn` now, or keep it for the tail. -/
theorem e_merge {E : Env} (hE : E.Ok) {m0 : Nat} {cb : List (BitVec 8)} (h : PreM E m0 cb)
    {sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hCL : E.P.CodeLoaded m) (hv : VK E v)
    (hrg : Rg E 22#5 21#5 0 r) (h0 : r 0#5 = if m0 = 0 then 0#64 else 1#64)
    (h3 : r 3#5 = BitVec.ofNat 64 m0) (h24 : r 24#5 = E.ctr (1 + E.C.length / 16))
    (hm : Mem E E.slot cb 0 m) :
    Reach E.P (mkS sb (E.pl.base + BitVec.ofNat 64 62432) r E.T ps m v) (E.Goal true) := by
  have hxl := hE.xl
  have hl := h.fix.len
  have h20 : r 20#5 = BitVec.ofNat 64 E.x.length := hrg.x20
  -- 159, 158
  refine Reach.mk hrun (fE hE hCL 159 _ _ rfl rfl) ?_
  rw [AesGcm128.B.ex_cmp32_imm _ (by decide), pc4]
  refine Reach.mk hrun (fE hE hCL 160 _ _ rfl rfl) ?_
  rw [AesGcm128.B.ex_ccmp_imm _ (by decide), pc4, h20]
  have c0 : ConditionHolds .NE (AddWithCarry32 ((r 0#5).truncate 32)
      (~~~(((0x000#12 : BitVec 12).zeroExtend 64).truncate 32)) true).2 = decide (m0 ≠ 0) := by
    rw [h0]
    rcases h.m0v with c | ⟨c, _⟩ <;> subst c <;> decide
  rw [c0]
  have cond : ConditionHolds .LS
      (if decide (m0 ≠ 0) = true then
        (AddWithCarry64 (BitVec.ofNat 64 E.x.length)
          (~~~((0x0f#5 : BitVec 5).zeroExtend 64)) true).2
        else PState.ofBits4 0x0#4) = decide (¬ (m0 ≠ 0 ∧ 15 < E.x.length)) := by
    by_cases c : m0 = 0
    · rw [if_neg (by simp [c]), show ConditionHolds .LS (PState.ofBits4 0x0#4) = true by decide]
      symm; rw [decide_eq_true_eq]; omega
    · rw [if_pos (decide_eq_true c), ls_cmp, decide_eq_decide, BitVec.toNat_ofNat]
      simp
      omega
  generalize (if decide (m0 ≠ 0) = true then
      (AddWithCarry64 (BitVec.ofNat 64 E.x.length) (~~~((0x0f#5 : BitVec 5).zeroExtend 64)) true).2
      else PState.ofBits4 0x0#4) = ps1 at cond ⊢
  -- 161: b.ls
  refine Reach.mk hrun (fE hE hCL 161 _ _ rfl rfl) ?_
  rw [ex_bcond, cond]
  by_cases fl : m0 ≠ 0 ∧ 15 < E.x.length
  rotate_left
  · rw [if_pos (decide_eq_true fl), AesGcm128.A.br_to _ _ _ 62512 (by rfl)]
    -- 179: mov w23, w3; 178: b
    refine Reach.mk hrun (fE hE hCL 179 _ _ rfl rfl) ?_
    rw [AesGcm128.A.ex_mov32 _ _ (by decide) (by decide), pc4, h3,
      show ((BitVec.ofNat 64 m0).truncate 32).zeroExtend 64 = BitVec.ofNat 64 m0 from by
        apply BitVec.eq_of_toNat_eq
        rcases h.m0v with c | ⟨c, _⟩ <;> subst c <;> rfl]
    refine Reach.mk hrun (fE hE hCL 180 _ _ rfl rfl) ?_
    rw [ex_b, AesGcm128.A.br_to _ _ _ 62076 (by rfl)]
    refine e_70 hE (k := 0) (m0 := m0) _ _ _ _ _ cb hrun hCL hv
      (h.bd (fun c => by omega) E.y hE.yl) ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ hm
    all_goals
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, Nat.add_zero]
    · exact hrg.x19
    · exact hrg.x20
    · exact hrg.xin
    · exact hrg.xout
    · exact hrg.x25
    · exact hrg.x26
    · exact h24
  have m16 : m0 = 16 := by rcases h.m0v with c | ⟨c, _⟩ <;> omega
  rw [if_neg (by rw [decide_eq_true_eq]; exact fun c => c fl), pc4]
  -- 162: ldr x4, [x19, #360]
  have c1 := hm.canRead 360 8 (by omega)
  have v1 := read64_fn hm.readable 360 (by omega) h.fix.ghash
  have e1 : r 19#5 + 0x168#64 = E.c + BitVec.ofNat 64 360 := by rw [hrg.x19]
  refine Reach.mk hrun (fE hE hCL 162 _ _ rfl rfl) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by rw [e1]; exact c1), e1, v1, pc4]
  -- 163 .. 166
  refine Reach.mk hrun (fE hE hCL 163 _ _ rfl rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fE hE hCL 164 _ _ rfl rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fE hE hCL 165 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_mov32 _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fE hE hCL 166 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fE hE hCL 167 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fE hE hCL 168 _ _ rfl rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  -- 169: blr x4
  refine Reach.mk hrun (fE hE hCL 169 _ _ rfl rfl) ?_
  rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  refine c_ghashXn hE h.fix m0 (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ hrun hCL hm
    (fun sf hret hmf => ?_)
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, hrg.x19]
    rfl
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, hrg.x19]
    rfl
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, hrg.x19]
    rfl
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, h3]
    subst m16; rfl
  rw [← mkS_self sf, hret.pc, hret.sp]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  have kp : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → sf.regs.regs j = _ := hret.kept
  have q19 := kp 19#5 (by decide) (by decide)
  have q20 := kp 20#5 (by decide) (by decide)
  have q21 := kp 21#5 (by decide) (by decide)
  have q22 := kp 22#5 (by decide) (by decide)
  have q24 := kp 24#5 (by decide) (by decide)
  have q25 := kp 25#5 (by decide) (by decide)
  have q26 := kp 26#5 (by decide) (by decide)
  have q27 := kp 27#5 (by decide) (by decide)
  have q28 := kp 28#5 (by decide) (by decide)
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, hrg.x19, hrg.x20,
    hrg.xin, hrg.xout, hrg.x25, hrg.x26, h24, Nat.sub_zero] at q19 q20 q21 q22 q24 q25 q26 q27 q28
  have hrunf := hret.running
  have hCLf : E.P.CodeLoaded sf.mem := hret.code
  have hvf := Ret.vk hret hv
  generalize sf.regs.regs = rf at *
  generalize sf.pstate = psf
  generalize sf.vregs.regs = vf at *
  generalize sf.mem = mf at *
  have hgl := ghashFrom_length E.H (sl cb 64 16) (sl cb 400 m0)
  have b64 : 64 + (ghashFrom E.H (sl cb 64 16) (sl cb 400 m0)).length ≤ cb.length := by
    rw [hgl]; omega
  have bd : Bd E E.y 0 0 (AesGcmFw.splice cb 64 (ghashFrom E.H (sl cb 64 16) (sl cb 400 m0))) := by
    refine ⟨Nat.zero_le _, by simpa using h.al, hE.yl, h.fix.splice _ _ (by rw [hgl]; unfold Free; omega),
      by rw [sl_splice_off b64 (by omega)]; simpa using h.yi, Or.inl rfl,
      by rw [uAt_splice_off b64 (by omega)]; exact h.ares, ?_⟩
    rw [sl_splice_same _ _ _ _ b64 hgl, List.take_zero, List.append_nil]
    exact h.pend.flush (by rw [sl_length _ _ _ (by omega)]; omega)
  generalize AesGcmFw.splice cb 64 (ghashFrom E.H (sl cb 64 16) (sl cb 400 m0)) = cb1 at bd hmf
  have q19' : rf 19#5 = E.c := q19
  -- 170: cmp x20, #0xbff
  refine Reach.mk hrunf (fE hE hCLf 170 _ _ rfl rfl) ?_
  rw [ex_cmp_imm _ (by decide), pc4, q20]
  -- 171: b.ls
  refine Reach.mk hrunf (fE hE hCLf 171 _ _ rfl rfl) ?_
  rw [ex_bcond, ls_cmp]
  have cond2 : decide ((BitVec.ofNat 64 E.x.length).toNat ≤
      ((0xbff#12 : BitVec 12).zeroExtend 64).toNat) = decide (E.x.length < 3072) := by
    rw [decide_eq_decide, BitVec.toNat_ofNat]
    simp
    omega
  rw [cond2]
  by_cases big : E.x.length < 3072
  · rw [if_pos (decide_eq_true big), AesGcm128.A.br_to _ _ _ 62520 (by rfl)]
    -- 181 .. 181
    have e5 : BitVec.ofNat 64 E.x.length &&& 0xfffffffffffffff0#64 =
        BitVec.ofNat 64 (16 * (E.x.length / 16)) := by
      have m16 : ∀ y : BitVec 64, y &&& 0xfffffffffffffff0#64 = (y >>> 4) <<< 4 := by
        intro y
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        interval_cases i <;> simp
      rw [m16]
      apply BitVec.eq_of_toNat_eq
      simp [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
      omega
    refine Reach.mk hrunf (fE hE hCLf 181 _ _ rfl rfl) ?_
    rw [ex_and_imm _ _ (by decide) (by decide), pc4, q20, e5]
    refine Reach.mk hrunf (fE hE hCLf 182 _ _ rfl rfl) ?_
    rw [ex_movz32 _ (by decide), pc4]
    refine Reach.mk hrunf (fE hE hCLf 183 _ _ rfl rfl) ?_
    rw [ex_b, AesGcm128.A.br_to _ _ _ 62308 (by rfl)]
    refine e_blocks hE (k := 0) (m0 := 0) (nb := E.x.length / 16) (by simp) (by omega)
      (by omega) hrunf hCLf hvf bd ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ ?_ ?_ ?_ hmf
    all_goals
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, Nat.add_zero]
    · exact q19
    · exact q20
    · exact q22
    · exact q21
    · exact q25
    · exact q26
    · exact q24
    · rw [q27]; rfl
    · rw [q28]; rfl
  · rw [if_neg (by rw [decide_eq_true_eq]; exact big), pc4]
    refine Reach.mk hrunf (fE hE hCLf 172 _ _ rfl rfl) ?_
    rw [ex_movz32 _ (by decide), pc4]
    refine Reach.mk hrunf (fE hE hCLf 173 _ _ rfl rfl) ?_
    rw [ex_b, AesGcm128.A.br_to _ _ _ 62092 (by rfl)]
    refine e_chunk hE _ 0 rfl (by omega) _ _ _ _ _ cb1 hrunf hCLf hvf bd
      ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ ?_ ?_ hmf
    all_goals
      simp (config := { decide := true }) only [upd_apply, if_false, if_true, Nat.add_zero]
    · exact q19
    · exact q20
    · exact q22
    · exact q21
    · exact q25
    · exact q26
    · exact q24
    · rw [q27]; rfl
    · rw [q28]; rfl

end AesGcm128.C

end
end

section
section
/-! # `CRYPTO_gcm128_encrypt_ctr32` meets its contract -/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

namespace AesGcm128.C

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw Sp80038D Fips197
open AesGcm128.B (sl sl_length sl_splice_ne sl_splice_same uAt_splice_ne read64_uAt read32_uAt
  read64_fn)

/-- `len = 0` on the first call after a partial AAD block: `gcm_gmult_v8(Xi)`, `ares = 0`. -/
theorem e_gmult {E : Env} (hE : E.Ok) {cb : List (BitVec 8)} (hfix : Fixed E cb)
    (hx : E.x.length = 0) (hC : E.C.length = 0)
    (hyi : sl cb 0 16 = bytesOfBlock (incN 1 E.J)) (hm0 : uAt 4 cb 376 = 0)
    (hp : Pend E.H (bytesOfBlock 0#128) (sl cb 64 16) (zeroPad16 E.A))
    {sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hCL : E.P.CodeLoaded m) (hv : VK E v)
    (h19 : r 19#5 = E.c) (hm : Mem E E.slot cb 0 m) :
    Reach E.P (mkS sb (E.pl.base + BitVec.ofNat 64 61888) r E.T ps m v) (E.Goal true) := by
  have hl := hfix.len
  -- 23: ldr x2, [x19, #368]
  have c1 := hm.canRead 368 8 (by omega)
  have v1 := read64_fn hm.readable 368 (by omega) hfix.gmult
  have e1 : r 19#5 + 0x170#64 = E.c + BitVec.ofNat 64 368 := by rw [h19]
  refine Reach.mk hrun (fE hE hCL 23 _ _ rfl rfl) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by rw [e1]; exact c1), e1, v1, pc4]
  refine Reach.mk hrun (fE hE hCL 24 _ _ rfl rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fE hE hCL 25 _ _ rfl rfl) ?_
  rw [ex_add_imm _ _ (by decide) (by decide), pc4]
  -- 26: blr x2
  refine Reach.mk hrun (fE hE hCL 26 _ _ rfl rfl) ?_
  rw [ex_blr _ _ _ _ _ _ _ _ _ (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  refine c_gmult hE hfix ?_ ?_ ?_ hrun hCL hm (fun sf hret hmf => ?_)
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, h19]
    rfl
  · simp (config := { decide := true }) only [upd_apply, if_false, if_true, h19]
    rfl
  rw [← mkS_self sf, hret.pc, hret.sp]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  have kp : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat < 30 → sf.regs.regs j = _ := hret.kept
  have q19 := kp 19#5 (by decide) (by decide)
  simp (config := { decide := true }) only [upd_apply, if_false, if_true, h19] at q19
  have hrunf := hret.running
  have hCLf : E.P.CodeLoaded sf.mem := hret.code
  have hvf := Ret.vk hret hv
  generalize sf.regs.regs = rf at *
  generalize sf.pstate = psf
  generalize sf.vregs.regs = vf at *
  generalize sf.mem = mf at *
  have hb16 : (bytesOfBlock (Sp80038D.mul (blockOfBytes (sl cb 64 16)) E.H)).length = 16 :=
    bytesOfBlock_length _
  have b64 : 64 + (bytesOfBlock (Sp80038D.mul (blockOfBytes (sl cb 64 16)) E.H)).length ≤
      cb.length := by rw [hb16]; omega
  have hxl : (sl cb 64 16).length = 16 := sl_length _ _ _ (by omega)
  have hp1 : Pend E.H (bytesOfBlock (Sp80038D.mul (blockOfBytes (sl cb 64 16)) E.H)) []
      (zeroPad16 E.A) := by
    have := hp.flush (by rw [hxl])
    rwa [ghashFrom_zero_block _ _ hxl] at this
  generalize hcb1 : AesGcmFw.splice cb 64
    (bytesOfBlock (Sp80038D.mul (blockOfBytes (sl cb 64 16)) E.H)) = cb1 at hmf
  have hfix1 : Fixed E cb1 := hcb1 ▸ hfix.splice _ _ (by rw [hb16]; unfold Free; omega)
  have hl1 := hfix1.len
  have keep : ∀ a n, (a + n ≤ 64 ∨ 80 ≤ a) → sl cb1 a n = sl cb a n := by
    intro a n hd; rw [← hcb1, sl_splice_off b64 (by omega)]
  have m1 : uAt 4 cb1 376 = 0 := by rw [← hcb1, uAt_splice_off b64 (by omega)]; exact hm0
  have xi1 : sl cb1 64 16 = bytesOfBlock (Sp80038D.mul (blockOfBytes (sl cb 64 16)) E.H) := by
    rw [← hcb1, sl_splice_same _ _ _ _ b64 hb16]
  -- 27: str wzr, [x19, #380]
  have s := hmf.w32 380 (by omega) 0#32
  have e2 : rf 19#5 + 0x17c#64 = E.c + BitVec.ofNat 64 380 := by rw [q19]
  refine Reach.mkC hrunf hCLf (fE hE hCLf 27 _ _ rfl rfl) ?_
  rw [ex_strw_zr _ (by decide) _ (by rw [e2]; exact s.1), e2, pc4]
  intro hCL2
  simp only [mkS_mem] at hCL2
  have hm2 := s.2
  generalize Memory.write32 mf (E.c + BitVec.ofNat 64 380) 0#32 = m2 at hm2 hCL2 ⊢
  have b380 : 380 + (leBytes 4 (0#32)).length ≤ cb1.length := by rw [leBytes_length]; omega
  have ares2 : uAt 4 (AesGcmFw.splice cb1 380 (leBytes 4 (0#32))) 380 = 0 := by
    rw [uAt_splice_same32 _ _ (by omega)]; rfl
  have keep2 : ∀ a n, (a + n ≤ 380 ∨ 384 ≤ a) →
      sl (AesGcmFw.splice cb1 380 (leBytes 4 (0#32))) a n = sl cb1 a n :=
    fun a n hd => sl_splice_off b380 (by rw [leBytes_length]; omega)
  have m2' : uAt 4 (AesGcmFw.splice cb1 380 (leBytes 4 (0#32))) 376 = 0 := by
    rw [uAt_splice_off b380 (by omega)]; exact m1
  have hfin : Final E (AesGcmFw.splice cb1 380 (leBytes 4 (0#32)))
      (if true then E.y else E.x) := by
    have C0 : E.C = [] := List.eq_nil_of_length_eq_zero hC
    have y0 : E.y = [] := List.eq_nil_of_length_eq_zero (by rw [hE.yl]; exact hx)
    refine ⟨hE.yl, hfix1.splice _ _ (by rw [leBytes_length]; unfold Free; omega), ?_,
      fun c => by omega, by omega, by omega, fun _ => m2', ares2, ?_⟩
    · rw [keep2 0 16 (by omega), keep 0 16 (by omega), hyi, hx, hC]
    · rw [m2', keep2 64 16 (by omega), xi1]
      simp only [if_true, C0, y0, List.append_nil]
      exact hp1
  have hm3 : Mem E E.slot (AesGcmFw.splice cb1 380 (leBytes 4 (0#32))) E.x.length m2 := by
    rw [hx]; exact hm2
  exact done_ctr hE true (epiE hE) hrunf hCL2 hvf hfin hm3

/-- The first call after a partial AAD block with `len ≠ 0`: `Xi` moves to `Xn`. -/
theorem e_ares {E : Env} (hE : E.Ok) {cb : List (BitVec 8)} (hfix : Fixed E cb)
    (hx : 0 < E.x.length) (hC : E.C.length = 0)
    (hyi : sl cb 0 16 = bytesOfBlock (incN 1 E.J))
    (hp : Pend E.H (bytesOfBlock 0#128) (sl cb 64 16) (zeroPad16 E.A))
    {sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hCL : E.P.CodeLoaded m) (hv : VK E v)
    (hrg : Rg E 22#5 21#5 0 r) (hm : Mem E E.slot cb 0 m) :
    Reach E.P (mkS sb (E.pl.base + BitVec.ofNat 64 62400) r E.T ps m v) (E.Goal true) := by
  have hl := hfix.len
  have h19 := hrg.x19
  -- 151: ldp x4, x5, [x19, #64]
  have c1 := hm.canRead 64 8 (by omega)
  have c2 := hm.canRead 72 8 (by omega)
  have v1 := leBytes_read64 hm.readable 64 (by omega)
  have v2 := leBytes_read64 hm.readable 72 (by omega)
  have e1 : r 19#5 + 0x40#64 = E.c + BitVec.ofNat 64 64 := by rw [h19]
  have e2 : r 19#5 + 0x40#64 + 8#64 = E.c + BitVec.ofNat 64 72 := by
    rw [e1, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
  refine Reach.mk hrun (fE hE hCL 151 _ _ rfl rfl) ?_
  rw [ex_ldp64_gpr _ _ _ (by decide) (by decide) (by decide) _ (by rw [e1]; exact c1)
    (by rw [e2]; exact c2), e2, e1, pc4]
  generalize Memory.read64 m (E.c + BitVec.ofNat 64 64) = u4 at v1 ⊢
  generalize Memory.read64 m (E.c + BitVec.ofNat 64 72) = u5 at v2 ⊢
  -- 152, 151
  refine Reach.mk hrun (fE hE hCL 152 _ _ rfl rfl) ?_
  rw [ex_movz32 _ (by decide), pc4]
  refine Reach.mk hrun (fE hE hCL 153 _ _ rfl rfl) ?_
  rw [ex_movz32 _ (by decide), pc4]
  -- 154: stp xzr, xzr, [x19, #64]
  have s1 := hm.w64 64 (by omega) 0#64
  have l1 : (AesGcmFw.splice cb 64 (leBytes 8 (0#64))).length = 448 := by
    rw [splice_length _ _ _ (by rw [leBytes_length]; omega), hl]
  have s2 := s1.2.w64 72 (by omega) 0#64
  refine Reach.mkC hrun hCL (fE hE hCL 154 _ _ rfl rfl) ?_
  rw [AesGcm128.B.ex_stp_xzr _ (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      rw [e1]; exact s1.1) (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      rw [e2]; exact (hm.w64 72 (by omega) 0#64).1), pc4]
  intro hCL2
  simp (config := { decide := true }) only [mkS_mem, upd_apply, if_false, if_true] at hCL2 ⊢
  rw [e2, e1] at hCL2 ⊢
  have hm2 := s2.2
  generalize Memory.write64 (Memory.write64 m (E.c + BitVec.ofNat 64 64) 0#64)
    (E.c + BitVec.ofNat 64 72) 0#64 = m2 at hm2 hCL2 ⊢
  generalize hcb2 : AesGcmFw.splice (AesGcmFw.splice cb 64 (leBytes 8 (0#64))) 72
    (leBytes 8 (0#64)) = cb2 at hm2
  have b72 : 72 + (leBytes 8 (0#64)).length ≤
      (AesGcmFw.splice cb 64 (leBytes 8 (0#64))).length := by rw [leBytes_length]; omega
  have b64 : 64 + (leBytes 8 (0#64)).length ≤ cb.length := by rw [leBytes_length]; omega
  have hfix2 : Fixed E cb2 := hcb2 ▸ (hfix.splice _ _ (by rw [leBytes_length]; unfold Free; omega)).splice
    _ _ (by rw [leBytes_length]; unfold Free; omega)
  have hl2 := hfix2.len
  have keep2 : ∀ a n, (a + n ≤ 64 ∨ 80 ≤ a) → sl cb2 a n = sl cb a n := by
    intro a n hd
    rw [← hcb2, sl_splice_off b72 (by rw [leBytes_length]; omega),
      sl_splice_off b64 (by rw [leBytes_length]; omega)]
  have xi2 : sl cb2 64 16 = bytesOfBlock 0#128 := by
    rw [← hcb2, sl_two cb _ _ 64 (leBytes_length _ _) (leBytes_length _ _) (by omega), zeros16]
  -- 155: ldr w24, [x19, #12]
  have c3 := hm2.canRead 12 4 (by omega)
  have yi2 : sl cb2 0 16 = bytesOfBlock (incN 1 E.J) := by rw [keep2 0 16 (by omega)]; exact hyi
  have v3 := yi_load hm2.readable (by omega) 1 E.J yi2
  have e3 : r 19#5 + 0xc#64 = E.c + BitVec.ofNat 64 12 := by rw [h19]
  refine Reach.mk hrun (fE hE hCL2 155 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_ldrw _ _ (by decide) (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    rw [e3]; exact c3), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  rw [e3]
  generalize Memory.read32 m2 (E.c + BitVec.ofNat 64 12) = w at v3 ⊢
  -- 156: str wzr, [x19, #380]
  have s3 := hm2.w32 380 (by omega) 0#32
  have e4 : r 19#5 + 0x17c#64 = E.c + BitVec.ofNat 64 380 := by rw [h19]
  refine Reach.mkC hrun hCL2 (fE hE hCL2 156 _ _ rfl rfl) ?_
  rw [ex_strw_zr _ (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    rw [e4]; exact s3.1), pc4]
  intro hCL3
  simp (config := { decide := true }) only [mkS_mem, upd_apply, if_false, if_true] at hCL3 ⊢
  rw [e4] at hCL3 ⊢
  have hm3 := s3.2
  generalize Memory.write32 m2 (E.c + BitVec.ofNat 64 380) 0#32 = m3 at hm3 hCL3 ⊢
  generalize hcb3 : AesGcmFw.splice cb2 380 (leBytes 4 (0#32)) = cb3 at hm3
  have b380 : 380 + (leBytes 4 (0#32)).length ≤ cb2.length := by rw [leBytes_length]; omega
  have hfix3 : Fixed E cb3 := hcb3 ▸ hfix2.splice _ _ (by rw [leBytes_length]; unfold Free; omega)
  have hl3 := hfix3.len
  have ares3 : uAt 4 cb3 380 = 0 := by rw [← hcb3, uAt_splice_same32 _ _ (by omega)]; rfl
  have keep3 : ∀ a n, (a + n ≤ 380 ∨ 384 ≤ a) → sl cb3 a n = sl cb2 a n := by
    intro a n hd; rw [← hcb3]; exact sl_splice_off b380 (by rw [leBytes_length]; omega)
  -- 157: stp x4, x5, [x19, #400]
  have s4 := hm3.w64 400 (by omega) u4
  have l4 : (AesGcmFw.splice cb3 400 (leBytes 8 u4)).length = 448 := by
    rw [splice_length _ _ _ (by rw [leBytes_length]; omega), hl3]
  have s5 := s4.2.w64 408 (by omega) u5
  have e5 : r 19#5 + 0x190#64 = E.c + BitVec.ofNat 64 400 := by rw [h19]
  have e6 : r 19#5 + 0x190#64 + 8#64 = E.c + BitVec.ofNat 64 408 := by
    rw [e5, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
  refine Reach.mkC hrun hCL3 (fE hE hCL3 157 _ _ rfl rfl) ?_
  rw [ex_stp64_gpr _ _ _ (by decide) (by decide) (by decide) _ (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      rw [e5]; exact s4.1) (by
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
      rw [e6]; exact (hm3.w64 408 (by omega) u5).1), pc4]
  intro hCL4
  simp (config := { decide := true }) only [mkS_mem, upd_apply, if_false, if_true] at hCL4 ⊢
  rw [e6, e5] at hCL4 ⊢
  have hm4 := s5.2
  generalize Memory.write64 (Memory.write64 m3 (E.c + BitVec.ofNat 64 400) u4)
    (E.c + BitVec.ofNat 64 408) u5 = m4 at hm4 hCL4 ⊢
  generalize hcb4 : AesGcmFw.splice (AesGcmFw.splice cb3 400 (leBytes 8 u4)) 408
    (leBytes 8 u5) = cb4 at hm4
  have b408 : 408 + (leBytes 8 u5).length ≤ (AesGcmFw.splice cb3 400 (leBytes 8 u4)).length := by
    rw [leBytes_length]; omega
  have b400 : 400 + (leBytes 8 u4).length ≤ cb3.length := by rw [leBytes_length]; omega
  have hfix4 : Fixed E cb4 := hcb4 ▸ (hfix3.splice _ _ (by rw [leBytes_length]; unfold Free; omega)).splice
    _ _ (by rw [leBytes_length]; unfold Free; omega)
  have keep4 : ∀ a n, a + n ≤ 400 → sl cb4 a n = sl cb3 a n := by
    intro a n hd
    rw [← hcb4, sl_splice_off b408 (by rw [leBytes_length]; omega),
      sl_splice_off b400 (by rw [leBytes_length]; omega)]
  have ares4 : uAt 4 cb4 380 = 0 := by
    rw [← hcb4, uAt_splice_off b408 (by rw [leBytes_length]; omega),
      uAt_splice_off b400 (by rw [leBytes_length]; omega)]
    exact ares3
  have xn4 : sl cb4 400 16 = sl cb 64 16 := by
    rw [← hcb4, sl_two cb3 _ _ 400 (leBytes_length _ _) (leBytes_length _ _) (by omega), v1, v2]
    exact (AesGcm128.B.sl_append_sl cb 64 8 8).symm
  -- 158: rev w24, w24
  refine Reach.mk hrun (fE hE hCL4 158 _ _ rfl rfl) ?_
  rw [AesGcm128.B.ex_rev_w _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  have r24 : (((rev32_64 (((w.zeroExtend 64).truncate 32).zeroExtend 64)).truncate 32).zeroExtend
      64) = E.ctr 1 := by
    have : (w.zeroExtend 64).truncate 32 = w := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 64 by omega]
    rw [this]
    unfold Env.ctr
    rw [← v3]
    rfl
  rw [r24]
  have pre : PreM E 16 cb4 := by
    have C0 : E.C = [] := List.eq_nil_of_length_eq_zero hC
    refine ⟨by omega, hfix4, ?_, Or.inr ⟨rfl, hx⟩, ares4, ?_⟩
    · rw [keep4 0 16 (by omega), keep3 0 16 (by omega), yi2, hC]
    · rw [keep4 64 16 (by omega), keep3 64 16 (by omega), xi2, xn4, C0, List.append_nil]
      exact hp
  refine e_merge hE pre hrun hCL4 hv ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ hm4
  all_goals
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  · exact hrg.x19
  · exact hrg.x20
  · exact hrg.xin
  · exact hrg.xout
  · exact hrg.x25
  · exact hrg.x26
  all_goals first
    | rfl
    | (rw [hC])
    | (simp [hC])

/-- No AAD block pending: read `mres` and the counter, then the head or the block paths. -/
theorem e_mres {E : Env} (hE : E.Ok) {cb : List (BitVec 8)} (hfix : Fixed E cb)
    (M : uAt 4 cb 376 < 32) (Mm : uAt 4 cb 376 % 16 = E.C.length % 16)
    (Mz : E.C.length % 16 = 0 → uAt 4 cb 376 = 0)
    (hyi : sl cb 0 16 = bytesOfBlock (incN (1 + (E.C.length + 15) / 16) E.J))
    (heki : E.C.length % 16 ≠ 0 → sl cb 16 16 =
      Fips197.encrypt E.key (bytesOfBlock (incN ((E.C.length + 15) / 16) E.J)))
    (ha : uAt 4 cb 380 = 0)
    (hp : Pend E.H (sl cb 64 16) (sl cb 400 (uAt 4 cb 376)) (zeroPad16 E.A ++ E.C))
    {sb : State} (hrun : sb.status = .Running) {r : BitVec 5 → BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} (hCL : E.P.CodeLoaded m) (hv : VK E v)
    (hrg : Rg E 22#5 21#5 0 r) (hm : Mem E E.slot cb 0 m) :
    Reach E.P (mkS sb (E.pl.base + BitVec.ofNat 64 61972) r E.T ps m v) (E.Goal true) := by
  have hl := hfix.len
  have h19 := hrg.x19
  -- 44: ldr w3, [x19, #376]
  have c1 := hm.canRead 376 4 (by omega)
  have v1 := read32_uAt hm.readable 376 (by omega)
  have e1 : r 19#5 + 0x178#64 = E.c + BitVec.ofNat 64 376 := by rw [h19]
  refine Reach.mk hrun (fE hE hCL 44 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_ldrw _ _ (by decide) (by decide) _ (by rw [e1]; exact c1), e1, pc4]
  generalize Memory.read32 m (E.c + BitVec.ofNat 64 376) = w at v1 ⊢
  have ew : w.zeroExtend 64 = BitVec.ofNat 64 (uAt 4 cb 376) := by
    rw [← v1]; apply BitVec.eq_of_toNat_eq; have := w.isLt; simp
  rw [ew]
  -- 45: ldr w24, [x19, #12]
  have c2 := hm.canRead 12 4 (by omega)
  have v2 := yi_load hm.readable (by omega) _ E.J hyi
  have e2 : r 19#5 + 0xc#64 = E.c + BitVec.ofNat 64 12 := by rw [h19]
  refine Reach.mk hrun (fE hE hCL 45 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_ldrw _ _ (by decide) (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    rw [e2]; exact c2), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  rw [e2]
  generalize Memory.read32 m (E.c + BitVec.ofNat 64 12) = w2 at v2 ⊢
  -- 46: ands w23, w3, #15
  refine Reach.mk hrun (fE hE hCL 46 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_ands32 _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  generalize hM : uAt 4 cb 376 = mm at *
  have eand : (BitVec.ofNat 64 mm).truncate 32 &&&
      (0x0000000f0000000f#64 : BitVec 64).truncate 32 = BitVec.ofNat 32 (mm % 16) := by
    rw [show (0x0000000f0000000f#64 : BitVec 64).truncate 32 = 15#32 from rfl]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      show (15 : Nat) % 2 ^ 32 = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [eand, show (BitVec.ofNat 32 (mm % 16)).zeroExtend 64 = BitVec.ofNat 64 (mm % 16) from by
    apply BitVec.eq_of_toNat_eq; simp; omega]
  -- 47: rev w24, w24
  refine Reach.mk hrun (fE hE hCL 47 _ _ rfl rfl) ?_
  rw [AesGcm128.B.ex_rev_w _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  have r24 : (((rev32_64 (((w2.zeroExtend 64).truncate 32).zeroExtend 64)).truncate 32).zeroExtend
      64) = E.ctr (1 + (E.C.length + 15) / 16) := by
    have : (w2.zeroExtend 64).truncate 32 = w2 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 64 by omega]
    rw [this]
    unfold Env.ctr
    rw [← v2]
    rfl
  rw [r24]
  -- 48: b.eq
  refine Reach.mk hrun (fE hE hCL 48 _ _ rfl rfl) ?_
  rw [ex_bcond]
  have cnd : ∀ y : BitVec 32, ConditionHolds CondCode.EQ
      ({ n := y.msb, z := y == 0#32, c := false, v := false } : PState) = (y == 0#32) :=
    fun _ => rfl
  rw [cnd]
  have ez : (BitVec.ofNat 32 (mm % 16) == 0#32) = true ↔ mm % 16 = 0 := by
    rw [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod]
    omega
  by_cases hz : mm % 16 = 0
  · have c0 : E.C.length % 16 = 0 := by omega
    have m00 : mm = 0 := Mz c0
    rw [if_pos (ez.mpr hz), AesGcm128.A.br_to _ _ _ 62492 (by rfl)]
    -- 174: cmp w3, #0
    refine Reach.mk hrun (fE hE hCL 174 _ _ rfl rfl) ?_
    rw [AesGcm128.B.ex_cmp32_imm _ (by decide), pc4]
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    -- 175: cset w0, ne
    refine Reach.mk hrun (fE hE hCL 175 _ _ rfl rfl) ?_
    rw [ex_cset _ (by decide), pc4]
    have ce : ConditionHolds .EQ (AddWithCarry32 ((BitVec.ofNat 64 mm).truncate 32)
        (~~~(((0x000#12 : BitVec 12).zeroExtend 64).truncate 32)) true).2 = true := by
      rw [m00]; decide
    rw [if_pos ce]
    -- 176: b
    refine Reach.mk hrun (fE hE hCL 176 _ _ rfl rfl) ?_
    rw [ex_b, AesGcm128.A.br_to _ _ _ 62432 (by rfl)]
    have pre : PreM E 0 cb := by
      refine ⟨c0, hfix, ?_, Or.inl rfl, ha, ?_⟩
      · rw [hyi, show (E.C.length + 15) / 16 = E.C.length / 16 by omega]
      · rw [m00] at hp; exact hp
    refine e_merge hE pre hrun hCL hv ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ hm
    all_goals
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    · exact hrg.x19
    · exact hrg.x20
    · exact hrg.xin
    · exact hrg.xout
    · exact hrg.x25
    · exact hrg.x26
    · rw [m00]
    · rw [show (E.C.length + 15) / 16 = E.C.length / 16 by omega]
  · rw [if_neg (fun c => hz (ez.mp c)), pc4]
    have c0 : E.C.length % 16 ≠ 0 := by omega
    have hd : Hd E mm (mm % 16) cb :=
      ⟨hfix, hz, rfl, by omega, M, hyi, heki c0, ha, hp⟩
    refine e_head hE hd hrun hCL hv ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ ?_ ?_ ?_ hm
    all_goals
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    · exact hrg.x19
    · exact hrg.x20
    · exact hrg.xin
    · exact hrg.xout
    · exact hrg.x25
    · exact hrg.x26

theorem sym_ectr : lookup "CRYPTO_gcm128_encrypt_ctr32" opensslDebianAesGcmText.symbols =
    some 61796 := by decide +kernel

theorem exp_ectr : "CRYPTO_gcm128_encrypt_ctr32" ∈ opensslDebianAesGcmLib.exports := by
  unfold opensslDebianAesGcmLib; decide +kernel

end AesGcm128.C

open AesGcmDebian in
open Arm64 Arm64.Obj AesGcmFw Sp80038D Fips197 AesGcm128.C in
open AesGcm128.B (sl sl_length read64_uAt read32_uAt read64_fn) in
theorem AesGcmDebian.gcm_encrypt_ctr32_ok_dev :
    publicOk "CRYPTO_gcm128_encrypt_ctr32" (gcmCryptSpec true true 304 gcmRep) := by
  refine publicOk_of 61796 exp_ectr sym_ectr (AesGcm128.A.mem_of_lookup sym_ectr) ?_
  intro pl ex hEnv x R s0 hpc hrun hpre hal hCL
  obtain ⟨roK, kp, ks, key, iv, A, ct, io, x, o⟩ := x
  generalize hE : (⟨pl, ex, s0, roK, kp, ks, key, iv, A, ct, io, x, o, R⟩ : Env) = E
  have goal : Done pl (gcmCryptSpec true true 304 gcmRep pl)
      (roK, kp, ks, key, iv, A, ct, io, x, o) R s0 = E.Goal true := by subst hE; rfl
  rw [goal]
  have e0 : s0.readReg64 .x0 = s0.regs.regs 0#5 := rfl
  have e1 : s0.readReg64 .x1 = s0.regs.regs 1#5 := rfl
  have e2 : s0.readReg64 .x2 = s0.regs.regs 2#5 := rfl
  have e3 : s0.readReg64 .x3 = s0.regs.regs 3#5 := rfl
  have e4 : s0.readReg64 .x4 = s0.regs.regs 4#5 := rfl
  simp only [gcmCryptSpec, gcmCtx, e0, e1, e2, e3, e4, sepConj_assoc] at hpre
  rw [sat_pure_sep] at hpre
  obtain ⟨⟨hks, hlen, hol, hlim, hstream⟩, hpre⟩ := hpre
  rw [sepExists_sepConj, sat_sepExists] at hpre
  obtain ⟨cb, hpre⟩ := hpre
  rw [sepConj_assoc, sat_pure_sep] at hpre
  obtain ⟨⟨hcb, hrep⟩, hpre⟩ := hpre
  have hTal : (s0.sp - BitVec.ofNat 64 112) &&& 0b1111#64 = 0#64 :=
    AesGcmFw.al16_sub _ 112 (by decide) (by decide) hal
  have ok : E.Ok := by
    subst hE
    exact ⟨hEnv, hrun, hks, hol, hlim, by first | exact hstream rfl | exact hstream trivial | exact hstream, hTal⟩
  have hbase : E.pl = pl := by subst hE; rfl
  have hs0 : E.s0 = s0 := by subst hE; rfl
  have hxE : E.x = x := by subst hE; rfl
  have hCl : E.P.CodeLoaded s0.mem := by subst hE; exact hCL
  have hP : E.P = AesGcmFw.P pl ex := by subst hE; rfl
  rw [← hP]
  refine AesGcm128.A.reach_entry hpc ?_
  rw [← hbase]
  have hlen' : (s0.regs.regs 3#5).toNat = E.x.length := by rw [hxE]; exact hlen
  have hrep' : gcmRep E.pl E.c E.kp cb ⟨E.key, some E.iv, E.A, E.ct⟩ := by subst hE; exact hrep
  -- the memory
  have hm0 : s0.mem ⊨ memRegion (E.s0.sp - BitVec.ofNat 64 304) 304 ∗ ((E.c ↦ₛ cb) ∗
      bytesIn E.roK E.kp E.ks ∗ IOAt E.io E.inp E.out E.x E.y E.o 0 ∗
      opensslDebianAesGcmLib.dataInit E.pl ∗ E.R) := by
    subst hE
    refine Satisfies.of_eq hpre ?_
    simp only [IOAt_zero, stackFrame, Env.c, Env.inp, Env.out]
    ac_rfl
  have eT : E.s0.sp - BitVec.ofNat 64 304 + BitVec.ofNat 64 192 = E.T := by
    unfold Env.T; bv_omega
  have hm1 := sat_sep_mono hm0 (memRegion_split (E.s0.sp - BitVec.ofNat 64 304) 192 112 (by omega))
  rw [eT, sepConj_assoc] at hm1
  have hm2 : s0.mem ⊨ memRegion E.T 112 ∗ (memRegion (E.s0.sp - BitVec.ofNat 64 304) 192 ∗
      (E.c ↦ₛ cb) ∗ bytesIn E.roK E.kp E.ks ∗ IOAt E.io E.inp E.out E.x E.y E.o 0 ∗
      opensslDebianAesGcmLib.dataInit E.pl ∗ E.R) := Satisfies.of_eq hm1 (by ac_rfl)
  obtain ⟨u, h0⟩ := frame6 hm2
  unfold Saved at h0
  simp only [sepConj_assoc] at h0
  generalize hr : s0.regs.regs = r at *
  have hr0 : E.s0.regs.regs = r := by rw [hs0, hr]
  have hsp : s0.sp = E.s0.sp := by rw [hs0]
  rw [hsp] at hal ⊢
  have hv0 : VK E s0.vregs.regs := by rw [← hs0]; intro k _ _; rfl
  generalize s0.vregs.regs = v0 at *
  generalize s0.pstate = ps0
  generalize s0.mem = m0 at *
  have hm00 : m0 ⊨ (E.c ↦ₛ cb) ∗ (opensslDebianAesGcmLib.dataInit E.pl ∗
      IOAt E.io E.inp E.out E.x E.y E.o 0 ∗ bytesIn E.roK E.kp E.ks ∗ memRegion (E.T + 96#64) 16 ∗
      memRegion (E.s0.sp - BitVec.ofNat 64 304) 192 ∗ E.R ∗ (E.T ↦₆₄ u 29#5) ∗
      ((E.T + 8#64) ↦₆₄ u 30#5) ∗ ((E.T + 16#64) ↦₆₄ u 19#5) ∗ ((E.T + 24#64) ↦₆₄ u 20#5) ∗
      ((E.T + 32#64) ↦₆₄ u 21#5) ∗ ((E.T + 40#64) ↦₆₄ u 22#5) ∗ ((E.T + 48#64) ↦₆₄ u 23#5) ∗
      ((E.T + 56#64) ↦₆₄ u 24#5) ∗ ((E.T + 64#64) ↦₆₄ u 25#5) ∗ ((E.T + 72#64) ↦₆₄ u 26#5) ∗
      ((E.T + 80#64) ↦₆₄ u 27#5) ∗ ((E.T + 88#64) ↦₆₄ u 28#5)) :=
    Satisfies.of_eq h0 (by ac_rfl)
  have hc : r 0#5 = E.c := by unfold Env.c; rw [hr0]
  have hin : r 1#5 = E.inp := by unfold Env.inp; rw [hr0]
  have hout : r 2#5 = E.out := by unfold Env.out; rw [hr0]
  have hst : r 4#5 = E.stream := by unfold Env.stream; rw [hr0]
  have h3 : r 3#5 = BitVec.ofNat 64 E.x.length := by
    apply BitVec.eq_of_toNat_eq
    rw [hlen', BitVec.toNat_ofNat]
    have := ok.xl
    omega
  have hl : cb.length = 448 := hcb
  -- 0
  refine Reach.mk hrun (fE ok hCl 0 _ _ rfl rfl) ?_
  rw [ex_hint, pc4]
  -- 1: stp x29, x30, [sp, #-112]!
  have s1 := AesGcm128.A.stp_pair (a := E.T) (b := E.T + 8#64) (u := u 29#5) (w := u 30#5)
    (F := ((E.T + 16#64) ↦₆₄ u 19#5) ∗ ((E.T + 24#64) ↦₆₄ u 20#5) ∗
      ((E.T + 32#64) ↦₆₄ u 21#5) ∗ ((E.T + 40#64) ↦₆₄ u 22#5) ∗ ((E.T + 48#64) ↦₆₄ u 23#5) ∗
      ((E.T + 56#64) ↦₆₄ u 24#5) ∗ ((E.T + 64#64) ↦₆₄ u 25#5) ∗ ((E.T + 72#64) ↦₆₄ u 26#5) ∗
      ((E.T + 80#64) ↦₆₄ u 27#5) ∗ ((E.T + 88#64) ↦₆₄ u 28#5) ∗ ((E.c ↦ₛ cb) ∗
      opensslDebianAesGcmLib.dataInit E.pl ∗
      IOAt E.io E.inp E.out E.x E.y E.o 0 ∗ bytesIn E.roK E.kp E.ks ∗ memRegion (E.T + 96#64) 16 ∗
      memRegion (E.s0.sp - BitVec.ofNat 64 304) 192 ∗ E.R))
    (Satisfies.of_eq hm00 (by ac_rfl)) rfl (r 29#5) (r 30#5)
  have eP : E.s0.sp + 0xffffffffffffff90#64 = E.T := by unfold Env.T; bv_omega
  refine Reach.mkC hrun hCl (fE ok hCl 1 _ _ rfl rfl) ?_
  rw [ex_stp64_pre_sp _ _ (by decide) (by decide) _ hal (by rw [eP]; exact s1.1)
    (by rw [eP]; exact s1.2.1), eP, pc4]
  intro hCL1
  simp only [mkS_mem] at hCL1
  have h1 := s1.2.2
  generalize (Memory.write64 (Memory.write64 m0 E.T _) (E.T + 8#64) _) = m1 at h1 hCL1 ⊢
  -- 2
  refine Reach.mk hrun (fE ok hCL1 2 _ _ rfl rfl) ?_
  rw [ex_add_gpr_sp _ (by decide), pc4]
  -- 3
  have s3 := AesGcm128.A.stp_pair (a := E.T + 16#64) (b := E.T + 24#64) (u := u 19#5)
    (w := u 20#5)
    (F := (E.T ↦₆₄ r 29#5) ∗ ((E.T + 8#64) ↦₆₄ r 30#5) ∗
      ((E.T + 32#64) ↦₆₄ u 21#5) ∗ ((E.T + 40#64) ↦₆₄ u 22#5) ∗ ((E.T + 48#64) ↦₆₄ u 23#5) ∗
      ((E.T + 56#64) ↦₆₄ u 24#5) ∗ ((E.T + 64#64) ↦₆₄ u 25#5) ∗ ((E.T + 72#64) ↦₆₄ u 26#5) ∗
      ((E.T + 80#64) ↦₆₄ u 27#5) ∗ ((E.T + 88#64) ↦₆₄ u 28#5) ∗ ((E.c ↦ₛ cb) ∗
      opensslDebianAesGcmLib.dataInit E.pl ∗
      IOAt E.io E.inp E.out E.x E.y E.o 0 ∗ bytesIn E.roK E.kp E.ks ∗ memRegion (E.T + 96#64) 16 ∗
      memRegion (E.s0.sp - BitVec.ofNat 64 304) 192 ∗ E.R))
    (Satisfies.of_eq h1 (by ac_rfl)) (by rw [BitVec.add_assoc]; rfl) (r 19#5) (r 20#5)
  refine Reach.mkC hrun hCL1 (fE ok hCL1 3 _ _ rfl rfl) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ ok.al s3.1 s3.2.1]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false, if_true]
  intro hCL3
  simp only [mkS_mem] at hCL3
  have h3' := s3.2.2
  generalize (Memory.write64 (Memory.write64 m1 (E.T + 16#64) _) (E.T + 16#64 + 8#64) _) = m3
    at h3' hCL3 ⊢
  -- 4: mov x19, x0
  refine Reach.mk hrun (fE ok hCL3 4 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  -- 5
  have s5 := AesGcm128.A.stp_pair (a := E.T + 32#64) (b := E.T + 40#64) (u := u 21#5)
    (w := u 22#5)
    (F := (E.T ↦₆₄ r 29#5) ∗ ((E.T + 8#64) ↦₆₄ r 30#5) ∗
      ((E.T + 16#64) ↦₆₄ r 19#5) ∗ ((E.T + 24#64) ↦₆₄ r 20#5) ∗ ((E.T + 48#64) ↦₆₄ u 23#5) ∗
      ((E.T + 56#64) ↦₆₄ u 24#5) ∗ ((E.T + 64#64) ↦₆₄ u 25#5) ∗ ((E.T + 72#64) ↦₆₄ u 26#5) ∗
      ((E.T + 80#64) ↦₆₄ u 27#5) ∗ ((E.T + 88#64) ↦₆₄ u 28#5) ∗ ((E.c ↦ₛ cb) ∗
      opensslDebianAesGcmLib.dataInit E.pl ∗
      IOAt E.io E.inp E.out E.x E.y E.o 0 ∗ bytesIn E.roK E.kp E.ks ∗ memRegion (E.T + 96#64) 16 ∗
      memRegion (E.s0.sp - BitVec.ofNat 64 304) 192 ∗ E.R))
    (Satisfies.of_eq h3' (by ac_rfl)) (by rw [BitVec.add_assoc]; rfl) (r 21#5) (r 22#5)
  refine Reach.mkC hrun hCL3 (fE ok hCL3 5 _ _ rfl rfl) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ ok.al s5.1 s5.2.1]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false, if_true]
  intro hCL5
  simp only [mkS_mem] at hCL5
  have h5 := s5.2.2
  generalize (Memory.write64 (Memory.write64 m3 (E.T + 32#64) _) (E.T + 32#64 + 8#64) _) = m5
    at h5 hCL5 ⊢
  -- 6, 7
  refine Reach.mk hrun (fE ok hCL5 6 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fE ok hCL5 7 _ _ rfl rfl) ?_
  rw [ex_orr_imm_xzr _ (by decide), pc4]
  -- 8
  have s8 := AesGcm128.A.stp_pair (a := E.T + 64#64) (b := E.T + 72#64) (u := u 25#5)
    (w := u 26#5)
    (F := (E.T ↦₆₄ r 29#5) ∗ ((E.T + 8#64) ↦₆₄ r 30#5) ∗
      ((E.T + 16#64) ↦₆₄ r 19#5) ∗ ((E.T + 24#64) ↦₆₄ r 20#5) ∗ ((E.T + 32#64) ↦₆₄ r 21#5) ∗
      ((E.T + 40#64) ↦₆₄ r 22#5) ∗ ((E.T + 48#64) ↦₆₄ u 23#5) ∗ ((E.T + 56#64) ↦₆₄ u 24#5) ∗
      ((E.T + 80#64) ↦₆₄ u 27#5) ∗ ((E.T + 88#64) ↦₆₄ u 28#5) ∗ ((E.c ↦ₛ cb) ∗
      opensslDebianAesGcmLib.dataInit E.pl ∗
      IOAt E.io E.inp E.out E.x E.y E.o 0 ∗ bytesIn E.roK E.kp E.ks ∗ memRegion (E.T + 96#64) 16 ∗
      memRegion (E.s0.sp - BitVec.ofNat 64 304) 192 ∗ E.R))
    (Satisfies.of_eq h5 (by ac_rfl)) (by rw [BitVec.add_assoc]; rfl) (r 25#5) (r 26#5)
  refine Reach.mkC hrun hCL5 (fE ok hCL5 8 _ _ rfl rfl) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ ok.al s8.1 s8.2.1]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false, if_true]
  intro hCL8
  simp only [mkS_mem] at hCL8
  have h8 := s8.2.2
  generalize (Memory.write64 (Memory.write64 m5 (E.T + 64#64) _) (E.T + 64#64 + 8#64) _) = m8
    at h8 hCL8 ⊢
  -- 9: ldr x0, [x0, #56]
  have rd8 : Readable m8 E.c cb := readable_of_rw (Satisfies.of_eq h8 (Q := (E.c ↦ₛ cb) ∗
    ((E.T ↦₆₄ r 29#5) ∗ ((E.T + 8#64) ↦₆₄ r 30#5) ∗ ((E.T + 16#64) ↦₆₄ r 19#5) ∗
      ((E.T + 24#64) ↦₆₄ r 20#5) ∗ ((E.T + 32#64) ↦₆₄ r 21#5) ∗ ((E.T + 40#64) ↦₆₄ r 22#5) ∗
      ((E.T + 48#64) ↦₆₄ u 23#5) ∗ ((E.T + 56#64) ↦₆₄ u 24#5) ∗ ((E.T + 64#64) ↦₆₄ r 25#5) ∗
      ((E.T + 72#64) ↦₆₄ r 26#5) ∗ ((E.T + 80#64) ↦₆₄ u 27#5) ∗ ((E.T + 88#64) ↦₆₄ u 28#5) ∗
      opensslDebianAesGcmLib.dataInit E.pl ∗
      IOAt E.io E.inp E.out E.x E.y E.o 0 ∗ bytesIn E.roK E.kp E.ks ∗ memRegion (E.T + 96#64) 16 ∗
      memRegion (E.s0.sp - BitVec.ofNat 64 304) 192 ∗ E.R)) (by ac_rfl))
  have M0 := msgRep_cases hl hrep'.2.2.2.2.2
  have c9 := canRead_slice rd8 56 8 (by omega)
  have v9 := read64_uAt rd8 56 (by omega)
  rw [M0.clen] at v9
  have e9 : r 0#5 + 0x38#64 = E.c + BitVec.ofNat 64 56 := by rw [hc]
  refine Reach.mk hrun (fE ok hCL8 9 _ _ rfl rfl) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    rw [e9]; exact c9), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  rw [e9]
  generalize Memory.read64 m8 (E.c + BitVec.ofNat 64 56) = len at v9 ⊢
  change len.toNat = E.C.length at v9
  -- 10: ldr x26, [x19, #392]
  have c10 := canRead_slice rd8 392 8 (by omega)
  have v10 := read64_fn rd8 392 (by omega) hrep'.2.2.2.2.1
  have e10 : r 0#5 + 0x188#64 = E.c + BitVec.ofNat 64 392 := by rw [hc]
  refine Reach.mk hrun (fE ok hCL8 10 _ _ rfl rfl) ?_
  rw [ex_ldr64_gpr _ _ (by decide) (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    rw [e10]; exact c10), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  rw [e10, v10]
  -- 11, 12, 13
  refine Reach.mk hrun (fE ok hCL8 11 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_adds _ _ _ (by decide) (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  refine Reach.mk hrun (fE ok hCL8 12 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_ccmpR _ _ (by decide) (by decide), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  have hlim' := ok.lim
  refine Reach.mk hrun (fE ok hCL8 13 _ _ rfl rfl) ?_
  rw [ex_bcond, AesGcm128.A.hi_limit, if_neg (by
    rw [decide_eq_true_eq, v9, h3]
    simp only [BitVec.toNat_ofNat]
    have := ok.xl
    omega), pc4]
  -- 14
  have s14 := AesGcm128.A.stp_pair (a := E.T + 48#64) (b := E.T + 56#64) (u := u 23#5)
    (w := u 24#5)
    (F := (E.T ↦₆₄ r 29#5) ∗ ((E.T + 8#64) ↦₆₄ r 30#5) ∗
      ((E.T + 16#64) ↦₆₄ r 19#5) ∗ ((E.T + 24#64) ↦₆₄ r 20#5) ∗ ((E.T + 32#64) ↦₆₄ r 21#5) ∗
      ((E.T + 40#64) ↦₆₄ r 22#5) ∗ ((E.T + 64#64) ↦₆₄ r 25#5) ∗ ((E.T + 72#64) ↦₆₄ r 26#5) ∗
      ((E.T + 80#64) ↦₆₄ u 27#5) ∗ ((E.T + 88#64) ↦₆₄ u 28#5) ∗ ((E.c ↦ₛ cb) ∗
      opensslDebianAesGcmLib.dataInit E.pl ∗
      IOAt E.io E.inp E.out E.x E.y E.o 0 ∗ bytesIn E.roK E.kp E.ks ∗ memRegion (E.T + 96#64) 16 ∗
      memRegion (E.s0.sp - BitVec.ofNat 64 304) 192 ∗ E.R))
    (Satisfies.of_eq h8 (by ac_rfl)) (by rw [BitVec.add_assoc]; rfl) (r 23#5) (r 24#5)
  refine Reach.mkC hrun hCL8 (fE ok hCL8 14 _ _ rfl rfl) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ ok.al s14.1 s14.2.1]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false, if_true]
  intro hCL14
  simp only [mkS_mem] at hCL14
  have h14 := s14.2.2
  generalize (Memory.write64 (Memory.write64 m8 (E.T + 48#64) _) (E.T + 48#64 + 8#64) _) = m14
    at h14 hCL14 ⊢
  -- 15, 16
  refine Reach.mk hrun (fE ok hCL14 15 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  refine Reach.mk hrun (fE ok hCL14 16 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  -- 17
  have s17 := AesGcm128.A.stp_pair (a := E.T + 80#64) (b := E.T + 88#64) (u := u 27#5)
    (w := u 28#5)
    (F := (E.T ↦₆₄ r 29#5) ∗ ((E.T + 8#64) ↦₆₄ r 30#5) ∗
      ((E.T + 16#64) ↦₆₄ r 19#5) ∗ ((E.T + 24#64) ↦₆₄ r 20#5) ∗ ((E.T + 32#64) ↦₆₄ r 21#5) ∗
      ((E.T + 40#64) ↦₆₄ r 22#5) ∗ ((E.T + 48#64) ↦₆₄ r 23#5) ∗ ((E.T + 56#64) ↦₆₄ r 24#5) ∗
      ((E.T + 64#64) ↦₆₄ r 25#5) ∗ ((E.T + 72#64) ↦₆₄ r 26#5) ∗ ((E.c ↦ₛ cb) ∗
      opensslDebianAesGcmLib.dataInit E.pl ∗
      IOAt E.io E.inp E.out E.x E.y E.o 0 ∗ bytesIn E.roK E.kp E.ks ∗ memRegion (E.T + 96#64) 16 ∗
      memRegion (E.s0.sp - BitVec.ofNat 64 304) 192 ∗ E.R))
    (Satisfies.of_eq h14 (by ac_rfl)) (by rw [BitVec.add_assoc]; rfl) (r 27#5) (r 28#5)
  refine Reach.mkC hrun hCL14 (fE ok hCL14 17 _ _ rfl rfl) ?_
  rw [ex_stp64_sp _ _ (by decide) (by decide) _ ok.al s17.1 s17.2.1]
  simp (config := { decide := true }) only [pc4, upd_apply, if_false, if_true]
  intro hCL17
  simp only [mkS_mem] at hCL17
  have h17 := s17.2.2
  generalize (Memory.write64 (Memory.write64 m14 (E.T + 80#64) _) (E.T + 80#64 + 8#64) _) = m17
    at h17 hCL17 ⊢
  have hm17 : Mem E E.slot cb 0 m17 :=
    Satisfies.of_eq h17 (by unfold Rest Rest0 Saved Env.slot; rw [hr0]; ac_rfl)
  -- 18
  refine Reach.mk hrun (fE ok hCL17 18 _ _ rfl rfl) ?_
  rw [ex_mov _ _ (by decide) (by decide), pc4]
  -- 19: ldr w1, [x19, #380]
  have c19 := hm17.canRead 380 4 (by omega)
  have v19 := read32_uAt hm17.readable 380 (by omega)
  have e19 : r 0#5 + 0x17c#64 = E.c + BitVec.ofNat 64 380 := by rw [hc]
  refine Reach.mk hrun (fE ok hCL17 19 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_ldrw _ _ (by decide) (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    rw [e19]; exact c19), pc4]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  rw [e19]
  generalize Memory.read32 m17 (E.c + BitVec.ofNat 64 380) = ar at v19 ⊢
  -- 20: str x0, [x19, #56]
  have hw : (len + r 3#5).toNat = E.C.length + E.x.length := by
    rw [BitVec.toNat_add, v9, h3, BitVec.toNat_ofNat]
    have := ok.xl
    omega
  have s20 := hm17.w64 56 (by omega) (len + r 3#5)
  have e20 : r 0#5 + 0x38#64 = E.c + BitVec.ofNat 64 56 := e9
  refine Reach.mkC hrun hCL17 (fE ok hCL17 20 _ _ rfl rfl) ?_
  rw [ex_str64_gpr _ _ (by decide) (by decide) _ (by
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    rw [e20]; exact s20.1), pc4]
  intro hCL20
  simp (config := { decide := true }) only [mkS_mem, upd_apply, if_false, if_true] at hCL20 ⊢
  rw [e20] at hCL20 ⊢
  have hm20 := s20.2
  generalize Memory.write64 m17 (E.c + BitVec.ofNat 64 56) (len + r 3#5) = m20 at hm20 hCL20 ⊢
  obtain ⟨hfix, M⟩ := fixed_entry hl hrep' (len + r 3#5) hw
  have b56 : 56 + (leBytes 8 (len + r 3#5)).length ≤ cb.length := by rw [leBytes_length]; omega
  have keep : ∀ a n, (a + n ≤ 56 ∨ 64 ≤ a) →
      sl (splice cb 56 (leBytes 8 (len + r 3#5))) a n = sl cb a n :=
    fun a n hd => sl_splice_off b56 (by rw [leBytes_length]; omega)
  have keepu : ∀ n a, (a + n ≤ 56 ∨ 64 ≤ a) →
      uAt n (splice cb 56 (leBytes 8 (len + r 3#5))) a = uAt n cb a :=
    fun n a hd => uAt_splice_off b56 (by rw [leBytes_length]; omega)
  generalize splice cb 56 (leBytes 8 (len + r 3#5)) = cb1 at hm20 hfix keep keepu
  -- 21: cbz w1
  refine Reach.mk hrun (fE ok hCL20 21 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_cbzW _ _ (by decide)]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  have ea : ((ar.zeroExtend 64).truncate 32 = 0#32) ↔ uAt 4 cb 380 = 0 := by
    rw [show (ar.zeroExtend 64).truncate 32 = ar from by
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 64 by omega],
      ← v19, ← BitVec.toNat_inj]
    rfl
  by_cases ha : uAt 4 cb 380 = 0
  · rw [decide_eq_true (ea.mpr ha), if_pos (show (true != false) = true from rfl),
      AesGcm128.A.br_to _ _ _ 61972 (by rfl)]
    rcases M.state with h | ⟨_, hp⟩
    · exact absurd ha h.1
    refine e_mres ok hfix (by rw [keepu 4 376 (by omega)]; exact M.mlt)
      (by rw [keepu 4 376 (by omega)]; exact M.mmod)
      (by rw [keepu 4 376 (by omega)]; exact M.mzero)
      (by rw [keep 0 16 (by omega)]; exact M.yi)
      (by rw [keep 16 16 (by omega)]; exact M.eki)
      (by rw [keepu 4 380 (by omega)]; exact ha)
      (by rw [keepu 4 376 (by omega), keep 64 16 (by omega),
            keep 400 _ (by omega)]; exact hp)
      hrun hCL20 hv0 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ hm20
    all_goals
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    · exact hc
    · rw [Nat.sub_zero]; exact h3
    · rw [hin]; exact (BitVec.add_zero _).symm
    · rw [hout]; exact (BitVec.add_zero _).symm
    · exact hst
  rw [decide_eq_false (fun c => ha (ea.mp c)),
    if_neg (show ¬ ((false != false) = true) by decide), pc4]
  rcases M.state with ⟨_, hct, hm0', hp⟩ | h
  rotate_left
  · exact absurd h.1 ha
  have C0 : E.C.length = 0 := by unfold Env.C; rw [hct]; rfl
  have yi1 : sl cb1 0 16 = bytesOfBlock (incN 1 E.J) := by
    rw [keep 0 16 (by omega)]
    have := M.yi
    rwa [show 1 + ((E.ct.getD []).length + 15) / 16 = 1 from by
      rw [hct]; rfl] at this
  have p1 : Pend E.H (bytesOfBlock 0#128) (sl cb1 64 16) (zeroPad16 E.A) := by
    rw [keep 64 16 (by omega)]; exact hp
  -- 22: cbnz x3
  refine Reach.mk hrun (fE ok hCL20 22 _ _ rfl rfl) ?_
  rw [AesGcm128.A.ex_cbnz64 _ (by decide)]
  simp (config := { decide := true }) only [upd_apply, if_false, if_true]
  have e3z : (r 3#5 = 0#64) ↔ E.x.length = 0 := by
    rw [← BitVec.toNat_inj, hlen']; rfl
  by_cases hz : E.x.length = 0
  · rw [if_pos (e3z.mpr hz), pc4]
    refine e_gmult ok hfix hz C0 yi1 (by rw [keepu 4 376 (by omega)]; exact hm0') p1 hrun hCL20
      hv0 ?_ hm20
    simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    exact hc
  · rw [if_neg (fun c => hz (e3z.mp c)), AesGcm128.A.br_to _ _ _ 62400 (by rfl)]
    refine e_ares ok hfix (by omega) C0 yi1 p1 hrun hCL20 hv0 ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ hm20
    all_goals
      simp (config := { decide := true }) only [upd_apply, if_false, if_true]
    · exact hc
    · rw [Nat.sub_zero]; exact h3
    · rw [hin]; exact (BitVec.add_zero _).symm
    · rw [hout]; exact (BitVec.add_zero _).symm
    · exact hst

end
end

section
open AesGcmDebian

theorem solution :
    publicOk "CRYPTO_gcm128_encrypt_ctr32" (gcmCryptSpec true true 304 gcmRep) := by
  apply AesGcmDebian.gcm_encrypt_ctr32_ok_dev <;> assumption

end
