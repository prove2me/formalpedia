-- Prove2me | solution 1 for AesGcmDebian.publicOk_armv8_aes_gcm_encrypt_decrypt_v2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T12:22:46.603606+00:00
-- url     : https://prove2.me/submissions/71f80cb1-6e5c-4a12-89cc-0eb111af6745

import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_ab.hex_37.Thm_Arm64Facts_steps_codeLoaded_v2
import Definitions.hex_da.hex_f0.Def_AesGcmDebian_InputNoWrap
import Theorems.hex_b1.hex_d4.Thm_AesGcmDebian_publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2
import Theorems.hex_be.hex_e6.Thm_AesGcmDebian_publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2
import Theorems.hex_e7.hex_7a.Thm_AesGcmDebian_publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2
import Theorems.hex_00.hex_e7.Thm_AesGcmDebian_publicOk_unroll8_eor3_aes_gcm_dec_128_kernel_v2
import Theorems.hex_bd.hex_77.Thm_AesGcmDebian_publicOk_unroll8_eor3_aes_gcm_dec_192_kernel_v2
import Theorems.hex_87.hex_af.Thm_AesGcmDebian_publicOk_unroll8_eor3_aes_gcm_dec_256_kernel_v2

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmArmv8

open Arm64 Arm64.Obj

theorem beq_false_of_mask {w K A M C : BitVec 32} (hK : w &&& K = A) (h : C &&& K ≠ A &&& M) :
    (w &&& M == C) = false := by
  simp only [beq_eq_false_iff_ne]
  intro he; apply h; rw [← he, ← hK, BitVec.and_assoc, BitVec.and_comm M K, ← BitVec.and_assoc]

theorem beq_false_of_mask' {w K A C : BitVec 32} (hK : w &&& K = A) (h : C &&& K ≠ A) :
    (w == C) = false := by
  simp only [beq_eq_false_iff_ne]
  intro he; apply h; rw [← he, hK]

theorem decode_b_class (w : BitVec 32) (hK : w &&& 0x7c000000#32 = 0x14000000#32) :
    decode w = some (if w.getLsbD 31 then .bl (((w.extractLsb' 0 26).signExtend 64) <<< 2)
      else .b (((w.extractLsb' 0 26).signExtend 64) <<< 2)) := by
  rw [decode]
  simp only [beq_false_of_mask' hK (C := 0xd503201f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4000001#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4200000#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd503201f#32) (M := 0xfffff01f#32) (by decide),
    beq_false_of_mask hK (C := 0#32) (M := 0xffff0000#32) (by decide),
    beq_false_of_mask hK (C := 0xd50b7420#32) (M := 0xffffffe0#32) (by decide),
    beq_false_of_mask hK (C := 0x10000000#32) (M := 0x1f000000#32) (by decide),
    beq_false_of_mask hK (C := 0x11000000#32) (M := 0x1f800000#32) (by decide),
    beq_false_of_mask hK (C := 0x12000000#32) (M := 0x1f800000#32) (by decide),
    beq_false_of_mask hK (C := 0x12800000#32) (M := 0x1f800000#32) (by decide),
    beq_false_of_mask hK (C := 0x13000000#32) (M := 0x1f800000#32) (by decide),
    beq_false_of_mask hK (C := 0x13800000#32) (M := 0x7f800000#32) (by decide), hK]
  cases h : w.getLsbD 31 <;> simp [h]

theorem hi_bits27 (D : BitVec 64) (h1 : -(2^27:Int) ≤ D.toInt) (h2 : D.toInt < 2^27) :
    ∀ i, 27 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 27 := by
  intro i hi1 hi2
  rw [BitVec.toInt_eq_toNat_cond] at h1 h2
  have hlt := D.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  interval_cases i <;> (try simp only [decide_eq_decide]) <;> (try split at h1) <;> omega

theorem lo_bits2 (D : BitVec 64) (h : D.toNat % 4 = 0) : ∀ i, i < 2 → D.getLsbD i = false := by
  intro i hi
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  generalize D.toNat = n at h ⊢
  interval_cases i <;> simp <;> omega


/-- A relocated `BL` (template `0x94000000`) calls its target. -/
theorem decode_branchWord_bl {P T : BitVec 64} (hr : BranchInRange P T) :
    decode (branchWord 0x94000000#32 P T) = some (.bl (T - P)) := by
  have hm : ((0x94000000#32 &&& 0xfc000000#32) ||| (((T - P) >>> 2).setWidth 32 &&& 0x03ffffff#32))
      &&& 0x7c000000#32 = 0x14000000#32 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
    interval_cases i <;> simp
  have h31 : ((0x94000000#32 &&& 0xfc000000#32) ||| (((T - P) >>> 2).setWidth 32 &&& 0x03ffffff#32)).getLsbD 31
      = true := by simp
  have hoff : ((((0x94000000#32 &&& 0xfc000000#32) ||| (((T - P) >>> 2).setWidth 32 &&& 0x03ffffff#32)).extractLsb' 0 26).signExtend 64)
      <<< 2 = T - P := by
    have hlo := lo_bits2 _ hr.1
    have hhi := hi_bits27 _ hr.2.1 hr.2.2
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth,
      BitVec.msb_eq_getLsbD_last]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      first | exact hlo _ (by omega) | exact hhi _ (by omega) (by omega) |
        exact (hhi _ (by omega) (by omega)).symm | rfl
  rw [branchWord, decode_b_class _ hm, h31, if_pos rfl, hoff]

/-! ## Decoding by masks -/

theorem gd_decode_adr_class (w : BitVec 32) (hK : w &&& 0x1f000000#32 = 0x10000000#32) :
    decode w = some (.adr (w.getLsbD 31) (Reg.fromZRBits (w.extractLsb' 0 5))
      (if w.getLsbD 31 then ((w.extractLsb' 5 19 ++ w.extractLsb' 29 2).signExtend 64) <<< 12
       else (w.extractLsb' 5 19 ++ w.extractLsb' 29 2).signExtend 64)) := by
  rw [decode]
  simp only [beq_false_of_mask' hK (C := 0xd503201f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4000001#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4200000#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd503201f#32) (M := 0xfffff01f#32) (by decide),
    beq_false_of_mask hK (C := 0#32) (M := 0xffff0000#32) (by decide),
    beq_false_of_mask hK (C := 0xd50b7420#32) (M := 0xffffffe0#32) (by decide), hK]
  simp

theorem gd_decode_addimm_class (w : BitVec 32) (hK : w &&& 0x1f800000#32 = 0x11000000#32) :
    decode w = some (
      let op := AddSubOp.ofBits (w.getLsbD 30) (w.getLsbD 29)
      .addSubImm (RegWidth.ofBool (w.getLsbD 31)) op
        (if op.setsFlags then Reg.fromZRBits (w.extractLsb' 0 5) else Reg.fromSPBits (w.extractLsb' 0 5))
        (Reg.fromSPBits (w.extractLsb' 5 5)) (w.extractLsb' 10 12) (w.getLsbD 22)) := by
  rw [decode]
  simp only [beq_false_of_mask' hK (C := 0xd503201f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4000001#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd4200000#32) (M := 0xffe0001f#32) (by decide),
    beq_false_of_mask hK (C := 0xd503201f#32) (M := 0xfffff01f#32) (by decide),
    beq_false_of_mask hK (C := 0#32) (M := 0xffff0000#32) (by decide),
    beq_false_of_mask hK (C := 0xd50b7420#32) (M := 0xffffffe0#32) (by decide),
    beq_false_of_mask hK (C := 0x10000000#32) (M := 0x1f000000#32) (by decide), hK]
  simp

/-- The word `ldr x2, [x2]`. -/
def GLdr (A : BitVec 32) (n : BitVec 5) : Prop :=
  A = 0xf9400042#32 ∧ n = 2#5

/-- The word `adrp x2` with its immediate cleared. -/
def GAdrp (W : BitVec 32) (n : BitVec 5) : Prop :=
  W = 0x90000002#32 ∧ n = 2#5

theorem gd_decode_ldr (w A : BitVec 32) (n : BitVec 5) (hA : GLdr A n)
    (hK : w &&& 0xffc003ff#32 = A) :
    decode w = some (.ldr .W64 .X64 false (.gpr n)
      (.Offset (.gpr n) (((w.extractLsb' 10 12).zeroExtend 64) <<< 3))) := by
  obtain ⟨rfl, hn⟩ := hA
  · rw [decode]
    simp (config := {maxSteps := 4000000}) (disch := decide) only [beq_false_of_mask hK,
      beq_false_of_mask' hK, Bool.false_and, Bool.or_false, if_false, Bool.false_eq_true]
    have hb := fun i => (show (w.getLsbD i && (0xffc003ff#32 : BitVec 32).getLsbD i) = _ by
      rw [← BitVec.getLsbD_and, hK])
    have hc : (w &&& 0x3f000000#32 == 0x39000000#32) = true := by
      simp only [beq_iff_eq]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := hb i
      simp only [BitVec.getLsbD_and] at this ⊢
      interval_cases i <;> simp_all
    have e30 : BitVec.extractLsb' 30 2 w = 3#2 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := hb (30 + i)
      simp only [BitVec.getLsbD_extractLsb'] at this ⊢
      interval_cases i <;> simp_all
    have e22 : BitVec.extractLsb' 22 2 w = 1#2 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := hb (22 + i)
      simp only [BitVec.getLsbD_extractLsb'] at this ⊢
      interval_cases i <;> simp_all
    have e0 : BitVec.extractLsb' 0 5 w = n := by
      subst hn
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := hb (0 + i)
      simp only [BitVec.getLsbD_extractLsb'] at this ⊢
      interval_cases i <;> simp_all
    have e5 : BitVec.extractLsb' 5 5 w = n := by
      subst hn
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have := hb (5 + i)
      simp only [BitVec.getLsbD_extractLsb'] at this ⊢
      interval_cases i <;> simp_all
    rw [if_pos hc, e30, e22, e0, e5]
    subst hn
    rfl

/-! ## Page arithmetic -/

theorem gd_hi_bits32 (D : BitVec 64) (h1 : -(2^32:Int) ≤ D.toInt) (h2 : D.toInt < 2^32) :
    ∀ i, 32 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 32 := by
  intro i hi1 hi2
  rw [BitVec.toInt_eq_toNat_cond] at h1 h2
  have hlt := D.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  interval_cases i <;> (try simp only [decide_eq_decide]) <;> (try split at h1) <;> omega

theorem gd_hi_bits20 (D : BitVec 64) (h1 : -(2^20:Int) ≤ D.toInt) (h2 : D.toInt < 2^20) :
    ∀ i, 20 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 20 := by
  intro i hi1 hi2
  rw [BitVec.toInt_eq_toNat_cond] at h1 h2
  have hlt := D.isLt
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  interval_cases i <;> (try simp only [decide_eq_decide]) <;> (try split at h1) <;> omega

theorem gd_pageOf_eq (x : BitVec 64) : pageOf x = (x >>> 12) <<< 12 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [pageOf, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp

theorem gd_pageOf_toNat (x : BitVec 64) : (pageOf x).toNat = x.toNat / 4096 * 4096 := by
  rw [gd_pageOf_eq]; simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]; omega

theorem gd_lo_bits (a b : BitVec 64) : ∀ i, i < 12 → (pageOf a - pageOf b).getLsbD i = false := by
  intro i hi
  have h : (pageOf a - pageOf b).toNat % 4096 = 0 := by
    rw [BitVec.toNat_sub, gd_pageOf_toNat, gd_pageOf_toNat]
    have := a.isLt; have := b.isLt; omega
  simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
  generalize (pageOf a - pageOf b).toNat = n at h ⊢
  interval_cases i <;> simp <;> omega

theorem gd_pageOf_add_lo (T : BitVec 64) : pageOf T + (T &&& 0xfff#64) = T := by
  apply BitVec.eq_of_toNat_eq
  have h2 : (T &&& 0xfff#64).toNat = T.toNat % 4096 := by
    rw [BitVec.toNat_and]
    have : (0xfff#64 : BitVec 64).toNat = 2 ^ 12 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod]
  rw [BitVec.toNat_add, gd_pageOf_toNat, h2]
  have := T.isLt; omega

theorem gd_page_add_lo (T : BitVec 64) : pageOf T + (T.extractLsb' 0 12).setWidth 64 = T := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, gd_pageOf_toNat]
  simp [BitVec.toNat_setWidth, BitVec.extractLsb'_toNat]
  have := T.isLt; omega

/-! ## `ADRP xN` -/

theorem gd_adrpW_mask {W : BitVec 32} {n : BitVec 5} (hW : GAdrp W n) (D : BitVec 64) :
    adrpWordOff W D &&& 0x1f000000#32 = 0x10000000#32 := by
  obtain ⟨rfl, -⟩ := hW
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrpWordOff, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp

theorem gd_adrpW_31 {W : BitVec 32} {n : BitVec 5} (hW : GAdrp W n) (D : BitVec 64) :
    (adrpWordOff W D).getLsbD 31 = true := by
  obtain ⟨rfl, -⟩ := hW; simp [adrpWordOff]

theorem gd_adrpW_rd {W : BitVec 32} {n : BitVec 5} (hW : GAdrp W n) (D : BitVec 64) :
    (adrpWordOff W D).extractLsb' 0 5 = n := by
  obtain ⟨rfl, rfl⟩ := hW
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrpWordOff, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp

theorem gd_adrpW_off {W : BitVec 32} {n : BitVec 5} (hW : GAdrp W n) (D : BitVec 64)
    (hlo : ∀ i, i < 12 → D.getLsbD i = false)
    (hhi : ∀ i, 32 ≤ i → i < 64 → D.getLsbD i = D.getLsbD 32) :
    ((adrpWordOff W D).extractLsb' 5 19 ++ (adrpWordOff W D).extractLsb' 29 2).signExtend 64 <<< 12
      = D := by
  obtain ⟨rfl, -⟩ := hW
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrpWordOff, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_signExtend,
      BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.msb_append, BitVec.getMsbD]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      first | exact hlo _ (by omega) | exact hhi _ (by omega) (by omega) |
        exact (hhi _ (by omega) (by omega)).symm

theorem gd_decode_adrp {W : BitVec 32} {n : BitVec 5} (hW : GAdrp W n) {P T : BitVec 64}
    (hr : AdrpInRange P T) :
    decode (adrpWord W P T) = some (.adr true (.gpr n) (pageOf T - pageOf P)) := by
  rw [adrpWord, gd_decode_adr_class _ (gd_adrpW_mask hW _), gd_adrpW_31 hW, gd_adrpW_rd hW,
    gd_adrpW_off hW _ (gd_lo_bits T P) (gd_hi_bits32 _ hr.1 hr.2)]
  obtain ⟨-, rfl⟩ := hW; rfl

/-! ## `LDR xN, [xN, :lo12:]` -/

theorem gd_lo12W_mask {A : BitVec 32} {n : BitVec 5} (hA : GLdr A n) (T : BitVec 64) :
    lo12Word 3 A T &&& 0xffc003ff#32 = A := by
  obtain ⟨rfl, -⟩ := hA
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp

theorem gd_lo12_imm (A : BitVec 32) (T : BitVec 64) (hal : T &&& 7#64 = 0#64) :
    ((lo12Word 3 A T).extractLsb' 10 12).zeroExtend 64 <<< 3 = T &&& 0xfff#64 := by
  have hb : ∀ i, i < 3 → T.getLsbD i = false := by
    intro i hi
    have := congrArg (fun x => x.getLsbD i) hal
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_zero] at this
    interval_cases i <;> simp_all
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lo12Word, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight]
  interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;> exact hb _ (by omega)

theorem gd_decode_ldr_lo12 {A : BitVec 32} {n : BitVec 5} (hA : GLdr A n) (T : BitVec 64)
    (hal : Lo12Aligned 3 T) :
    decode (lo12Word 3 A T) =
      some (.ldr .W64 .X64 false (.gpr n) (.Offset (.gpr n) (T &&& 0xfff#64))) := by
  rw [gd_decode_ldr _ A n hA (gd_lo12W_mask hA T), gd_lo12_imm A T hal]

/-! ## `ADD xN, xN, :lo12:` (the relaxed `LDR`) -/

theorem gd_ldrToAdd {A : BitVec 32} {n : BitVec 5} (hA : GLdr A n) :
    ldrToAddWord A = 0x91000042#32 ∧ n = 2#5 := by
  obtain ⟨rfl, rfl⟩ := hA
  exact ⟨by decide, rfl⟩

theorem gd_decode_add {A : BitVec 32} {n : BitVec 5} (hA : GLdr A n) (T : BitVec 64) :
    decode (lo12Word 0 (ldrToAddWord A) T) =
      some (.addSubImm .W64 .ADD (.gpr n) (.gpr n) (T.extractLsb' 0 12) false) := by
  obtain ⟨hB, rfl⟩ := gd_ldrToAdd hA
  rw [hB]
  have hm : lo12Word 0 (ldrToAddWord A) T &&& 0x1f800000#32 = 0x11000000#32 := by
    rw [hB]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  rw [hB] at hm
  rw [gd_decode_addimm_class _ hm]
  have b31 : (lo12Word 0 (ldrToAddWord A) T).getLsbD 31 = true := by rw [hB]; simp [lo12Word]
  have b30 : (lo12Word 0 (ldrToAddWord A) T).getLsbD 30 = false := by rw [hB]; simp [lo12Word]
  have b29 : (lo12Word 0 (ldrToAddWord A) T).getLsbD 29 = false := by rw [hB]; simp [lo12Word]
  have b22 : (lo12Word 0 (ldrToAddWord A) T).getLsbD 22 = false := by rw [hB]; simp [lo12Word]
  rw [hB] at b31 b30 b29 b22
  rw [b31, b30, b29, b22]
  have imm : (lo12Word 0 (ldrToAddWord A) T).extractLsb' 10 12 = T.extractLsb' 0 12 := by
    rw [hB]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth]
    interval_cases i <;> simp
  rw [hB] at imm
  rw [imm]
  have r0 : (lo12Word 0 0x91000042#32 T).extractLsb' 0 5 = 2#5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  have r5 : (lo12Word 0 0x91000042#32 T).extractLsb' 5 5 = 2#5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [lo12Word, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  rw [r0, r5]; rfl

/-! ## `ADR xN` (the relaxed `LDR` after a `NOP`) -/

theorem gd_adrTmpl {A : BitVec 32} {n : BitVec 5} (hA : GLdr A n) :
    adrTemplate A = 0x10000002#32 ∧ n = 2#5 := by
  obtain ⟨rfl, rfl⟩ := hA
  exact ⟨by decide, rfl⟩

theorem gd_decode_adr {A : BitVec 32} {n : BitVec 5} (hA : GLdr A n) {P T : BitVec 64}
    (hr : AdrInRange P T) :
    decode (adrWord (adrTemplate A) P T) = some (.adr false (.gpr n) (T - P)) := by
  have hhi := gd_hi_bits20 _ hr.1 hr.2
  rw [adrWord]
  generalize T - P = D at hhi
  obtain ⟨hB, rfl⟩ := gd_adrTmpl hA
  rw [hB]
  have hm : adrWordOff (adrTemplate A) D &&& 0x1f000000#32 = 0x10000000#32 := by
    rw [hB]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrWordOff, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  rw [hB] at hm
  rw [gd_decode_adr_class _ hm]
  have b31 : (adrWordOff (adrTemplate A) D).getLsbD 31 = false := by rw [hB]; simp [adrWordOff]
  rw [hB] at b31
  rw [b31, if_neg (by decide)]
  have hoff : ((adrWordOff (adrTemplate A) D).extractLsb' 5 19 ++
      (adrWordOff (adrTemplate A) D).extractLsb' 29 2).signExtend 64 = D := by
    rw [hB]
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrWordOff, BitVec.getLsbD_signExtend, BitVec.getLsbD_append,
      BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_setWidth, BitVec.msb_append, BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp <;> (try simp only [← BitVec.getLsbD_eq_getElem]) <;>
      first | rfl | exact hhi _ (by omega) (by omega) |
        exact (hhi _ (by omega) (by omega)).symm
  rw [hB] at hoff
  rw [hoff]
  have r0 : (adrWordOff 0x10000002#32 D).extractLsb' 0 5 = 2#5 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [adrWordOff, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft]
    interval_cases i <;> simp
  rw [r0]; rfl

theorem gd_decode_nop : decode nopWord = some .nop := by decide

end AesGcmArmv8
end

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

/-- Left commutativity of separating conjunction: `P ∗ (Q ∗ R) = Q ∗ (P ∗ R)`. -/
theorem sepConj_left_comm (P Q R : SepProp) : (P ∗ (Q ∗ R)) = (Q ∗ (P ∗ R)) := by
  rw [← sepConj_assoc, sepConj_comm P Q, sepConj_assoc]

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

/-- Register reads of the entry state, as `mkS` sees them. -/
theorem readGpr_eq (s : State) (i : BitVec 5) (h : i ≠ 31#5) :
    s.readReg64 (.gpr i) = s.regs.regs i := by
  simp [State.readReg64, RegFile.read, h]

end AesGcmFw
end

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

theorem text_weak : opensslDebianAesGcmText.weakRefs = [] := by unfold opensslDebianAesGcmText; rfl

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
theorem armcapUniform {pl : Placement} {ex : String → Option (State → State)} (h : EnvOk pl ex) :
    ArmcapUniform pl := h.2.2.1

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

/-! ## Function addresses -/

theorem fnAddr_of {pl : Placement} {name : String} {off : Nat}
    (h : lookup name opensslDebianAesGcmText.symbols = some off) :
    opensslDebianAesGcmLib.fnAddr pl name = pl.base + BitVec.ofNat 64 off := by
  simp only [PlacedLib.fnAddr, lib_text, h, Option.getD_some]

end AesGcmFw
end

section
/-! The 130 unrelocated words of `armv8_aes_gcm_encrypt` and `armv8_aes_gcm_decrypt`: the two
functions assemble to the same words and differ only in the targets of their calls. -/

set_option autoImplicit false

namespace AesGcmArmv8

def W : List (BitVec 32) := [
  0xd503245f#32, 0xaa0303e6#32, 0xd503233f#32, 0xa9be7bfd#32, 0xaa0103e7#32, 0x910003fd#32,
  0xaa0503e3#32, 0xb940f0c1#32, 0xf9000bf3#32, 0x927cec53#32, 0x7100303f#32, 0x54000620#32,
  0x7100383f#32, 0x54000320#32, 0x7100283f#32, 0x54000121#32, 0x90000002#32, 0xf9400042#32,
  0xd37df261#32, 0xaa0603e5#32, 0xb9400042#32, 0x36600ba2#32, 0xaa0703e2#32, 0x94000000#32,
  0xaa1303e0#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0xd50323bf#32, 0xd2800001#32, 0xd2800002#32,
  0xd2800003#32, 0xd2800004#32, 0xd2800005#32, 0xd2800006#32, 0xd2800007#32, 0xd2800010#32,
  0xd2800011#32, 0xd65f03c0#32, 0x90000002#32, 0xf9400042#32, 0xd37df261#32, 0xaa0603e5#32,
  0xb9400042#32, 0x366006e2#32, 0xaa0703e2#32, 0x94000000#32, 0xaa1303e0#32, 0xf9400bf3#32,
  0xa8c27bfd#32, 0xd50323bf#32, 0xd2800001#32, 0xd2800002#32, 0xd2800003#32, 0xd2800004#32,
  0xd2800005#32, 0xd2800006#32, 0xd2800007#32, 0xd2800010#32, 0xd2800011#32, 0xd65f03c0#32,
  0x90000002#32, 0xf9400042#32, 0xd37df261#32, 0xaa0603e5#32, 0xb9400042#32, 0x36600222#32,
  0xaa0703e2#32, 0x94000000#32, 0xaa1303e0#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0xd50323bf#32,
  0xd2800001#32, 0xd2800002#32, 0xd2800003#32, 0xd2800004#32, 0xd2800005#32, 0xd2800006#32,
  0xd2800007#32, 0xd2800010#32, 0xd2800011#32, 0xd65f03c0#32, 0xaa0703e2#32, 0x94000000#32,
  0xaa1303e0#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0xd50323bf#32, 0xd2800001#32, 0xd2800002#32,
  0xd2800003#32, 0xd2800004#32, 0xd2800005#32, 0xd2800006#32, 0xd2800007#32, 0xd2800010#32,
  0xd2800011#32, 0xd65f03c0#32, 0xaa0703e2#32, 0x94000000#32, 0xaa1303e0#32, 0xf9400bf3#32,
  0xa8c27bfd#32, 0xd50323bf#32, 0xd2800001#32, 0xd2800002#32, 0xd2800003#32, 0xd2800004#32,
  0xd2800005#32, 0xd2800006#32, 0xd2800007#32, 0xd2800010#32, 0xd2800011#32, 0xd65f03c0#32,
  0xaa0703e2#32, 0x94000000#32, 0xaa1303e0#32, 0xf9400bf3#32, 0xa8c27bfd#32, 0xd50323bf#32,
  0xd2800001#32, 0xd2800002#32, 0xd2800003#32, 0xd2800004#32, 0xd2800005#32, 0xd2800006#32,
  0xd2800007#32, 0xd2800010#32, 0xd2800011#32, 0xd65f03c0#32]

end AesGcmArmv8
end

section
/-! # Instruction fetch for the two dispatch functions: plain words, calls and the GOT loads of
`OPENSSL_armcap_P` -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmArmv8

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw

/-- The text offsets of `armv8_aes_gcm_encrypt` and `armv8_aes_gcm_decrypt`. -/
def IsF (F : Nat) : Prop := F = 64292 ∨ F = 64812

/-- Two adjacent slices from one: the code is traversed once for both functions. -/
theorem slice_append {F : Nat} {A B : List (BitVec 32)} (h : Slice F (A ++ B)) :
    Slice F A ∧ Slice (F + 4 * A.length) B := by
  have hA : (A.flatMap bytesOfWordLE).length = 4 * A.length := by
    clear h
    induction A with
    | nil => rfl
    | cons a A ih =>
      rw [List.flatMap_cons, List.length_append, ih, length_bytesOfWordLE, List.length_cons]; omega
  unfold Slice at h ⊢
  rw [List.flatMap_append, List.length_append, Nat.mul_add] at h
  constructor
  · have := congrArg (List.take (4 * A.length)) h
    rwa [List.take_take, Nat.min_eq_left (by omega), List.take_left' hA] at this
  · have := congrArg (List.drop (4 * A.length)) h
    rwa [List.drop_take, List.drop_drop, List.drop_left' hA, Nat.add_sub_cancel_left] at this

theorem sl_both : Slice 64292 (W ++ W) := by unfold Slice; decide +kernel

theorem sl_enc : Slice 64292 W := (slice_append sl_both).1
theorem sl_dec : Slice 64812 W := (slice_append sl_both).2

theorem sl {F : Nat} (h : IsF F) : Slice F W := by
  rcases h with rfl | rfl
  exacts [sl_enc, sl_dec]

/-- Instruction indices that carry a relocation. -/
def relIdx : List Nat := [16, 17, 23, 38, 39, 45, 60, 61, 67, 83, 99, 115]

theorem reloc_free_enc : ∀ i < 130, i ∉ relIdx →
    opensslDebianAesGcmText.relocAt? (64292 + 4 * i) = none := by decide +kernel
theorem reloc_free_dec : ∀ i < 130, i ∉ relIdx →
    opensslDebianAesGcmText.relocAt? (64812 + 4 * i) = none := by decide +kernel

/-- Fetch of a plain instruction `i` of either function, at text offset `off`. -/
theorem fe {pl : Placement} {X : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmLib.Placeable pl) (hCL : (P pl X).CodeLoaded m) {F : Nat} (hF : IsF F)
    (i off : Nat) {w : BitVec 32} {ins : Instr} (hw : W[i]? = some w)
    (hoff : off = F + 4 * i) (hr : i ∉ relIdx) (hd : decode w = some ins) :
    (P pl X).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins := by
  have hi : i < 130 := (List.getElem?_eq_some_iff.mp hw).1
  refine fetch_slice hP hCL (sl hF) i off hw ⟨hoff, ?_, ?_⟩ ?_ hd
  · rcases hF with rfl | rfl <;> omega
  · rcases hF with rfl | rfl <;> omega
  · rw [hoff]
    rcases hF with rfl | rfl
    exacts [reloc_free_enc i hi hr, reloc_free_dec i hi hr]

theorem wordAt_W {F : Nat} (hF : IsF F) (i : Nat) {w : BitVec 32} (hw : W[i]? = some w)
    (off : Nat) (hoff : off = F + 4 * i) : opensslDebianAesGcmText.wordAt off = w := by
  obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp hw
  rw [hoff, wordAt_of_slice (sl hF) i hi, e]

/-! ## Calls -/

/-- The `BL sym` at offset `off` (a `call26` relocation to the block symbol `sym` at offset
`tgt`). -/
theorem fetch_bl {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl)
    {X : String → Option (State → State)} {m : Memory} (hCL : (P pl X).CodeLoaded m)
    {off tgt : Nat} (sym : String)
    (hal : off % 4 = 0 ∧ off + 4 ≤ 66656)
    (hr : opensslDebianAesGcmText.relocAt? off = some { off := off, kind := .call26, sym := sym })
    (hw : opensslDebianAesGcmText.wordAt off = 0x94000000#32)
    (hlk : lookup sym opensslDebianAesGcmText.symbols = some tgt)
    (hb2b : opensslDebianAesGcmText.b2bNext? { off := off, kind := .call26, sym := sym } = none)
    (hrel1 : opensslDebianAesGcmText.relaxableAt off = false)
    (hrel2 : opensslDebianAesGcmText.relaxableAt (off - 4) = false) :
    (P pl X).fetchMem m (pl.base + BitVec.ofNat 64 off) =
      some (.bl (pl.base + BitVec.ofNat 64 tgt - (pl.base + BitVec.ofNat 64 off))) := by
  rw [fetch_word hP hCL hal.1 hal.2]
  have htg : opensslDebianAesGcmText.target pl { off := off, kind := .call26, sym := sym } =
      pl.base + BitVec.ofNat 64 tgt := by
    rw [CodeBlock.target, CodeBlock.resolve]; simp only [hlk]
    simp [addSignedAddr]
  have hT : opensslDebianAesGcmText.relocTarget pl off { off := off, kind := .call26, sym := sym } =
      pl.base + BitVec.ofNat 64 tgt := by
    rw [CodeBlock.relocTarget, hb2b]
    split <;> simp_all
  have hpl : opensslDebianAesGcmText.Placeable pl := textPlaceable hP
  have hmem : ({ off := off, kind := .call26, sym := sym } : RelocEntry) ∈
      opensslDebianAesGcmText.relocs := List.mem_of_find?_eq_some hr
  have hrange : BranchInRange (pl.base + BitVec.ofNat 64 off) (pl.base + BitVec.ofNat 64 tgt) := by
    have h := (hpl.relocs_ok _ hmem).2.2
    rw [hT] at h
    exact h
  have hpw : opensslDebianAesGcmText.patchedWord pl off =
      branchWord 0x94000000#32 (pl.base + BitVec.ofNat 64 off) (pl.base + BitVec.ofNat 64 tgt) := by
    have hr1 : opensslDebianAesGcmText.relaxedAt pl off = false := by
      simp [CodeBlock.relaxedAt, hrel1]
    have hr2 : (decide (4 ≤ off) && opensslDebianAesGcmText.relaxedAt pl (off - 4)) = false := by
      simp [CodeBlock.relaxedAt, hrel2]
    have hu : opensslDebianAesGcmText.undefWeakBranch pl
        { off := off, kind := .call26, sym := sym } = false := by
      simp [CodeBlock.undefWeakBranch, text_weak]
    rw [CodeBlock.patchedWord]
    simp only [hr, hr1, hr2, hw, hu, hT, Bool.false_eq_true, if_false]
    simp [RelocKind.isGotOrTlsIe, patchRelocWord]
  rw [hpw, decode_branchWord_bl hrange]

/-! ## The GOT load of `OPENSSL_armcap_P` -/

abbrev cSym : String := "OPENSSL_armcap_P"

theorem c_lookup : lookup cSym opensslDebianAesGcmText.symbols = none := by decide +kernel

/-- The facts about a GOT load of `OPENSSL_armcap_P` into `x2` at text offset `o`. -/
structure Site (o : Nat) : Prop where
  al : o % 4 = 0 ∧ o + 4 + 4 ≤ 66656 ∧ 4 ≤ o
  r1 : opensslDebianAesGcmText.relocAt? o = some { off := o, kind := .adrGotPage, sym := cSym }
  r2 : opensslDebianAesGcmText.relocAt? (o + 4) =
    some { off := o + 4, kind := .ld64GotLo12Nc, sym := cSym }
  r0 : opensslDebianAesGcmText.relocAt? (o - 4) = none
  w1 : opensslDebianAesGcmText.wordAt o = 0x90000002#32
  w2 : opensslDebianAesGcmText.wordAt (o + 4) = 0xf9400042#32
  mem : o ∈ armcapSites

theorem c_target (pl : Placement) (o : Nat) (k : RelocKind) :
    opensslDebianAesGcmText.target pl { off := o, kind := k, sym := cSym } = pl.ρ cSym := by
  simp [CodeBlock.target, CodeBlock.resolve, c_lookup, addSignedAddr]

theorem c_relocTarget (pl : Placement) (o : Nat) (k : RelocKind)
    (hk : (k == .call26 || k == .jump26) = false) :
    opensslDebianAesGcmText.relocTarget pl o { off := o, kind := k, sym := cSym } = pl.ρ cSym := by
  have hb : opensslDebianAesGcmText.b2bNext? { off := o, kind := k, sym := cSym } = none := by
    simp [CodeBlock.b2bNext?, hk]
  simp only [CodeBlock.relocTarget, hb, ite_self, c_target]

theorem site_gotPair {o : Nat} (s : Site o) : opensslDebianAesGcmText.gotPairAt o = true := by
  unfold CodeBlock.gotPairAt
  rw [s.r1, s.r2]
  simp only [s.w1, s.w2]
  decide

theorem site_pw1 (pl : Placement) {o : Nat} (s : Site o) :
    opensslDebianAesGcmText.patchedWord pl o =
      if pl.relax o then nopWord
      else adrpWord 0x90000002#32 (pl.base + BitVec.ofNat 64 o) (pl.ρ cSym) := by
  have h1 : opensslDebianAesGcmText.relaxableAt o = false := by
    unfold CodeBlock.relaxableAt; rw [s.r1, s.r2]; simp
  have h2 : opensslDebianAesGcmText.relaxableAt (o - 4) = false := by
    unfold CodeBlock.relaxableAt; rw [s.r0]
  have g0 : opensslDebianAesGcmText.gotPairAt (o - 4) = false := by
    unfold CodeBlock.gotPairAt; rw [s.r0]
  have g1 := site_gotPair s
  have ht := c_relocTarget pl o .adrGotPage rfl
  cases h : pl.relax o <;>
    simp [CodeBlock.patchedWord, CodeBlock.relaxedAt, h, s.r1, s.w1, h1, h2, g0, g1, ht,
      CodeBlock.undefWeakBranch, patchRelocWord, RelocKind.isGotOrTlsIe,
      CodeBlock.patchGotOrTlsIeRelaxed]

theorem site_pw2 (pl : Placement) {o : Nat} (s : Site o) :
    opensslDebianAesGcmText.patchedWord pl (o + 4) =
      if pl.relax o then
        adrWord (adrTemplate 0xf9400042#32) (pl.base + BitVec.ofNat 64 (o + 4)) (pl.ρ cSym)
      else if pl.relax (o + 4) then lo12Word 0 (ldrToAddWord 0xf9400042#32) (pl.ρ cSym)
      else lo12Word 3 0xf9400042#32 (pl.ρ cSym) := by
  have h1 : opensslDebianAesGcmText.relaxableAt o = false := by
    unfold CodeBlock.relaxableAt; rw [s.r1, s.r2]; simp
  have h2 : opensslDebianAesGcmText.relaxableAt (o + 4) = false := by
    unfold CodeBlock.relaxableAt; rw [s.r2]
    cases opensslDebianAesGcmText.relocAt? (o + 4 + 4) <;> rfl
  have g1 := site_gotPair s
  have ht := c_relocTarget pl (o + 4) .ld64GotLo12Nc rfl
  have e4 : o + 4 - 4 = o := by omega
  cases h : pl.relax o <;> cases h' : pl.relax (o + 4) <;>
    simp [CodeBlock.patchedWord, CodeBlock.relaxedAt, h, h', s.r2, s.w2, h1, h2, g1, ht, e4,
      CodeBlock.undefWeakBranch, c_target, patchRelocWord, RelocKind.isGotOrTlsIe,
      CodeBlock.patchGotOrTlsIeRelaxed]

section ranges
variable {pl : Placement} (hP : opensslDebianAesGcmLib.Placeable pl) {o : Nat} (s : Site o)
include hP s

theorem site_range_adrp (hrel : pl.relax o = false) :
    AdrpInRange (pl.base + BitVec.ofNat 64 o) (pl.ρ cSym) := by
  have hmem := List.mem_of_find?_eq_some s.r1
  have h := ((textPlaceable hP).relocs_ok _ hmem).2.2
  rw [c_relocTarget pl o .adrGotPage rfl] at h
  simpa [CodeBlock.relocInRange, hrel] using h

theorem site_range_adr (hrel : pl.relax o = true) :
    AdrInRange (pl.base + BitVec.ofNat 64 (o + 4)) (pl.ρ cSym) := by
  have hmem := List.mem_of_find?_eq_some s.r2
  have hg := site_gotPair s
  have h := ((textPlaceable hP).relocs_ok _ hmem).2.2
  rw [c_relocTarget pl (o + 4) .ld64GotLo12Nc rfl] at h
  have e4 : o + 4 - 4 = o := by omega
  simpa [CodeBlock.relocInRange, hrel, hg, e4, s.al.2.2] using h

theorem site_range_lo12 (h1 : pl.relax o = false) (h2 : pl.relax (o + 4) = false) :
    Lo12Aligned 3 (pl.ρ cSym) := by
  have hmem := List.mem_of_find?_eq_some s.r2
  have h := ((textPlaceable hP).relocs_ok _ hmem).2.2
  rw [c_relocTarget pl (o + 4) .ld64GotLo12Nc rfl] at h
  have e4 : o + 4 - 4 = o := by omega
  simpa [CodeBlock.relocInRange, h1, h2, e4] using h

end ranges

/-- The two fetched instructions at a site, in each of the linker's three shapes. -/
theorem site_fetch {pl : Placement} {X : String → Option (State → State)} {m : Memory}
    (hP : opensslDebianAesGcmLib.Placeable pl) (hCL : (P pl X).CodeLoaded m)
    {o : Nat} (s : Site o) :
    (pl.relax o = true →
      (P pl X).fetchMem m (pl.base + BitVec.ofNat 64 o) = some .nop ∧
      (P pl X).fetchMem m (pl.base + BitVec.ofNat 64 (o + 4)) =
        some (.adr false (.gpr 2#5) (pl.ρ cSym - (pl.base + BitVec.ofNat 64 (o + 4))))) ∧
    (pl.relax o = false →
      (P pl X).fetchMem m (pl.base + BitVec.ofNat 64 o) =
        some (.adr true (.gpr 2#5) (pageOf (pl.ρ cSym) - pageOf (pl.base + BitVec.ofNat 64 o)))) ∧
    (pl.relax o = false → pl.relax (o + 4) = true →
      (P pl X).fetchMem m (pl.base + BitVec.ofNat 64 (o + 4)) =
        some (.addSubImm .W64 .ADD (.gpr 2#5) (.gpr 2#5) ((pl.ρ cSym).extractLsb' 0 12) false)) ∧
    (pl.relax o = false → pl.relax (o + 4) = false →
      (P pl X).fetchMem m (pl.base + BitVec.ofNat 64 (o + 4)) =
        some (.ldr .W64 .X64 false (.gpr 2#5) (.Offset (.gpr 2#5) (pl.ρ cSym &&& 0xfff#64)))) := by
  have hW : GAdrp 0x90000002#32 2#5 := ⟨rfl, rfl⟩
  have hA : GLdr 0xf9400042#32 2#5 := ⟨rfl, rfl⟩
  have hf1 := fetch_word hP hCL (off := o) s.al.1 (by have := s.al.2.1; omega)
  have hf2 := fetch_word hP hCL (off := o + 4) (by have := s.al.1; omega) s.al.2.1
  rw [site_pw1 pl s] at hf1
  rw [site_pw2 pl s] at hf2
  refine ⟨fun h1 => ?_, fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_⟩
  · simp only [h1, if_true] at hf1 hf2
    rw [gd_decode_nop] at hf1
    rw [gd_decode_adr hA (site_range_adr hP s h1)] at hf2
    exact ⟨hf1, hf2⟩
  · simp only [h1, Bool.false_eq_true, if_false] at hf1
    rw [hf1, gd_decode_adrp hW (site_range_adrp hP s h1)]
  · simp only [h1, h2, Bool.false_eq_true, if_false, if_true] at hf2
    rw [hf2, gd_decode_add hA]
  · simp only [h1, h2, Bool.false_eq_true, if_false] at hf2
    rw [hf2, gd_decode_ldr_lo12 hA _ (site_range_lo12 hP s h1 h2)]

end AesGcmArmv8
end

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

theorem ex_ldp64_post_sp (a b : BitVec 5) (ha : a ≠ 31#5) (hb : b ≠ 31#5) (off : BitVec 64)
    (hal : (sp &&& 0b1111#64) = 0#64) (hr1 : m.canRead sp 8 = true)
    (hr2 : m.canRead (sp + 8#64) 8 = true) :
    execInstWithSvc svc (.ldp .W64 false (.gpr a) (.gpr b) (.PostIndex .sp off))
        (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd (upd r a (m.read64 sp)) b (m.read64 (sp + 8#64)))
        (sp + off) ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hal, hr1, hr2, ha, hb,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_ldr64_gpr (a n : BitVec 5) (ha : a ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 8 = true) :
    execInstWithSvc svc (.ldr .W64 .X64 false (.gpr a) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r a (m.read64 (r n + off))) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ha, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

theorem ex_mov (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) :
    execInstWithSvc svc (.logicalShift .W64 .ORR (.gpr d) .xzr (.gpr n) .LSL 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n)) sp ps m v := by
  simp [execInstWithSvc, execLogicalShift, evalLogical, State.readReg, State.writeReg, shiftVal,
    shift64, hd, hn]

theorem ex_add_gpr_sp (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) .sp imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (sp + imm.zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, awc_false_fst, hd]

theorem ex_and_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (mask : BitVec 64) :
    execInstWithSvc svc (.logicalImm .W64 .AND (.gpr d) (.gpr n) mask) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n &&& mask)) sp ps m v := by
  simp [execInstWithSvc, evalLogical, State.readReg, State.writeReg, hd, hn]

theorem ex_bitfield (op : BitfieldOp) (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5)
    (immr imms : Nat) :
    execInstWithSvc svc (.bitfield .W64 op (.gpr d) (.gpr n) immr imms) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (evalBitfield .W64 op (r d) (r n) immr imms)) sp ps m v := by
  simp [execInstWithSvc, State.readReg, State.writeReg, hd, hn]

theorem ex_bcond (c : CondCode) (off : BitVec 64) :
    execInstWithSvc svc (.bCond c off) (mkS s0 pc r sp ps m v) =
      mkS s0 (if ConditionHolds c ps then pc + off else pc + 4#64) r sp ps m v := by
  by_cases h : ConditionHolds c ps <;> simp [execInstWithSvc, h]

theorem ex_bl (off : BitVec 64) :
    execInstWithSvc svc (.bl off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + off) (upd r 30#5 (pc + 4#64)) sp ps m v := by
  simp [execInstWithSvc]

theorem ex_ret :
    execInstWithSvc svc (.ret (.gpr 30#5)) (mkS s0 pc r sp ps m v) =
      mkS s0 (r 30#5) r sp ps m v := by
  simp [execInstWithSvc]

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

theorem readGpr_unfold (s : State) (i : BitVec 5) :
    s.readReg64 (.gpr i) = if i = 31#5 then 0#64 else s.regs.regs i := by
  simp [State.readReg64, RegFile.read]

theorem mkS_regs' (s0 : State) (pc : BitVec 64) (r : BitVec 5 → BitVec 64) (sp : BitVec 64)
    (ps : PState) (m : Memory) (v : BitVec 5 → BitVec 128) :
    (mkS s0 pc r sp ps m v).regs = ⟨r⟩ := rfl

end AesGcmFw
end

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

end AesGcmFw
end

section
/-! # Instruction steps not in the shared library, the GOT load, and calls

`call_ok` and `kept_of_cs` are those of the accepted Debian libsodium Poly1305 proofs
(Solutions/Poly1305DebianApiUpdate/Ops.lean), on this library. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmArmv8

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw

section exec
variable {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
  {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}

theorem ex_ldr32_gpr (t n : BitVec 5) (ht : t ≠ 31#5) (hn : n ≠ 31#5) (off : BitVec 64)
    (hr : m.canRead (r n + off) 4 = true) :
    execInstWithSvc svc (.ldr .W32 .W32 false (.gpr t) (.Offset (.gpr n) off)) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r t ((m.read32 (r n + off)).zeroExtend 64)) sp ps m v := by
  simp [execInstWithSvc, checkAddrSPAligned, checkRegSPAligned, evalAddrMode, hr, ht, hn,
    Memory.readSized, AddrMode.baseReg, State.writeReg]

/-! The next five are proved through definitional unfoldings: `simp [execInstWithSvc]` costs
seconds of verifier time each. -/

theorem fex_adr (n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.adr false (.gpr n) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (pc + off)) sp ps m v := by
  have e : execInstWithSvc svc (.adr false (.gpr n) off) (mkS s0 pc r sp ps m v) =
      ((mkS s0 pc r sp ps m v).writeReg64 (.gpr n) (pc + off)).advancePC := rfl
  rw [e, mkS_writeGpr, if_neg hn, mkS_advancePC]

theorem fex_hint (k : BitVec 7) :
    execInstWithSvc svc (.hint k) (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := rfl

theorem fex_nop :
    execInstWithSvc svc .nop (mkS s0 pc r sp ps m v) = mkS s0 (pc + 4#64) r sp ps m v := rfl

theorem fex_movz64 (d : BitVec 5) (hd : d ≠ 31#5) (imm : BitVec 16) :
    execInstWithSvc svc (.moveWide .W64 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (imm.zeroExtend 64)) sp ps m v := by
  have e : execInstWithSvc svc (.moveWide .W64 .MOVZ (.gpr d) imm 0) (mkS s0 pc r sp ps m v) =
      ((mkS s0 pc r sp ps m v).writeReg64 (.gpr d) (imm.zeroExtend 64 <<< 0)).advancePC := rfl
  rw [e, BitVec.shiftLeft_zero, mkS_writeGpr, if_neg hd, mkS_advancePC]

theorem fex_add_imm (d n : BitVec 5) (hd : d ≠ 31#5) (hn : n ≠ 31#5) (imm : BitVec 12) :
    execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r d (r n + imm.zeroExtend 64)) sp ps m v := by
  have e : execInstWithSvc svc (.addSubImm .W64 .ADD (.gpr d) (.gpr n) imm false)
      (mkS s0 pc r sp ps m v) = ((mkS s0 pc r sp ps m v).writeReg64 (.gpr d)
        ((AddWithCarry64 ((mkS s0 pc r sp ps m v).readReg64 (.gpr n)) (imm.zeroExtend 64)
          false).1)).advancePC := rfl
  rw [e, mkS_readGpr, if_neg hn, awc_false_fst, mkS_writeGpr, if_neg hd, mkS_advancePC]

theorem ex_adrp_gpr (n : BitVec 5) (hn : n ≠ 31#5) (off : BitVec 64) :
    execInstWithSvc svc (.adr true (.gpr n) off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) (upd r n (pageOf pc + off)) sp ps m v := by
  simp [execInstWithSvc, hn, pageOf]

end exec

theorem upd_upd_same {α : Type} (r : BitVec 5 → α) (n : BitVec 5) (x y : α) :
    upd (upd r n y) n x = upd r n x := by
  funext j; simp only [upd]; split <;> rfl

/-! ## `OPENSSL_armcap_P` -/

theorem ro_read64 {m : Memory} {p w : BitVec 64} {F : SepProp}
    (hs : m ⊨ (p ↦ᵣ bytesLE 8 w) ∗ F) : m.canRead p 8 = true ∧ m.read64 p = w := by
  have h := readable_of_ro hs
  have hl : (bytesLE 8 w).length = 8 := by simp [bytesLE]
  refine ⟨?_, ?_⟩
  · have := canRead_slice h 0 8 (by omega)
    simpa using this
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := read64_of h 0 (by omega) (i / 8) (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, bytesLE, List.getElem_map,
      List.getElem_range, Nat.zero_add] at hb
    have := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) hb
    simp only [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, decide_true, Bool.true_and,
      show 8 * (i / 8) + i % 8 = i by omega, BitVec.getLsbD_setWidth] at this
    simpa [hi] using this

theorem ro_read32 {m : Memory} {p : BitVec 64} {w : BitVec 32} {F : SepProp}
    (hs : m ⊨ (p ↦ᵣ leBytes 4 w) ∗ F) : m.canRead p 4 = true ∧ m.read32 p = w := by
  have h := readable_of_ro hs
  have hl : (leBytes 4 w).length = 4 := by simp [leBytes]
  refine ⟨?_, ?_⟩
  · have := canRead_slice h 0 4 (by omega)
    simpa using this
  · apply BitVec.eq_of_getLsbD_eq; intro i hi
    have hb := read32_of h 0 (by omega) (i / 8) (by omega)
    simp only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, leBytes, List.getElem_map,
      List.getElem_range, Nat.zero_add] at hb
    have := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) hb
    simp only [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, decide_true, Bool.true_and,
      show 8 * (i / 8) + i % 8 = i by omega] at this
    exact this

/-- The address the GOT load computes holds the 4 bytes of `cap`. -/
theorem got_load {pl : Placement} {X : String → Option (State → State)}
    (hE : EnvOk pl X) {o : Nat} (hs : Site o)
    {cap : BitVec 32} {F : SepProp} {s0 : State} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop}
    (hrun : s0.status = .Running) (hCL : (P pl X).CodeLoaded m)
    (hm : m ⊨ armcapRes pl cap ∗ F)
    (hcont : ∀ x : BitVec 64, m.canRead x 4 = true → m.read32 x = cap →
      Reach (P pl X) (mkS s0 (pl.base + BitVec.ofNat 64 (o + 8)) (upd r 2#5 x) sp ps m v) Q) :
    Reach (P pl X) (mkS s0 (pl.base + BitVec.ofNat 64 o) r sp ps m v) Q := by
  have hP := placeable hE
  have hn : (2#5 : BitVec 5) ≠ 31#5 := by decide
  have hdir : gotDirect pl (armcapSites.headD 0) = gotDirect pl o :=
    (armcapUniform hE o hs.mem).symm
  obtain ⟨f1, f2, f3, f4⟩ := site_fetch hP hCL hs
  have pc4' : pl.base + BitVec.ofNat 64 o + 4#64 = pl.base + BitVec.ofNat 64 (o + 4) :=
    pc_add _ o 4
  have pc8 : pl.base + BitVec.ofNat 64 (o + 4) + 4#64 = pl.base + BitVec.ofNat 64 (o + 8) := by
    rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, pc_add,
      show o + 4 + 4 = o + 8 by omega]
  unfold armcapRes at hm
  rw [hdir] at hm
  have hpg : ∀ A T : BitVec 64, pageOf A + (pageOf T - pageOf A) = pageOf T := by
    intro A T; rw [BitVec.add_comm, BitVec.sub_add_cancel]
  cases h1 : pl.relax o
  · have hfa := f2 h1
    cases h2 : pl.relax (o + 4)
    · -- unrelaxed: `adrp; ldr` loads the GOT slot
      have hgd : gotDirect pl o = false := by simp [gotDirect, h1, h2]
      rw [hgd] at hm
      simp only [Bool.false_eq_true, if_false] at hm
      rw [sepExists_sepConj, sat_sepExists] at hm
      obtain ⟨a, hm⟩ := hm
      rw [sepConj_assoc] at hm
      obtain ⟨cr1, rd1⟩ := ro_read64 hm
      rw [sepConj_left_comm] at hm
      obtain ⟨cr2, rd2⟩ := ro_read32 hm
      refine Reach.mk hrun hfa ?_
      rw [ex_adrp_gpr 2#5 hn, hpg, pc4']
      refine Reach.mk hrun (f4 h1 h2) ?_
      have eA : upd r 2#5 (pageOf (pl.ρ cSym)) 2#5 + (pl.ρ cSym &&& 0xfff#64) = pl.ρ cSym := by
        rw [upd_same]; exact gd_pageOf_add_lo _
      rw [ex_ldr64_gpr 2#5 2#5 hn hn (pl.ρ cSym &&& 0xfff#64) (by rw [eA]; exact cr1), eA, rd1,
        pc8, upd_upd_same]
      exact hcont a cr2 rd2
    · -- relaxed to `adrp; add`
      have hgd : gotDirect pl o = true := by simp [gotDirect, h1, h2]
      rw [hgd] at hm
      simp only [if_true] at hm
      obtain ⟨cr, rd⟩ := ro_read32 hm
      refine Reach.mk hrun hfa ?_
      rw [ex_adrp_gpr 2#5 hn, hpg, pc4']
      refine Reach.mk hrun (f3 h1 h2) ?_
      rw [fex_add_imm 2#5 2#5 hn hn, pc8, upd_upd_same, upd_same]
      have e : pageOf (pl.ρ cSym) + ((pl.ρ cSym).extractLsb' 0 12).zeroExtend 64 = pl.ρ cSym :=
        gd_page_add_lo _
      rw [e]
      exact hcont _ cr rd
  · -- relaxed to `nop; adr`
    have hgd : gotDirect pl o = true := by simp [gotDirect, h1]
    rw [hgd] at hm
    simp only [if_true] at hm
    obtain ⟨cr, rd⟩ := ro_read32 hm
    obtain ⟨fa, fb⟩ := f1 h1
    refine Reach.mk hrun fa ?_
    rw [fex_nop, pc4']
    refine Reach.mk hrun fb ?_
    rw [fex_adr 2#5 hn]
    rw [pc8, show pl.base + BitVec.ofNat 64 (o + 4) +
      (pl.ρ cSym - (pl.base + BitVec.ofNat 64 (o + 4))) = pl.ρ cSym by
      rw [BitVec.add_comm, BitVec.sub_add_cancel]]
    exact hcont _ cr rd

/-! ## Calls -/

/-- The callee-saved registers `x19`–`x29` of `sf` are those of `r`. -/
def KeptRegs (sf : State) (r : BitVec 5 → BitVec 64) : Prop :=
  ∀ k : BitVec 5, 19 ≤ k.toNat → k.toNat < 30 → sf.regs.regs k = r k

theorem kept_of_cs {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} {sf : State}
    (h : CalleeSavedPreserved (mkS s0 pc r sp ps m v) sf) : KeptRegs sf r := by
  intro k hk1 hk2
  obtain ⟨a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, -⟩ := h
  simp (config := { decide := true }) only [readGpr_unfold, mkS_readGpr, mkS_regs', Reg.fp, if_false] at a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29
  have hk : k = BitVec.ofNat 5 k.toNat := by simp
  generalize hj : k.toNat = j at hk hk1 hk2
  subst hk
  interval_cases j
  all_goals first | exact a19 | exact a20 | exact a21 | exact a22 | exact a23 | exact a24 | exact a25 | exact a26 | exact a27 | exact a28 | exact a29

/-- A call `bl tgt` at `pc` to a function with contract `spec` at `tgt`, with caller frame `F`. -/
theorem call_ok {α : Type} {pl : Placement} {X : String → Option (State → State)} (spec : Spec α)
    {tgt : BitVec 64} (x : α)
    (hOk : subroutine_ok (P pl X) tgt spec)
    (hpan : ∀ s s', spec.onPanic x s s' = ⌜False⌝)
    (hexit : ∀ c s s', spec.onExit x c s s' = ⌜False⌝)
    (hoom : ∀ s s', spec.onOom x s s' = ⌜False⌝)
    {sb : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64} {sp : BitVec 64} {ps : PState}
    {m : Memory} {v : BitVec 5 → BitVec 128} {Q : State → Prop} (F : SepProp)
    (hrun : sb.status = .Running)
    (hf : (P pl X).fetchMem m pc = some (.bl (tgt - pc)))
    (hal : sp &&& 0b1111#64 = 0#64)
    (hCL : (P pl X).CodeLoaded m)
    (hpre : m ⊨ spec.pre x (mkS sb tgt (upd r 30#5 (pc + 4#64)) sp ps m v) ∗ F)
    (hcont : ∀ sf : State, sf.status = .Running → sf.pc = pc + 4#64 → sf.sp = sp →
      KeptRegs sf r → calleeSavedVRegs sf = VRegFile.calleeSaved ⟨v⟩ →
      (P pl X).CodeLoaded sf.mem →
      (sf.mem ⊨ spec.post x (mkS sb tgt (upd r 30#5 (pc + 4#64)) sp ps m v) sf ∗ F) →
      Reach (P pl X) sf Q) :
    Reach (P pl X) (mkS sb pc r sp ps m v) Q := by
  refine Reach.mk hrun hf ?_
  rw [ex_bl]
  have epc : pc + (tgt - pc) = tgt := by bv_omega
  rw [epc]
  set s1 := mkS sb tgt (upd r 30#5 (pc + 4#64)) sp ps m v with hs1
  have hCL1 : (P pl X).CodeLoaded s1.mem := hCL
  obtain ⟨sf, hsteps, hout⟩ := hOk x F s1 rfl hrun hpre (by simp [hs1, hal]) hCL1
  refine Reach.steps hsteps ?_
  rcases hout with ⟨⟨hpcf, hspf, hrunf⟩, ⟨_, hcs⟩, hpost⟩ | ⟨_, hpanc⟩ | ⟨code, _, hex⟩ | ⟨_, hoomc⟩
  rotate_left
  · rw [hpan] at hpanc; exact (sat_false hpanc).elim
  · rw [hexit] at hex; exact (sat_false hex).elim
  · rw [hoom] at hoomc; exact (sat_false hoomc).elim
  have hpc' : sf.pc = pc + 4#64 := by rw [hpcf]; simp [hs1, upd_apply]
  have hsp' : sf.sp = sp := by rw [hspf]; rfl
  refine hcont sf hrunf hpc' hsp' ?_ ?_ (codeLoaded_steps hsteps hCL1) hpost
  · intro k hk1 hk2
    have := kept_of_cs hcs k hk1 hk2
    rw [this, upd_apply, if_neg]
    intro e; subst e; simp at hk2
  · have := hcs.2.2.2.2.2.2.2.2.2.2.2
    rw [this]; rfl

end AesGcmArmv8
end

section
/-! # `armv8_aes_gcm_encrypt` and `armv8_aes_gcm_decrypt`: dispatch on the round count to the three
`unroll8_eor3` kernels, from their contracts -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmArmv8

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw Fips197 Sp80038D

/-! ## Values -/

theorem ex_cmp32 {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (n : BitVec 5) (hn : n ≠ 31#5) (imm : BitVec 12) (x : BitVec 64) (h : r n = x) :
    execInstWithSvc svc (.addSubImm .W32 .SUBS .xzr (.gpr n) imm false) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp
        (AddWithCarry32 (x.truncate 32) (~~~((imm.zeroExtend 64).truncate 32)) true).2 m v := by
  have e : (mkS s0 pc r sp ps m v).readReg32 (Reg.gpr n) = x.setWidth 32 := by
    simp [State.readReg32, hn, h]
  simp [execInstWithSvc, evalAddSub, State.readReg, State.writeReg, hn, h]
  rw [e]

theorem ex_tbz_set {svc : State → State} {s0 : State} {pc : BitVec 64} {r : BitVec 5 → BitVec 64}
    {sp : BitVec 64} {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128}
    (t : BitVec 5) (ht : t ≠ 31#5) (off : BitVec 64) (h : (r t).getLsbD 12 = true) :
    execInstWithSvc svc (.tbz .W32 false (.gpr t) 12 off) (mkS s0 pc r sp ps m v) =
      mkS s0 (pc + 4#64) r sp ps m v := by
  simp [execInstWithSvc, State.readReg, ht, h]

theorem lsl3 (d n : BitVec 64) : evalBitfield .W64 .UBFM d n 61 60 = n <<< 3 := by
  simp [evalBitfield, show (BitfieldOp.UBFM == BitfieldOp.UBFM) = true by decide]

theorem and_mask_toNat (x : BitVec 64) :
    (x &&& 0xfffffffffffffff0#64).toNat = 16 * (x.toNat / 16) := by
  have e : x &&& 0xfffffffffffffff0#64 = (x >>> 4) <<< 4 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ushiftRight]
    interval_cases i <;> simp
  rw [e]
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  have := x.isLt; omega

theorem read32_rounds {m : Memory} {a : BitVec 64} {ks : List (BitVec 8)} {n : BitVec 32}
    (h : Readable m a ks) (hl : ks.length = 244) (hd : ks.drop 240 = leBytes 4 n) :
    m.canRead (a + 240#64) 4 = true ∧ m.read32 (a + 240#64) = n := by
  refine ⟨canRead_slice h 240 4 (by omega), ?_⟩
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hb := read32_of h 240 (by omega) (i / 8) (by omega)
  have e : ks[240 + i / 8]'(by omega) = n.extractLsb' (8 * (i / 8)) 8 := by
    have h1 : (ks.drop 240)[i / 8]? = (leBytes 4 n)[i / 8]? := by rw [hd]
    rw [List.getElem?_drop, List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by simp [leBytes]; omega)] at h1
    rw [Option.some.inj h1]
    simp [leBytes]
  rw [e] at hb
  have := congrArg (fun x : BitVec 8 => x.getLsbD (i % 8)) hb
  simp only [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, decide_true, Bool.true_and,
    show 8 * (i / 8) + i % 8 = i by omega] at this
  exact this

/-! ## The 32 bytes the function pushes, as four words -/

theorem eq_unpack64 : ∀ (l : List (BitVec 8)), l.length = 8 → ∃ v : BitVec 64, l = unpack64 v := by
  intro l hl
  match l, hl with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    refine ⟨b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0, ?_⟩
    simp only [unpack64, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      interval_cases i <;> simp

def Cells (a w0 w1 w2 w3 : BitVec 64) : SepProp :=
  (a ↦₆₄ w0) ∗ ((a + 8#64) ↦₆₄ w1) ∗ ((a + 16#64) ↦₆₄ w2) ∗ ((a + 24#64) ↦₆₄ w3)

theorem cells_bytes (a w0 w1 w2 w3 : BitVec 64) :
    Cells a w0 w1 w2 w3 = (a ↦ₛ (unpack64 w0 ++ (unpack64 w1 ++ (unpack64 w2 ++ unpack64 w3)))) := by
  have e1 : a + BitVec.ofNat 64 8 = a + 8#64 := rfl
  have e2 : a + 8#64 + BitVec.ofNat 64 8 = a + 16#64 := by bv_omega
  have e3 : a + 16#64 + BitVec.ofNat 64 8 = a + 24#64 := by bv_omega
  simp only [Cells, pointsTo64_eq_bytes, pointsToBytes_append, unpack64_length, e1, e2, e3]

theorem region_cells (a : BitVec 64) :
    memRegion a 32 ⊢ ∃∗ w0, ∃∗ w1, ∃∗ w2, ∃∗ w3, Cells a w0 w1 w2 w3 := by
  intro h hh
  obtain ⟨bs, hb⟩ := SepProp.holds_sepExists_iff.mp (memRegion_entails_bytes a 32 (by norm_num) h hh)
  rw [pure_sepConj_holds] at hb
  obtain ⟨hl, hb⟩ := hb
  obtain ⟨w0, e0⟩ := eq_unpack64 (bs.take 8) (by simp [hl])
  obtain ⟨w1, e1⟩ := eq_unpack64 ((bs.drop 8).take 8) (by simp [hl])
  obtain ⟨w2, e2⟩ := eq_unpack64 ((bs.drop 16).take 8) (by simp [hl])
  obtain ⟨w3, e3⟩ := eq_unpack64 (bs.drop 24) (by simp [hl])
  refine SepProp.holds_sepExists_iff.mpr ⟨w0, SepProp.holds_sepExists_iff.mpr ⟨w1,
    SepProp.holds_sepExists_iff.mpr ⟨w2, SepProp.holds_sepExists_iff.mpr ⟨w3, ?_⟩⟩⟩⟩
  have e : bs = unpack64 w0 ++ (unpack64 w1 ++ (unpack64 w2 ++ unpack64 w3)) := by
    rw [← e0, ← e1, ← e2, ← e3]
    have s1 : (bs.drop 16).take 8 ++ bs.drop 24 = bs.drop 16 := by
      rw [show bs.drop 24 = (bs.drop 16).drop 8 by rw [List.drop_drop], List.take_append_drop]
    have s2 : (bs.drop 8).take 8 ++ bs.drop 16 = bs.drop 8 := by
      rw [show bs.drop 16 = (bs.drop 8).drop 8 by rw [List.drop_drop], List.take_append_drop]
    rw [s1, s2, List.take_append_drop]
  rw [cells_bytes, ← e]
  exact hb

theorem cells_region (a w0 w1 w2 w3 : BitVec 64) : Cells a w0 w1 w2 w3 ⊢ memRegion a 32 := by
  rw [cells_bytes]
  exact bytes_entails_memRegion a _

/-! ## The call facts -/

/-- The facts about the `bl` at text offset `off` to the function `sym` at offset `tgt`. -/
structure Call (off tgt : Nat) (sym : String) : Prop where
  al : off % 4 = 0 ∧ off + 4 ≤ 66656
  r : opensslDebianAesGcmText.relocAt? off = some { off := off, kind := .call26, sym := sym }
  w : opensslDebianAesGcmText.wordAt off = 0x94000000#32
  lk : lookup sym opensslDebianAesGcmText.symbols = some tgt
  b2b : opensslDebianAesGcmText.b2bNext? { off := off, kind := .call26, sym := sym } = none
  rel1 : opensslDebianAesGcmText.relaxableAt off = false
  rel2 : opensslDebianAesGcmText.relaxableAt (off - 4) = false

theorem seg_words : ∀ j ∈ [16, 38, 60], ∀ k < 22, k ≠ 5 → W[j + k]? = W[16 + k]? := by decide

/-- The branch to the non-`eor3` kernel differs from case to case. -/
theorem seg_tbz : ∀ j ∈ [16, 38, 60], ∃ w off, W[j + 5]? = some w ∧
    decode w = some (.tbz .W32 false (.gpr 2#5) 12 off) := by
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl
  · exact ⟨_, 0x174#64, rfl, by decide +kernel⟩
  · exact ⟨_, 0xdc#64, rfl, by decide +kernel⟩
  · exact ⟨_, 0x44#64, rfl, by decide +kernel⟩
theorem seg_free : ∀ j ∈ [16, 38, 60], ∀ k < 22, k ∉ [0, 1, 7] → j + k ∉ relIdx := by decide

/-! ## One case of the switch: the GOT load, the call and the return -/

end AesGcmArmv8
end

section
/-! # The prologue and the switch, and the two functions -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmArmv8

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw Fips197 Sp80038D

/-- The case of the switch for key length `kl`: its first instruction, the kernel it calls. -/
structure Case (F j tgt : Nat) (sym : String) : Prop where
  hj : j ∈ [16, 38, 60]
  site : Site (F + 4 * j)
  call : Call (F + 4 * j + 28) tgt sym

end AesGcmArmv8
end

section
set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmArmv8

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw

/-- The facts about one case of one function, all decided from the code. -/
theorem mk_case {F j tgt : Nat} {sym : String} (hj : j ∈ [16, 38, 60])
    (site : Site (F + 4 * j)) (call : Call (F + 4 * j + 28) tgt sym) : Case F j tgt sym :=
  ⟨hj, site, call⟩

theorem mk_site {F : Nat} (hF : IsF F) (j : Nat) (hj : j ∈ [16, 38, 60])
    (h1 : opensslDebianAesGcmText.relocAt? (F + 4 * j) =
      some { off := F + 4 * j, kind := .adrGotPage, sym := cSym })
    (h2 : opensslDebianAesGcmText.relocAt? (F + 4 * j + 4) =
      some { off := F + 4 * j + 4, kind := .ld64GotLo12Nc, sym := cSym })
    (h0 : opensslDebianAesGcmText.relocAt? (F + 4 * j - 4) = none)
    (hm : F + 4 * j ∈ armcapSites) : Site (F + 4 * j) := by
  have hj' : j = 16 ∨ j = 38 ∨ j = 60 := by simpa using hj
  have w1 : opensslDebianAesGcmText.wordAt (F + 4 * j) = 0x90000002#32 :=
    wordAt_W hF j (by rcases hj' with rfl | rfl | rfl <;> rfl) _ rfl
  have w2 : opensslDebianAesGcmText.wordAt (F + 4 * j + 4) = 0xf9400042#32 :=
    wordAt_W hF (j + 1) (by rcases hj' with rfl | rfl | rfl <;> rfl) _ (by omega)
  refine ⟨?_, h1, h2, h0, w1, w2, hm⟩
  rcases hF with rfl | rfl <;> omega

theorem mk_call {F : Nat} (hF : IsF F) (j : Nat) (hj : j ∈ [16, 38, 60]) {tgt : Nat} {sym : String}
    (hr : opensslDebianAesGcmText.relocAt? (F + 4 * j + 28) =
      some { off := F + 4 * j + 28, kind := .call26, sym := sym })
    (hlk : lookup sym opensslDebianAesGcmText.symbols = some tgt)
    (hb : opensslDebianAesGcmText.b2bNext?
      { off := F + 4 * j + 28, kind := .call26, sym := sym } = none)
    (h1 : opensslDebianAesGcmText.relaxableAt (F + 4 * j + 28) = false)
    (h2 : opensslDebianAesGcmText.relaxableAt (F + 4 * j + 28 - 4) = false) :
    Call (F + 4 * j + 28) tgt sym := by
  have hj' : j = 16 ∨ j = 38 ∨ j = 60 := by simpa using hj
  have w : opensslDebianAesGcmText.wordAt (F + 4 * j + 28) = 0x94000000#32 :=
    wordAt_W hF (j + 7) (by rcases hj' with rfl | rfl | rfl <;> rfl) _ (by omega)
  refine ⟨?_, hr, w, hlk, hb, h1, h2⟩
  rcases hF with rfl | rfl <;> omega

theorem enc_case (j tgt : Nat) (sym : String) (hj : j ∈ [16, 38, 60])
    (h : (j, tgt, sym) ∈ [(16, 31904, "unroll8_eor3_aes_gcm_enc_128_kernel"),
      (60, 39728, "unroll8_eor3_aes_gcm_enc_192_kernel"),
      (38, 48352, "unroll8_eor3_aes_gcm_enc_256_kernel")]) : Case 64292 j tgt sym := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · refine mk_case hj (mk_site (Or.inl rfl) _ hj ?_ ?_ ?_ ?_)
      (mk_call (Or.inl rfl) _ hj ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

theorem dec_case (j tgt : Nat) (sym : String) (hj : j ∈ [16, 38, 60])
    (h : (j, tgt, sym) ∈ [(16, 35808, "unroll8_eor3_aes_gcm_dec_128_kernel"),
      (60, 44032, "unroll8_eor3_aes_gcm_dec_192_kernel"),
      (38, 53056, "unroll8_eor3_aes_gcm_dec_256_kernel")]) : Case 64812 j tgt sym := by
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · refine mk_case hj (mk_site (Or.inr rfl) _ hj ?_ ?_ ?_ ?_)
      (mk_call (Or.inr rfl) _ hj ?_ ?_ ?_ ?_ ?_) <;> decide +kernel

end AesGcmArmv8
end

section
/-! # M15 `_v2`: the dispatch functions under the `NoSignedWrap` contracts

`seg_nw` and `dispatch_nw` are q489's `seg` and `dispatch` (Solutions/AesGcmDebianArmv8/Main.lean,
Top.lean), with the contracts `kernelSpecNoWrap` and `armv8GcmSpecNoWrap`: the wrapper's
precondition supplies `NoSignedWrap x0 |x|`, and since `x0` and `|x|` reach the kernel unchanged it
is the kernel's extra precondition. Generated by tools in proofs/publicOk_armv8_aes_gcm_encrypt_decrypt_v2/. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace AesGcmArmv8

open Arm64 Arm64.Obj AesGcmDebian AesGcmFw Fips197 Sp80038D

set_option maxHeartbeats 4000000 in
theorem seg_nw {pl : Placement} {X : String → Option (State → State)} (hE : EnvOk pl X) {enc : Bool}
    {kl F j tgt : Nat} {sym : String} (hF : IsF F) (hj : j ∈ [16, 38, 60])
    (hS : Site (F + 4 * j)) (hC : Call (F + 4 * j + 28) tgt sym)
    (hK : subroutine_ok (P pl X) (opensslDebianAesGcmLib.fnAddr pl sym)
      (withData pl (kernelSpecNoWrap kl enc)))
    {s0 : State} (hrun : s0.status = .Running) {r : BitVec 5 → BitVec 64} {T : BitVec 64}
    {ps : PState} {m : Memory} {v : BitVec 5 → BitVec 128} (hCL : (P pl X).CodeLoaded m)
    (hal : T &&& 0b1111#64 = 0#64)
    {g : BulkGhost} {cap : BitVec 32} (hg : BulkOk kl g) (hcap : CapOk cap)
    (hlen : (r 19#5).toNat = g.input.length) (hnw : NoSignedWrap (r 0#5) g.input.length)
    {R : SepProp} {x29 lr x19 d : BitVec 64}
    (hm : m ⊨ Cells T x29 lr x19 d ∗
      bulkMem (r 0#5) (r 7#5) (r 3#5) (r 4#5) (r 6#5) g ∗ armcapRes pl cap ∗
      memRegion (T - 80#64) 80 ∗ opensslDebianAesGcmLib.dataInit pl ∗ R)
    {Q : State → Prop}
    (hQ : ∀ sf : State, sf.status = .Running → sf.pc = lr → sf.sp = T + 32#64 →
      sf.regs.regs 19#5 = x19 → sf.regs.regs 29#5 = x29 →
      (∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 → sf.regs.regs k = r k) →
      calleeSavedVRegs sf = VRegFile.calleeSaved ⟨v⟩ →
      (sf.regs.regs 0#5).toNat = g.input.length →
      (sf.mem ⊨ Cells T x29 lr x19 d ∗
        bulkMemPost enc (r 0#5) (r 7#5) (r 3#5) (r 4#5) (r 6#5) g ∗ armcapRes pl cap ∗
        memRegion (T - 80#64) 80 ∗ opensslDebianAesGcmLib.dataInit pl ∗ R) → Q sf) :
    Reach (P pl X) (mkS s0 (pl.base + BitVec.ofNat 64 (F + 4 * j)) r T ps m v) Q := by
  have hP := placeable hE
  have fk : ∀ (m' : Memory), (P pl X).CodeLoaded m' → ∀ (k off : Nat) {w : BitVec 32} {ins : Instr},
      k < 22 → k ∉ [0, 1, 5, 7] → off = F + 4 * j + 4 * k → W[16 + k]? = some w →
      decode w = some ins → (P pl X).fetchMem m' (pl.base + BitVec.ofNat 64 off) = some ins := by
    intro m' hCL' k off w ins hk hk' hoff hw hd
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hk'
    exact fe hP hCL' hF (j + k) off (by rw [seg_words j hj k hk hk'.2.2.1]; exact hw) (by omega)
      (seg_free j hj k hk (by simp [hk'])) hd
  have hmA : m ⊨ armcapRes pl cap ∗ (Cells T x29 lr x19 d ∗
      bulkMem (r 0#5) (r 7#5) (r 3#5) (r 4#5) (r 6#5) g ∗
      memRegion (T - 80#64) 80 ∗ opensslDebianAesGcmLib.dataInit pl ∗ R) :=
    Satisfies.of_eq hm
  refine got_load hE hS hrun hCL hmA fun x hcr hrd => ?_
  -- lsl x1, x19, #3
  refine Reach.mk hrun (fk m hCL 2 _ (by omega) (by decide) (by omega) (by rfl)
    (show decode _ = some (.bitfield .W64 .UBFM (.gpr 1#5) (.gpr 19#5) 61 60) by decide +kernel)) ?_
  rw [ex_bitfield .UBFM 1#5 19#5 (by decide) (by decide), lsl3, pc4]
  -- mov x5, x6
  refine Reach.mk hrun (fk m hCL 3 _ (by omega) (by decide) (by omega) (by rfl)
    (show decode _ = some (.logicalShift .W64 .ORR (.gpr 5#5) .xzr (.gpr 6#5) .LSL 0) by
      decide +kernel)) ?_
  rw [ex_mov 5#5 6#5 (by decide) (by decide), pc4]
  -- ldr w2, [x2]
  refine Reach.mk hrun (fk m hCL 4 _ (by omega) (by decide) (by omega) (by rfl)
    (show decode _ = some (.ldr .W32 .W32 false (.gpr 2#5) (.Offset (.gpr 2#5) 0#64)) by
      decide +kernel)) ?_
  rw [ex_ldr32_gpr 2#5 2#5 (by decide) (by decide) 0#64 (by simpa [upd_apply] using hcr), pc4]
  -- tbz w2, #12
  obtain ⟨wt, offt, hwt, hdt⟩ := seg_tbz j hj
  refine Reach.mk hrun (fe hP hCL hF (j + 5) _ hwt (by omega) (seg_free j hj 5 (by omega) (by decide))
    hdt) ?_
  rw [ex_tbz_set 2#5 (by decide) _ (by simp [upd_apply, hrd, hcap.2.2]), pc4]
  -- mov x2, x7
  refine Reach.mk hrun (fk m hCL 6 _ (by omega) (by decide) (by omega) (by rfl)
    (show decode _ = some (.logicalShift .W64 .ORR (.gpr 2#5) .xzr (.gpr 7#5) .LSL 0) by
      decide +kernel)) ?_
  rw [ex_mov 2#5 7#5 (by decide) (by decide), pc4]
  -- bl kernel
  have ec : F + 4 * j + 8 + 4 + 4 + 4 + 4 + 4 = F + 4 * j + 28 := by omega
  rw [ec]
  have hbl := fetch_bl hP hCL (off := F + 4 * j + 28) (tgt := tgt) sym hC.al hC.r hC.w hC.lk
    hC.b2b hC.rel1 hC.rel2
  rw [← fnAddr_of (pl := pl) hC.lk] at hbl
  have hL : g.input.length ≤ 2 ^ 36 := by
    obtain ⟨io, roK, roH, key, ks, x, o, xi, H, ivb⟩ := g
    exact hg.2.2.2.1
  have hshl : (r 19#5 <<< 3).toNat = 8 * g.input.length := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]; omega
  refine call_ok (withData pl (kernelSpecNoWrap kl enc)) g hK (fun _ _ => rfl) (fun _ _ _ => rfl)
    (fun _ _ => rfl) (Cells T x29 lr x19 d ∗ armcapRes pl cap ∗ R) hrun hbl hal hCL ?_ ?_
  · simp only [withData, kernelSpecNoWrap, kernelSpec, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5, mkS_readGpr,
      mkS_sp, upd_apply, BitVec.reduceEq, if_true, if_false, stackFrame]
    rw [sepConj_assoc, pure_sepConj_eq _ hnw, pure_sepConj_eq _ (And.intro hg hshl)]
    exact Satisfies.of_eq hm
  intro sf hrunf hpcf hspf hkr hvf hkf hpost
  simp only [withData, kernelSpecNoWrap, kernelSpec, Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5,
    mkS_readGpr, mkS_sp, upd_apply, BitVec.reduceEq, if_true, if_false, stackFrame] at hpost
  rw [sepConj_assoc, sepConj_assoc, sat_pure_sep] at hpost
  obtain ⟨-, hpost⟩ := hpost
  have hm2 : sf.mem ⊨ Cells T x29 lr x19 d ∗
      bulkMemPost enc (r 0#5) (r 7#5) (r 3#5) (r 4#5) (r 6#5) g ∗ armcapRes pl cap ∗
      memRegion (T - 80#64) 80 ∗ opensslDebianAesGcmLib.dataInit pl ∗ R :=
    Satisfies.of_eq hpost
  clear hpost
  rw [show sf = mkS sf sf.pc sf.regs.regs sf.sp sf.pstate sf.mem sf.vregs.regs from rfl,
    hpcf, hspf]
  have h19 : sf.regs.regs 19#5 = r 19#5 := by
    rw [hkr 19#5 (by decide) (by decide)]; simp [upd_apply]
  have hK20 : ∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 → sf.regs.regs k = r k := by
    intro k hk1 hk2
    rw [hkr k (by omega) (by omega)]
    have h1 : k ≠ 1#5 := by intro e; subst e; simp at hk1
    have h2 : k ≠ 2#5 := by intro e; subst e; simp at hk1
    have h5 : k ≠ 5#5 := by intro e; subst e; simp at hk1
    simp [upd_apply, h1, h2, h5]
  have hCLf := hkf
  generalize hrf : sf.regs.regs = rf at h19 hK20 ⊢
  generalize hmf : sf.mem = mf at hm2 hCLf ⊢
  generalize hpsf : sf.pstate = psf
  generalize hvv : sf.vregs.regs = vf
  have hvf' : VRegFile.calleeSaved ⟨vf⟩ = VRegFile.calleeSaved ⟨v⟩ := by
    rw [← hvv]; exact hvf
  have hrunf' : sf.status = .Running := hrunf
  have epc : pl.base + BitVec.ofNat 64 (F + 4 * j + 28) + 4#64 =
      pl.base + BitVec.ofNat 64 (F + 4 * j + 32) := by rw [pc4]
  rw [epc]
  -- the saved registers
  have hc := hm2
  unfold Cells at hc
  rw [sepConj_assoc, sepConj_assoc, sepConj_assoc] at hc
  have r0 := sat64_read hc
  have c1 := hc; rw [sepConj_left_comm] at c1
  have r1 := sat64_read c1
  have c2 := hc; rw [sepConj_left_comm (T ↦₆₄ x29), sepConj_left_comm] at c2
  rw [sepConj_left_comm ((T + 8#64) ↦₆₄ lr), sepConj_left_comm] at c2
  have c2' : mf ⊨ ((T + 16#64) ↦₆₄ x19) ∗ ((T ↦₆₄ x29) ∗ ((T + 8#64) ↦₆₄ lr) ∗
      ((T + 24#64) ↦₆₄ d) ∗ (bulkMemPost enc (r 0#5) (r 7#5) (r 3#5) (r 4#5) (r 6#5) g ∗
      armcapRes pl cap ∗ memRegion (T - 80#64) 80 ∗ opensslDebianAesGcmLib.dataInit pl ∗ R)) := by
    unfold Cells at hm2
    exact Satisfies.of_eq hm2
  have r2 := sat64_read c2'
  -- mov x0, x19
  refine Reach.mk hrunf' (fk mf hCLf 8 _ (by omega) (by decide) (by omega) (by rfl)
    (show decode _ = some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0) by
      decide +kernel)) ?_
  rw [ex_mov 0#5 19#5 (by decide) (by decide), pc4]
  -- ldr x19, [sp, #16]
  refine Reach.mk hrunf' (fk mf hCLf 9 _ (by omega) (by decide) (by omega) (by rfl)
    (show decode _ = some (.ldr .W64 .X64 false (.gpr 19#5) (.Offset .sp 16#64)) by
      decide +kernel)) ?_
  rw [ex_ldr64_sp 19#5 (by decide) 16#64 hal r2.2.1, r2.1, pc4]
  -- ldp x29, x30, [sp], #32
  refine Reach.mk hrunf' (fk mf hCLf 10 _ (by omega) (by decide) (by omega) (by rfl)
    (show decode _ = some (.ldp .W64 false (.gpr 29#5) (.gpr 30#5) (.PostIndex .sp 32#64)) by
      decide +kernel)) ?_
  rw [ex_ldp64_post_sp 29#5 30#5 (by decide) (by decide) 32#64 hal r0.2.1 r1.2.1, r0.1, r1.1, pc4]
  -- autiasp
  refine Reach.mk hrunf' (fk mf hCLf 11 _ (by omega) (by decide) (by omega) (by rfl)
    (show decode _ = some (.hint 0x1d#7) by decide +kernel)) ?_
  rw [fex_hint, pc4]
  refine Reach.mk hrunf' (fk mf hCLf 12 _ (by omega) (by decide) (by omega) (by rfl)
    (show decode _ = some (.moveWide .W64 .MOVZ (.gpr 1#5) 0#16 0) by decide +kernel)) ?_
  rw [fex_movz64 1#5 (by decide), pc4]
  refine Reach.mk hrunf' (fk mf hCLf 13 _ (by omega) (by decide) (by omega) (by rfl)
    (show decode _ = some (.moveWide .W64 .MOVZ (.gpr 2#5) 0#16 0) by decide +kernel)) ?_
  rw [fex_movz64 2#5 (by decide), pc4]
  refine Reach.mk hrunf' (fk mf hCLf 14 _ (by omega) (by decide) (by omega) (by rfl)
    (show decode _ = some (.moveWide .W64 .MOVZ (.gpr 3#5) 0#16 0) by decide +kernel)) ?_
  rw [fex_movz64 3#5 (by decide), pc4]
  refine Reach.mk hrunf' (fk mf hCLf 15 _ (by omega) (by decide) (by omega) (by rfl)
    (show decode _ = some (.moveWide .W64 .MOVZ (.gpr 4#5) 0#16 0) by decide +kernel)) ?_
  rw [fex_movz64 4#5 (by decide), pc4]
  refine Reach.mk hrunf' (fk mf hCLf 16 _ (by omega) (by decide) (by omega) (by rfl)
    (show decode _ = some (.moveWide .W64 .MOVZ (.gpr 5#5) 0#16 0) by decide +kernel)) ?_
  rw [fex_movz64 5#5 (by decide), pc4]
  refine Reach.mk hrunf' (fk mf hCLf 17 _ (by omega) (by decide) (by omega) (by rfl)
    (show decode _ = some (.moveWide .W64 .MOVZ (.gpr 6#5) 0#16 0) by decide +kernel)) ?_
  rw [fex_movz64 6#5 (by decide), pc4]
  refine Reach.mk hrunf' (fk mf hCLf 18 _ (by omega) (by decide) (by omega) (by rfl)
    (show decode _ = some (.moveWide .W64 .MOVZ (.gpr 7#5) 0#16 0) by decide +kernel)) ?_
  rw [fex_movz64 7#5 (by decide), pc4]
  refine Reach.mk hrunf' (fk mf hCLf 19 _ (by omega) (by decide) (by omega) (by rfl)
    (show decode _ = some (.moveWide .W64 .MOVZ (.gpr 16#5) 0#16 0) by decide +kernel)) ?_
  rw [fex_movz64 16#5 (by decide), pc4]
  refine Reach.mk hrunf' (fk mf hCLf 20 _ (by omega) (by decide) (by omega) (by rfl)
    (show decode _ = some (.moveWide .W64 .MOVZ (.gpr 17#5) 0#16 0) by decide +kernel)) ?_
  rw [fex_movz64 17#5 (by decide), pc4]
  refine Reach.mk hrunf' (fk mf hCLf 21 _ (by omega) (by decide) (by omega) (by rfl)
    (show decode _ = some (.ret (.gpr 30#5)) by decide +kernel)) ?_
  rw [ex_ret]
  refine Reach.done (hQ _ hrunf' rfl rfl ?_ ?_ ?_ hvf' ?_ hm2)
  · simp only [mkS_regs', upd_apply, BitVec.reduceEq, if_true, if_false]
  · simp only [mkS_regs', upd_apply, BitVec.reduceEq, if_true, if_false]
  · intro k hk1 hk2
    have ne : ∀ i : BitVec 5, (i.toNat < 20 ∨ 29 ≤ i.toNat) → k ≠ i := by
      intro i hi e; subst e; omega
    simp only [mkS_regs', upd_apply, ne 0#5 (by decide), ne 1#5 (by decide), ne 2#5 (by decide),
      ne 3#5 (by decide), ne 4#5 (by decide), ne 5#5 (by decide), ne 6#5 (by decide),
      ne 7#5 (by decide), ne 16#5 (by decide), ne 17#5 (by decide), ne 19#5 (by decide),
      ne 29#5 (by decide), ne 30#5 (by decide), if_false]
    exact hK20 k hk1 hk2
  · simp only [mkS_regs', upd_apply, BitVec.reduceEq, if_true, if_false]
    first
      | exact hlen
      | (rw [h19]; exact hlen)


set_option maxHeartbeats 4000000 in
theorem dispatch_nw (enc : Bool) (name : String) {F t16 t24 t32 : Nat} {n16 n24 n32 : String}
    (hF : IsF F) (hexp : name ∈ opensslDebianAesGcmLib.exports)
    (hsym : name ∈ opensslDebianAesGcmText.symbols.map Prod.fst)
    (hlk : lookup name opensslDebianAesGcmText.symbols = some F)
    (c16 : Case F 16 t16 n16) (c24 : Case F 60 t24 n24) (c32 : Case F 38 t32 n32)
    (h16 : publicOk n16 (fun _ => kernelSpecNoWrap 16 enc))
    (h24 : publicOk n24 (fun _ => kernelSpecNoWrap 24 enc))
    (h32 : publicOk n32 (fun _ => kernelSpecNoWrap 32 enc)) :
    publicOk name (armv8GcmSpecNoWrap enc) := by
  refine ⟨hexp, hsym, fun pl X hE => ?_⟩
  intro gc R s0 hpc hrun hpre hsp hCL
  show Reach (P pl X) s0 (SubroutineOutcome (withData pl (armv8GcmSpecNoWrap enc pl)) gc R s0)
  have hpreN : s0.mem ⊨ ⌜NoSignedWrap (s0.readReg64 .x0) gc.1.input.length⌝ ∗
      ((withData pl (armv8GcmSpec enc pl)).pre gc s0 ∗ R) := by
    simp only [withData, armv8GcmSpecNoWrap] at hpre ⊢
    exact Satisfies.of_eq hpre
  rw [sat_pure_sep] at hpreN
  obtain ⟨hnw, hpre⟩ := hpreN
  have hP := placeable hE
  rw [fnAddr_of hlk] at hpc
  obtain ⟨g, cap⟩ := gc
  -- the precondition
  have hpre' : s0.mem ⊨ ⌜BulkOk 0 g ∧ g.input.length = 16 * ((s0.readReg64 .x2).toNat / 16) ∧
        CapOk cap⌝ ∗ (memRegion (s0.sp - 112#64) 112 ∗
      (bulkMem (s0.readReg64 .x0) (s0.readReg64 .x1) (s0.readReg64 .x5) (s0.readReg64 .x4)
        (s0.readReg64 .x3) g ∗ armcapRes pl cap ∗ opensslDebianAesGcmLib.dataInit pl ∗ R)) := by
    simp only [withData, armv8GcmSpec, stackFrame] at hpre
    exact Satisfies.of_eq hpre
  rw [sat_pure_sep] at hpre'
  obtain ⟨⟨hg, hlen, hcap⟩, hm⟩ := hpre'
  obtain ⟨T, hT⟩ : ∃ T, T = s0.sp - 32#64 := ⟨_, rfl⟩
  have hal0 : s0.sp &&& 0b1111#64 = 0#64 := by
    simpa [State.spAligned] using hsp
  have hal : T &&& 0b1111#64 = 0#64 := by
    rw [hT]; exact al16_sub s0.sp 32 (by decide) (by decide) hal0
  -- split the stack frame into the kernel's 80 bytes and the 32 pushed here
  have e80 : s0.sp - 112#64 = T - 80#64 := by rw [hT]; bv_omega
  have e32 : T - 80#64 + BitVec.ofNat 64 80 = T := by bv_omega
  have hm1 := sat_sep_mono hm (memRegion_split (s0.sp - 112#64) 80 32 (by norm_num))
  rw [e80, e32, sepConj_assoc] at hm1
  rw [sepConj_left_comm] at hm1
  have hm2 := sat_sep_mono hm1 (region_cells T)
  rw [sepExists_sepConj, sat_sepExists] at hm2
  obtain ⟨a0, hm2⟩ := hm2
  rw [sepExists_sepConj, sat_sepExists] at hm2
  obtain ⟨a1, hm2⟩ := hm2
  rw [sepExists_sepConj, sat_sepExists] at hm2
  obtain ⟨a2, hm2⟩ := hm2
  rw [sepExists_sepConj, sat_sepExists] at hm2
  obtain ⟨d, hm2⟩ := hm2
  -- the round count
  obtain ⟨io, roK, roH, key, ks, x, o, xi, H, ivb⟩ := g
  have hks : KeySchedOk key ks := hg.1
  have hkl : key.length = 16 ∨ key.length = 24 ∨ key.length = 32 := hks.1
  have hkey : s0.mem ⊨ Cells T a0 a1 a2 d ∗ AesGcmDebian.bytesIn roK (s0.regs.regs 3#5) ks ∗
      (ioPre io (s0.regs.regs 0#5) (s0.regs.regs 1#5) x o ∗ (s0.regs.regs 5#5 ↦ₛ xi) ∗
        AesGcmDebian.bytesIn roH (s0.regs.regs 5#5 + 32#64) (htable H) ∗
        (s0.regs.regs 4#5 ↦ₛ ivb) ∗ memRegion (T - 80#64) 80 ∗ armcapRes pl cap ∗
        opensslDebianAesGcmLib.dataInit pl ∗ R) := by
    simp only [bulkMem, Reg.x0, Reg.x1, Reg.x3, Reg.x4, Reg.x5, readGpr_eq, ne_eq,
      BitVec.reduceEq, not_false_eq_true] at hm2
    exact Satisfies.of_eq hm2
  -- the two stores keep every other assertion
  have hw : ∀ (m : Memory) (w0 w1 w2 : BitVec 64) (F' : SepProp),
      m ⊨ Cells T w0 w1 w2 d ∗ F' → ∀ (u0 u1 : BitVec 64),
      (m.write64 T u0).write64 (T + 8#64) u1 ⊨ Cells T u0 u1 w2 d ∗ F' := by
    intro m w0 w1 w2 F' h u0 u1
    unfold Cells at h ⊢
    have h1 : m ⊨ (T ↦₆₄ w0) ∗ (((T + 8#64) ↦₆₄ w1) ∗ ((T + 16#64) ↦₆₄ w2) ∗
        ((T + 24#64) ↦₆₄ d) ∗ F') := Satisfies.of_eq h
    have h2 := sat64_write h1 u0
    have h3 : m.write64 T u0 ⊨ ((T + 8#64) ↦₆₄ w1) ∗ ((T ↦₆₄ u0) ∗ ((T + 16#64) ↦₆₄ w2) ∗
        ((T + 24#64) ↦₆₄ d) ∗ F') := Satisfies.of_eq h2
    exact Satisfies.of_eq (sat64_write h3 u1)
  have hw2 : ∀ (m : Memory) (w0 w1 w2 : BitVec 64) (F' : SepProp),
      m ⊨ Cells T w0 w1 w2 d ∗ F' → ∀ (u2 : BitVec 64),
      m.write64 (T + 16#64) u2 ⊨ Cells T w0 w1 u2 d ∗ F' := by
    intro m w0 w1 w2 F' h u2
    unfold Cells at h ⊢
    have h1 : m ⊨ ((T + 16#64) ↦₆₄ w2) ∗ ((T ↦₆₄ w0) ∗ ((T + 8#64) ↦₆₄ w1) ∗
        ((T + 24#64) ↦₆₄ d) ∗ F') := Satisfies.of_eq h
    exact Satisfies.of_eq (sat64_write h1 u2)
  have cw : ∀ (m : Memory) (w0 w1 w2 : BitVec 64) (F' : SepProp), m ⊨ Cells T w0 w1 w2 d ∗ F' →
      m.canWrite T 8 = true ∧ m.canWrite (T + 8#64) 8 = true ∧
        m.canWrite (T + 16#64) 8 = true := by
    intro m w0 w1 w2 F' h
    unfold Cells at h
    have h0 : m ⊨ (T ↦₆₄ w0) ∗ (((T + 8#64) ↦₆₄ w1) ∗ ((T + 16#64) ↦₆₄ w2) ∗
        ((T + 24#64) ↦₆₄ d) ∗ F') := Satisfies.of_eq h
    have h1 : m ⊨ ((T + 8#64) ↦₆₄ w1) ∗ ((T ↦₆₄ w0) ∗ ((T + 16#64) ↦₆₄ w2) ∗
        ((T + 24#64) ↦₆₄ d) ∗ F') := Satisfies.of_eq h
    have h2 : m ⊨ ((T + 16#64) ↦₆₄ w2) ∗ ((T ↦₆₄ w0) ∗ ((T + 8#64) ↦₆₄ w1) ∗
        ((T + 24#64) ↦₆₄ d) ∗ F') := Satisfies.of_eq h
    exact ⟨(sat64_read h0).2.2, (sat64_read h1).2.2, (sat64_read h2).2.2⟩
  obtain ⟨F', hF'⟩ : ∃ F' : SepProp, F' = AesGcmDebian.bytesIn roK (s0.regs.regs 3#5) ks ∗
      (ioPre io (s0.regs.regs 0#5) (s0.regs.regs 1#5) x o ∗ (s0.regs.regs 5#5 ↦ₛ xi) ∗
        AesGcmDebian.bytesIn roH (s0.regs.regs 5#5 + 32#64) (htable H) ∗
        (s0.regs.regs 4#5 ↦ₛ ivb) ∗ memRegion (T - 80#64) 80 ∗ armcapRes pl cap ∗
        opensslDebianAesGcmLib.dataInit pl ∗ R) := ⟨_, rfl⟩
  rw [← hF'] at hkey
  -- the prologue
  rw [show s0 = mkS s0 s0.pc s0.regs.regs s0.sp s0.pstate s0.mem s0.vregs.regs from rfl]
  conv => arg 3; rw [show mkS s0 s0.pc s0.regs.regs s0.sp s0.pstate s0.mem s0.vregs.regs = s0 from rfl]
  rw [hpc]
  have f : ∀ (m : Memory), (P pl X).CodeLoaded m → ∀ (i off : Nat) {w : BitVec 32} {ins : Instr},
      off = F + 4 * i → i ∉ relIdx → W[i]? = some w → decode w = some ins →
      (P pl X).fetchMem m (pl.base + BitVec.ofNat 64 off) = some ins :=
    fun m h i off _ _ ho hi hw hd => fe hP h hF i off hw ho hi hd
  refine Reach.mk hrun (f _ hCL 0 _ (by omega) (by decide) (by rfl)
    (show decode _ = some (.hint 0x22#7) by decide +kernel)) ?_
  rw [fex_hint, pc4]
  refine Reach.mk hrun (f _ hCL 1 _ (by omega) (by decide) (by rfl)
    (show decode _ = some (.logicalShift .W64 .ORR (.gpr 6#5) .xzr (.gpr 3#5) .LSL 0) by
      decide +kernel)) ?_
  rw [ex_mov 6#5 3#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (f _ hCL 2 _ (by omega) (by decide) (by rfl)
    (show decode _ = some (.hint 0x19#7) by decide +kernel)) ?_
  rw [fex_hint, pc4]
  -- stp x29, x30, [sp, #-32]!
  refine Reach.mkC hrun hCL (f _ hCL 3 _ (by omega) (by decide) (by rfl)
    (show decode _ = some (.stp .W64 (.gpr 29#5) (.gpr 30#5)
      (.PreIndex .sp 0xffffffffffffffe0#64)) by decide +kernel)) ?_
  have eT : s0.sp + 0xffffffffffffffe0#64 = T := by rw [hT]; bv_omega
  have c0 := cw _ _ _ _ _ hkey
  rw [ex_stp64_pre_sp 29#5 30#5 (by decide) (by decide) _ hal0 (by rw [eT]; exact c0.1)
    (by rw [eT]; exact c0.2.1), eT, pc4]
  intro hCL1
  simp only [mkS_mem] at hCL1
  have hm3 := hw _ _ _ _ _ hkey (upd s0.regs.regs 6#5 (s0.regs.regs 3#5) 29#5)
    (upd s0.regs.regs 6#5 (s0.regs.regs 3#5) 30#5)
  have e29 : upd s0.regs.regs 6#5 (s0.regs.regs 3#5) 29#5 = s0.regs.regs 29#5 := by
    simp only [upd_apply, BitVec.reduceEq, if_false]
  have e30 : upd s0.regs.regs 6#5 (s0.regs.regs 3#5) 30#5 = s0.regs.regs 30#5 := by
    simp only [upd_apply, BitVec.reduceEq, if_false]
  rw [e29, e30] at hm3 hCL1 ⊢
  obtain ⟨m1, hm1d⟩ : ∃ m1, m1 = (s0.mem.write64 T (s0.regs.regs 29#5)).write64 (T + 8#64)
      (s0.regs.regs 30#5) := ⟨_, rfl⟩
  rw [← hm1d] at hm3 hCL1 ⊢
  refine Reach.mk hrun (f _ hCL1 4 _ (by omega) (by decide) (by rfl)
    (show decode _ = some (.logicalShift .W64 .ORR (.gpr 7#5) .xzr (.gpr 1#5) .LSL 0) by
      decide +kernel)) ?_
  rw [ex_mov 7#5 1#5 (by decide) (by decide), pc4]
  refine Reach.mk hrun (f _ hCL1 5 _ (by omega) (by decide) (by rfl)
    (show decode _ = some (.addSubImm .W64 .ADD (.gpr 29#5) .sp 0#12 false) by
      decide +kernel)) ?_
  rw [ex_add_gpr_sp 29#5 (by decide), pc4]
  refine Reach.mk hrun (f _ hCL1 6 _ (by omega) (by decide) (by rfl)
    (show decode _ = some (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 5#5) .LSL 0) by
      decide +kernel)) ?_
  rw [ex_mov 3#5 5#5 (by decide) (by decide), pc4]
  -- ldr w1, [x6, #240]
  have hrd : m1.canRead (s0.regs.regs 3#5 + 240#64) 4 = true ∧
      m1.read32 (s0.regs.regs 3#5 + 240#64) = BitVec.ofNat 32 (rounds key.length) := by
    have h := hm3
    rw [hF', sepConj_left_comm] at h
    exact read32_rounds (readable_of_bytesIn h) hks.2.1 hks.2.2.2
  refine Reach.mk hrun (f _ hCL1 7 _ (by omega) (by decide) (by rfl)
    (show decode _ = some (.ldr .W32 .W32 false (.gpr 1#5) (.Offset (.gpr 6#5) 240#64)) by
      decide +kernel)) ?_
  rw [ex_ldr32_gpr 1#5 6#5 (by decide) (by decide) 240#64
    (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false]; exact hrd.1), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
  rw [hrd.2]
  -- str x19, [sp, #16]
  have c1 := cw _ _ _ _ _ hm3
  refine Reach.mkC hrun hCL1 (f _ hCL1 8 _ (by omega) (by decide) (by rfl)
    (show decode _ = some (.str .X64 (.gpr 19#5) (.Offset .sp 16#64)) by decide +kernel)) ?_
  rw [ex_str64_sp 19#5 (by decide) 16#64 hal c1.2.2, pc4]
  intro hCL2
  simp only [mkS_mem] at hCL2
  have hm4 := hw2 _ _ _ _ _ hm3 (s0.regs.regs 19#5)
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false] at hCL2 ⊢
  obtain ⟨m2, hm2d⟩ : ∃ m2, m2 = m1.write64 (T + 16#64) (s0.regs.regs 19#5) := ⟨_, rfl⟩
  rw [← hm2d] at hm4 hCL2 ⊢
  refine Reach.mk hrun (f _ hCL2 9 _ (by omega) (by decide) (by rfl)
    (show decode _ = some (.logicalImm .W64 .AND (.gpr 19#5) (.gpr 2#5)
      0xfffffffffffffff0#64) by decide +kernel)) ?_
  rw [ex_and_imm 19#5 2#5 (by decide) (by decide), pc4]
  simp only [upd_apply, BitVec.reduceEq, if_true, if_false]
  -- the switch: name the registers at its end
  have hsw : ∀ (j tgt kl : Nat) (sym : String), Case F j tgt sym → key.length = kl →
      publicOk sym (fun _ => kernelSpecNoWrap kl enc) → ∀ (r : BitVec 5 → BitVec 64) (ps : PState),
      r 0#5 = s0.regs.regs 0#5 → r 7#5 = s0.regs.regs 1#5 → r 3#5 = s0.regs.regs 5#5 →
      r 4#5 = s0.regs.regs 4#5 → r 6#5 = s0.regs.regs 3#5 →
      r 19#5 = s0.regs.regs 2#5 &&& 0xfffffffffffffff0#64 →
      (∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 → r k = s0.regs.regs k) →
      Reach (P pl X) (mkS s0 (pl.base + BitVec.ofNat 64 (F + 4 * j)) r T ps m2 s0.vregs.regs)
        (SubroutineOutcome (withData pl (armv8GcmSpecNoWrap enc pl))
          ((io, roK, roH, key, ks, x, o, xi, H, ivb), cap) R s0) := by
    intro j tgt kl sym c hk hpub r ps r0 r7 r3 r4 r6 r19 rk
    have hbk : BulkOk kl (io, roK, roH, key, ks, x, o, xi, H, ivb) :=
      (by unfold BulkOk; exact ⟨hg.1, Or.inr hk, hg.2.2⟩)
    have hl19 : (r 19#5).toNat = x.length := by
      rw [r19, and_mask_toNat]
      have h := hlen
      simp only [BulkGhost.input, Reg.x2, readGpr_eq, ne_eq, BitVec.reduceEq,
        not_false_eq_true] at h
      exact h.symm
    have hmS : m2 ⊨ Cells T (s0.regs.regs 29#5) (s0.regs.regs 30#5) (s0.regs.regs 19#5) d ∗
        bulkMem (r 0#5) (r 7#5) (r 3#5) (r 4#5) (r 6#5) (io, roK, roH, key, ks, x, o, xi, H, ivb) ∗
        armcapRes pl cap ∗ memRegion (T - 80#64) 80 ∗ opensslDebianAesGcmLib.dataInit pl ∗ R := by
      rw [r0, r7, r3, r4, r6]
      simp only [bulkMem]
      rw [hF'] at hm4
      exact Satisfies.of_eq hm4
    have hnw' : NoSignedWrap (r 0#5) x.length := by
      rw [r0]
      simpa only [BulkGhost.input, Reg.x0, readGpr_eq, ne_eq, BitVec.reduceEq,
        not_false_eq_true] using hnw
    refine seg_nw hE (enc := enc) (kl := kl) hF c.hj c.site c.call (hpub.2.2 pl X hE) hrun hCL2 hal
      hbk hcap hl19 hnw' hmS ?_
    intro sf hrunf hpcf hspf h19 h29 hk20 hvf h0 hmf
    unfold SubroutineOutcome Returned CallingConventionPreserved CalleeSavedPreserved
    refine Or.inl ⟨⟨?_, ?_, hrunf⟩, ⟨?_, ?_⟩, ?_⟩
    · rw [hpcf]
      simp only [Reg.lr, readGpr_eq, ne_eq, BitVec.reduceEq, not_false_eq_true]
    · rw [hspf, hT]; bv_omega
    · rw [hspf, hT]; bv_omega
    · have hc : ∀ k : BitVec 5, 20 ≤ k.toNat → k.toNat < 29 →
          sf.readReg64 (.gpr k) = s0.readReg64 (.gpr k) := by
        intro k hk1 hk2
        have h31 : k ≠ 31#5 := by intro e; subst e; simp at hk2
        rw [readGpr_eq _ _ h31, readGpr_eq _ _ h31, hk20 k hk1 hk2, rk k hk1 hk2]
      refine ⟨?_, hc _ (by decide) (by decide), hc _ (by decide) (by decide),
        hc _ (by decide) (by decide), hc _ (by decide) (by decide), hc _ (by decide) (by decide),
        hc _ (by decide) (by decide), hc _ (by decide) (by decide), hc _ (by decide) (by decide),
        hc _ (by decide) (by decide), ?_, hvf⟩
      · rw [readGpr_eq _ _ (by decide), readGpr_eq _ _ (by decide), h19]
      · simp only [Reg.fp, readGpr_eq, ne_eq, BitVec.reduceEq, not_false_eq_true]
        exact h29
    · have hx0 : (sf.readReg64 .x0).toNat = x.length := by
        simp only [Reg.x0, readGpr_eq, ne_eq, BitVec.reduceEq, not_false_eq_true]
        exact h0
      rw [r0, r7, r3, r4, r6] at hmf
      have hm5 : sf.mem ⊨ (memRegion (T - 80#64) 80 ∗
            Cells T (s0.regs.regs 29#5) (s0.regs.regs 30#5) (s0.regs.regs 19#5) d) ∗
          (bulkMemPost enc (s0.regs.regs 0#5) (s0.regs.regs 1#5) (s0.regs.regs 5#5)
            (s0.regs.regs 4#5) (s0.regs.regs 3#5) (io, roK, roH, key, ks, x, o, xi, H, ivb) ∗
            armcapRes pl cap ∗ opensslDebianAesGcmLib.dataInit pl ∗ R) := Satisfies.of_eq hmf
      have hm6 := sat_sep_mono hm5 (P' := memRegion (T - 80#64) 112)
        (Entails.trans (sepConj_mono (Entails.refl _) (cells_region _ _ _ _ _))
          (memRegion_merge (T - 80#64) T 80 32 e32.symm (by norm_num) (by norm_num)))
      rw [← e80] at hm6
      have hm7 : sf.mem ⊨ ⌜(sf.readReg64 .x0).toNat = x.length⌝ ∗ (memRegion (s0.sp - 112#64) 112 ∗
          (bulkMemPost enc (s0.regs.regs 0#5) (s0.regs.regs 1#5) (s0.regs.regs 5#5)
            (s0.regs.regs 4#5) (s0.regs.regs 3#5) (io, roK, roH, key, ks, x, o, xi, H, ivb) ∗
            armcapRes pl cap ∗ opensslDebianAesGcmLib.dataInit pl ∗ R)) :=
        sat_pure_sep.mpr ⟨hx0, hm6⟩
      simp only [withData, armv8GcmSpecNoWrap, armv8GcmSpec, stackFrame, BulkGhost.input, Reg.x0, Reg.x1, Reg.x3,
        Reg.x4, Reg.x5, readGpr_eq, ne_eq, BitVec.reduceEq, not_false_eq_true]
      simp only [Reg.x0, readGpr_eq, ne_eq, BitVec.reduceEq, not_false_eq_true] at hm7
      exact Satisfies.of_eq hm7
  -- cmp w1, #12
  refine Reach.mk hrun (f _ hCL2 10 _ (by omega) (by decide) (by rfl)
    (show decode _ = some (.addSubImm .W32 .SUBS .xzr (.gpr 1#5) 12#12 false) by
      decide +kernel)) ?_
  rw [ex_cmp32 1#5 (by decide) 12#12 ((BitVec.ofNat 32 (rounds key.length)).zeroExtend 64)
    (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false]), pc4]
  refine Reach.mk hrun (f _ hCL2 11 _ (by omega) (by decide) (by rfl)
    (show decode _ = some (.bCond .EQ 0xc4#64) by decide +kernel)) ?_
  rw [ex_bcond]
  rcases hkl with hk | hk | hk
  rotate_left
  · -- 24-byte keys
    rw [if_pos (by rw [hk]; decide), show F + 4 * 0 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 =
      F + 44 by omega, show (0xc4#64 : BitVec 64) = BitVec.ofNat 64 196 from rfl, pc_add,
      show F + 44 + 196 = F + 4 * 60 by omega]
    refine hsw 60 t24 24 n24 c24 hk h24 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals try (simp only [upd_apply, BitVec.reduceEq, if_true, if_false])
    intro k hk1 hk2
    have ne : ∀ i : BitVec 5, (i.toNat < 20 ∨ 29 ≤ i.toNat) → k ≠ i := by
      intro i hi e; subst e; omega
    simp only [ne 1#5 (by decide), ne 3#5 (by decide), ne 6#5 (by decide), ne 7#5 (by decide),
      ne 19#5 (by decide), ne 29#5 (by decide), if_false]
  all_goals
    rw [if_neg (by rw [hk]; decide), pc4]
    refine Reach.mk hrun (f _ hCL2 12 _ (by omega) (by decide) (by rfl)
      (show decode _ = some (.addSubImm .W32 .SUBS .xzr (.gpr 1#5) 14#12 false) by
        decide +kernel)) ?_
    rw [ex_cmp32 1#5 (by decide) 14#12 ((BitVec.ofNat 32 (rounds key.length)).zeroExtend 64)
      (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false]), pc4]
    refine Reach.mk hrun (f _ hCL2 13 _ (by omega) (by decide) (by rfl)
      (show decode _ = some (.bCond .EQ 0x64#64) by decide +kernel)) ?_
    rw [ex_bcond]
  · -- 32-byte keys
    rw [if_pos (by rw [hk]; decide), show F + 4 * 0 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 =
      F + 52 by omega, show (0x64#64 : BitVec 64) = BitVec.ofNat 64 100 from rfl, pc_add,
      show F + 52 + 100 = F + 4 * 38 by omega]
    refine hsw 38 t32 32 n32 c32 hk h32 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals try (simp only [upd_apply, BitVec.reduceEq, if_true, if_false])
    intro k hk1 hk2
    have ne : ∀ i : BitVec 5, (i.toNat < 20 ∨ 29 ≤ i.toNat) → k ≠ i := by
      intro i hi e; subst e; omega
    simp only [ne 1#5 (by decide), ne 3#5 (by decide), ne 6#5 (by decide), ne 7#5 (by decide),
      ne 19#5 (by decide), ne 29#5 (by decide), if_false]
  · -- 16-byte keys
    rw [if_neg (by rw [hk]; decide), pc4]
    refine Reach.mk hrun (f _ hCL2 14 _ (by omega) (by decide) (by rfl)
      (show decode _ = some (.addSubImm .W32 .SUBS .xzr (.gpr 1#5) 10#12 false) by
        decide +kernel)) ?_
    rw [ex_cmp32 1#5 (by decide) 10#12 ((BitVec.ofNat 32 (rounds key.length)).zeroExtend 64)
      (by simp only [upd_apply, BitVec.reduceEq, if_true, if_false]), pc4]
    refine Reach.mk hrun (f _ hCL2 15 _ (by omega) (by decide) (by rfl)
      (show decode _ = some (.bCond .NE 0x24#64) by decide +kernel)) ?_
    rw [ex_bcond, if_neg (by rw [hk]; decide), pc4,
      show F + 4 * 0 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4 =
        F + 4 * 16 by omega]
    refine hsw 16 t16 16 n16 c16 hk h16 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals try (simp only [upd_apply, BitVec.reduceEq, if_true, if_false])
    intro k hk1 hk2
    have ne : ∀ i : BitVec 5, (i.toNat < 20 ∨ 29 ≤ i.toNat) → k ≠ i := by
      intro i hi e; subst e; omega
    simp only [ne 1#5 (by decide), ne 3#5 (by decide), ne 6#5 (by decide), ne 7#5 (by decide),
      ne 19#5 (by decide), ne 29#5 (by decide), if_false]

end AesGcmArmv8
end

open AesGcmArmv8 AesGcmDebian in
theorem solution :
    publicOk "armv8_aes_gcm_encrypt" (armv8GcmSpecNoWrap true) ∧
    publicOk "armv8_aes_gcm_decrypt" (armv8GcmSpecNoWrap false) := by
  constructor
  · exact dispatch_nw true "armv8_aes_gcm_encrypt" (F := 64292) (Or.inl rfl) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (enc_case 16 31904 _ (by decide) (by simp))
      (enc_case 60 39728 _ (by decide) (by simp))
      (enc_case 38 48352 _ (by decide) (by simp))
      publicOk_unroll8_eor3_aes_gcm_enc_128_kernel_v2 publicOk_unroll8_eor3_aes_gcm_enc_192_kernel_v2
      publicOk_unroll8_eor3_aes_gcm_enc_256_kernel_v2
  · exact dispatch_nw false "armv8_aes_gcm_decrypt" (F := 64812) (Or.inr rfl) (by decide +kernel)
      (by decide +kernel) (by decide +kernel)
      (dec_case 16 35808 _ (by decide) (by simp))
      (dec_case 60 44032 _ (by decide) (by simp))
      (dec_case 38 53056 _ (by decide) (by simp))
      publicOk_unroll8_eor3_aes_gcm_dec_128_kernel_v2 publicOk_unroll8_eor3_aes_gcm_dec_192_kernel_v2
      publicOk_unroll8_eor3_aes_gcm_dec_256_kernel_v2

