-- Prove2me | solution 1 for AesGcmDebian.exists_gcmOk
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-28T22:09:55.983146+00:00
-- url     : https://prove2.me/submissions/53fa52b8-7d09-43dc-93e4-5808f58b7c6f

import Definitions.hex_4a.hex_3d.Def_AesGcmDebian_GcmRep
import Definitions.hex_ea.hex_e0.Def_AesGcmDebian_PlacedObj
import Definitions.hex_76.hex_0a.Def_AesGcmDebian_Ref
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec
import Mathlib.Tactic.IntervalCases
import Theorems.hex_18.hex_09.Thm_AesGcmDebian_gcm_init_ok
import Theorems.hex_04.hex_93.Thm_AesGcmDebian_gcm_setiv_ok
import Theorems.hex_c3.hex_10.Thm_AesGcmDebian_gcm_aad_ok
import Theorems.hex_7b.hex_36.Thm_AesGcmDebian_gcm_encrypt_ok
import Theorems.hex_78.hex_89.Thm_AesGcmDebian_gcm_decrypt_ok
import Theorems.hex_06.hex_d9.Thm_AesGcmDebian_gcm_encrypt_ctr32_ok
import Theorems.hex_65.hex_03.Thm_AesGcmDebian_gcm_decrypt_ctr32_ok
import Theorems.hex_a1.hex_f9.Thm_AesGcmDebian_gcm_finish_ok
import Theorems.hex_90.hex_d1.Thm_AesGcmDebian_gcm_tag_ok
import Theorems.hex_cd.hex_81.Thm_AesGcmDebian_gcm_refusals_ok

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

theorem uAt_congr (n : Nat) (a b : List (BitVec 8)) (off : Nat)
    (h : ∀ i, i < n → a.getD (off + i) 0 = b.getD (off + i) 0) : uAt n a off = uAt n b off := by
  unfold uAt
  have : ∀ l : List Nat, (∀ i ∈ l, i < n) →
      l.foldr (fun i acc => acc * 256 + (a.getD (off + i) 0).toNat) 0 =
      l.foldr (fun i acc => acc * 256 + (b.getD (off + i) 0).toNat) 0 := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro hx
      simp only [List.foldr_cons]
      rw [ih (fun i hi => hx i (List.mem_cons_of_mem _ hi)), h x (hx x List.mem_cons_self)]
  exact this _ (fun i hi => List.mem_range.mp hi)

/-- Two byte strings of one length that agree on `[off, off + n)` have the same slice there. -/
theorem slice_congr (n off : Nat) (a b : List (BitVec 8)) (hl : a.length = b.length)
    (h : ∀ i, i < n → a.getD (off + i) 0 = b.getD (off + i) 0) :
    (a.drop off).take n = (b.drop off).take n := by
  apply List.ext_getElem
  · simp [hl]
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_drop]
    have hi : i < n := by simp at h1; omega
    have ha : off + i < a.length := by simp at h1; omega
    have := h i hi
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem (hl ▸ ha : off + i < b.length)] using this

theorem mresOk : MresOk gcmRep := by
  intro pl ctx ks cb key iv A ct h
  exact h.2.2.2.2.2.2.2.2.2.2.2.1

theorem viewStep : ViewStep gcmRep := by
  intro pl ctx ks cb cb' key iv A C C' hl hl' h hv hv' hag
  obtain ⟨_, _, h368, h384, _, hm⟩ := h
  obtain ⟨hEK, h48, _, _, _, _, _, _, _⟩ := hm
  obtain ⟨hC, _, _, _, _, _, _, _, _, _⟩ := hv
  obtain ⟨hC', hY', hA', hL', hX', hT', hg', hm', ha', hk'⟩ := hv'
  have hag' : ∀ off n, (∀ i, i < n → 16 ≤ off + i ∧ (off + i < 56 ∨ 80 ≤ off + i)) →
      ∀ i, i < n → cb'.getD (off + i) 0 = cb.getD (off + i) 0 := by
    intro off n hr i hi
    exact hag _ (hr i hi).1 (hr i hi).2
  refine ⟨hT', hg', ?_, ?_, hk', ?_⟩
  · rw [uAt_congr 8 cb' cb 368 (hag' 368 8 (by omega))]; exact h368
  · rw [uAt_congr 8 cb' cb 384 (hag' 384 8 (by omega))]; exact h384
  show MsgRep cb' key iv A (some (C ++ C'))
  have hn : (C ++ C').length % 16 = 0 := hC'
  refine ⟨?_, hA', hL', ?_, ?_, ?_, ?_, ?_, ha', ?_⟩
  · rw [slice_congr 16 32 cb' cb (by omega) (hag' 32 16 (by omega))]; exact hEK
  · simp only [Option.getD_some]
    rw [hY', show ((C ++ C').length + 15) / 16 = (C ++ C').length / 16 by omega]
  · intro hc; exact absurd hn hc
  · rw [hm']; omega
  · rw [hm']; simp only [Option.getD_some]; omega
  · intro _; exact hm'
  · intro t ht
    rw [hm'] at ht ⊢
    rw [hX', List.take_zero, List.nil_append,
      ghashFrom_ghashBytes _ _ _ (by
        have := zeroPad16_length_mod A
        simp only [List.length_append] at hn ⊢; omega),
      show zeroPad16 A ++ (C ++ C') ++ t = zeroPad16 A ++ (C ++ C') ++ t from rfl]

end AesGcm128

end
end

section
section
open AesGcmDebian

theorem AesGcmDebian.exists_gcmOk_dev : ∃ Rep : GcmRep, GcmOk Rep :=
  ⟨gcmRep, AesGcm128.mresOk, AesGcm128.viewStep, gcm_init_ok, gcm_setiv_ok, gcm_aad_ok,
    gcm_encrypt_ok, gcm_decrypt_ok, gcm_encrypt_ctr32_ok, gcm_decrypt_ctr32_ok, gcm_finish_ok.1,
    gcm_tag_ok, gcm_refusals_ok.1, gcm_refusals_ok.2.1, gcm_refusals_ok.2.2.1,
    gcm_refusals_ok.2.2.2.1, gcm_refusals_ok.2.2.2.2.1, gcm_refusals_ok.2.2.2.2.2,
    gcm_finish_ok.2⟩

end
end

section
open AesGcmDebian

theorem solution : ∃ Rep : GcmRep, GcmOk Rep := by
  apply AesGcmDebian.exists_gcmOk_dev <;> assumption

end
