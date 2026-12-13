-- Prove2me | Definitions.hex_68.hex_98.Def_DSubmissionAdaptiveNativeFreeFramePackedIngress
-- name    : DSubmissionAdaptiveNativeFreeFramePackedIngress
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T21:47:31.218432+00:00
-- url     : https://prove2.me/theorems/689824d8-78a7-5c5b-9e5b-339409bde281
-- title:
--   D module Submission.AdaptiveNative.FreeFramePackedIngress
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_ec.hex_54.Def_DSubmissionAdaptiveNativeFreeFrameNativeCoordinates

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The physical aligned row for the output of the short matrix

Only the Walsh prefix is replaced by a frequency. The reserved head and all
outside-prefix short-matrix coefficients reach the numeric representative in
their original order. Its canonical coordinates plus the Walsh input recover
the original physical native vector. -/
namespace AdaptiveDFT.FreeFramePackedIngress
open OAI.PowerSaving.Binary Finset
open AdaptiveLabelFrames (Bit unit)
open LinearPhysicalChartsRAM (Layout insertZero)
open LinearPhysicalChartCorrectness (bit Encodes survivor)
open LinearAuxiliaryMatrixRAM (pack bits_pack)
open FreeFramePackedAlign (Head Tail headIx tailIx slice full_at)
noncomputable section

abbrev width (l : Layout) := l.h+l.r+l.tailBits
def pivot (l : Layout) : Fin l.d := ⟨l.h+l.r,by dsimp [Layout.d]; omega⟩
def inputPrefix (l : Layout) (z : Space (Fin (width l))) : Space (Head l) :=
  fun j => z ⟨j,by have := j.isLt; dsimp [width]; omega⟩
def prefixVector (l : Layout) (u : Space (Head l)) : Space (Fin l.d) :=
  fun j => if h : j.val<l.h then u ⟨j.val,h⟩ else 0
def address (l : Layout) (t : Bit) (z : Space (Fin (width l))) (k : Fin l.F) :=
  t.val+2*(k.val+l.F*(pack z/l.F))

theorem parts (l : Layout) (t : Bit) (z : Space (Fin (width l))) (k : Fin l.F) :
    let i := address l t z k
    ((i%2:ℕ):Bit)=t ∧ i/2/l.F=pack z/l.F ∧ i/2%l.F=k := by
  have h : t.val<2 := t.val_lt
  simp [address,Nat.add_mul_div_left _ _ (by decide : 0<2),Nat.mod_eq_of_lt h,Nat.mod_eq_of_lt k.isLt,Nat.div_eq_of_lt h]
  rw [Nat.add_mul_div_left _ _ (show 0<l.F from Nat.two_pow_pos l.h),Nat.div_eq_of_lt k.isLt,zero_add]

/-- The selected Walsh address reads back the substituted prefix exactly. -/
theorem frequency (l : Layout) (t : Bit) (z : Space (Fin (width l))) (u : Space (Head l)) :
    FreeFramePackedAlign.freq l (address l t z ⟨pack u,LinearAuxiliaryMatrixRAM.pack_bound u⟩)=u := by
  funext j
  have hk := (parts l t z ⟨pack u,LinearAuxiliaryMatrixRAM.pack_bound u⟩).2.2
  change bit _ j=_
  rw [hk]
  exact bits_pack u j

/-- The representative retains the head and all outside-prefix bits, so
the substituted frequency cannot change its coordinates. -/
theorem slice_frequency (l : Layout) (u : Space (Head l)) (t : Bit) (z : Space (Fin (width l))) (k k' : Fin l.F) :
    slice l u (address l t z k)=slice l u (address l t z k') := by
  have h (j : Fin l.F) : FreeFramePackedAlign.rep l (address l t z j)=
      (l.F*insertZero l.R (pack z/l.F)) ^^^ (((t.val+MiddleGaugeTableRAM.parity (pack z/l.F) l.covector)%2)*l.endpoint) := by
    have ht : (address l t z j)%2=t.val := by simp [address,Nat.mod_eq_of_lt t.val_lt]
    simp only [FreeFramePackedAlign.rep,LinearPhysicalChartsRAM.representative,LinearPhysicalChartsRAM.scalar,(parts l t z j).2.1,ht]
  unfold FreeFramePackedAlign.slice
  rw [h,h]

theorem address_lt (l : Layout) (t : Bit) (z : Space (Fin (width l))) (k : Fin l.F) :
    address l t z k<l.N := by
  have hF : 0<l.F := Nat.two_pow_pos _
  have ht : t.val<2 := t.val_lt
  have hk := k.isLt
  have hb := LinearAuxiliaryMatrixRAM.pack_bound z
  have hpow : 2^(width l)=l.F*2^(l.r+l.tailBits) := by simp [width,Layout.F,pow_add,mul_assoc]
  rw [hpow] at hb
  have hd : pack z/l.F < 2^(l.r+l.tailBits) := (Nat.div_lt_iff_lt_mul hF).mpr (by simpa [mul_comm] using hb)
  have hx := Nat.mul_le_mul_left l.F (Nat.succ_le_of_lt hd)
  rw [Nat.mul_succ] at hx
  change t.val+2*(k.val+l.F*(pack z/l.F))<2^(width l+1)
  rw [pow_succ,hpow]
  omega

theorem no_prefix (l : Layout) (q : ℕ) (j : Fin l.d) (hj : j.val<l.h) :
    (survivor l q).val j=0 := by
  change bit (2^l.h*insertZero l.R q) j=0
  simp [bit,Nat.testBit_two_pow_mul,show ¬l.h≤j.val by omega]

theorem nonprefix (l : Layout) (q : ℕ) (k : Fin (width l)) (hk : l.h≤k.val) :
    (survivor l q).val ((pivot l).succAbove k)=bit q (k.val-l.h) := by
  by_cases hb : k.val<l.h+l.r
  · rw [Fin.succAbove_of_castSucc_lt _ _ (show k.castSucc<pivot l from hb)]
    change bit (2^l.h*insertZero (2^l.r) q) k.val=_
    simp only [bit,Nat.testBit_two_pow_mul,hk,decide_true,Bool.true_and,insertZero]
    rw [Nat.add_comm,Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
    simp [show k.val-l.h<l.r by omega]
  · rw [Fin.succAbove_of_le_castSucc _ _ (show pivot l≤k.castSucc from by change l.h+l.r≤k.val; omega)]
    change bit (2^l.h*insertZero (2^l.r) q) (k.val+1)=_
    simp only [bit,Nat.testBit_two_pow_mul,show l.h≤k.val+1 by omega,decide_true,Bool.true_and,insertZero]
    rw [Nat.add_comm,Nat.testBit_two_pow_mul_add _ (Nat.mod_lt _ (Nat.two_pow_pos _))]
    simp only [show ¬k.val+1-l.h<l.r by omega,ite_false,show 2*(q/2^l.r)=2^1*(q/2^l.r) by simp,
      Nat.testBit_two_pow_mul,Nat.testBit_div_two_pow,show 1≤k.val+1-l.h-l.r by omega,decide_true,Bool.true_and]
    congr 3
    omega

theorem split_rest (l : Layout) (R : LinearAdaptedPivot.Rest (pivot l)) (z : Space (Fin (width l)))
    (hz : ∀ j, R.val ((pivot l).succAbove j)=z j) :
    R.val=prefixVector l (inputPrefix l z)+(survivor l (pack z/l.F)).val := by
  funext j
  change R.val j=prefixVector l (inputPrefix l z) j+(survivor l (pack z/l.F)).val j
  by_cases hp : j=pivot l
  · subst j
    have h : R.val (pivot l)=0 := R.property
    have hs : (survivor l (pack z/l.F)).val (pivot l)=0 := (survivor l (pack z/l.F)).property
    rw [h,hs,add_zero]; simp [prefixVector,pivot]
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hp
  rw [hz]
  by_cases hk : k.val<l.h
  · have hs := Fin.succAbove_of_castSucc_lt (pivot l) k (by change k.val<l.h+l.r; omega)
    rw [hs,no_prefix l (pack z/l.F) k.castSucc hk,add_zero]
    simp [prefixVector,inputPrefix,hk]
  · have hle : l.h≤k.val := by omega
    have hskip : l.h≤((pivot l).succAbove k).val := by
      by_cases hc : k.castSucc<pivot l
      · rwa [Fin.succAbove_of_castSucc_lt _ _ hc]
      · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hc)]; change l.h≤k.val+1; omega
    rw [nonprefix _ _ _ hle]
    simp only [prefixVector,show ¬((pivot l).succAbove k).val<l.h by omega,↓reduceDIte,zero_add]
    rw [←bits_pack z k]
    change bit (pack z) k.val=bit (pack z/2^l.h) (k.val-l.h)
    simp [bit,Nat.testBit_div_two_pow,show k.val-l.h+l.h=k.val by omega]

theorem vanishes {E : Type*} [AddCommGroup E] [Module Bit E] (l : Layout)
    (C : Space (Fin l.d) ≃ₗ[Bit] E) (c : E →ₗ[Bit] Bit) (hc : ∀ j : Head l, c (C (unit (headIx l j)))=0)
    (u : Space (Head l)) : c (C (prefixVector l u))=0 := by
  have he : prefixVector l u=∑ j : Head l, u j • unit (headIx l j) := by
    funext i
    simp only [prefixVector,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,unit,mul_ite,mul_one,mul_zero]
    by_cases h : i.val<l.h
    · let k : Head l := ⟨i,h⟩
      have e (j : Head l) : i=headIx l j ↔ k=j := by simp [Fin.ext_iff,k,headIx]
      simp [h,e,k]
    · have e (j : Head l) : i≠headIx l j := by intro hi; subst i; exact h j.isLt
      simp [h,e]
  rw [he,map_sum,map_sum]
  simp [map_smul,hc]

variable {E : Type*} [AddCommGroup E] [Module Bit E]

/-- On every Walsh frequency, the concrete aligned slice of a generated
nonpivot short word reconstructs the original physical input. -/
theorem packed_full (l : Layout) (C : Space (Fin l.d) ≃ₗ[Bit] E) (v : E) (c : E →ₗ[Bit] Bit)
    (enc : Encodes l C v c) (hp : C.symm v (pivot l)=1) (hn : c v=1)
    (hc : ∀ j : Head l, c (C (unit (headIx l j)))=0) (X : E) (t : Bit) (z : Space (Fin (width l)))
    (ht : c X=t) (hz : ∀ j, (LinearAdaptedPivot.read C v c (pivot l) hp X).2.val ((pivot l).succAbove j)=z j)
    (k : Fin l.F) :
    let s := slice l (inputPrefix l z) (address l t z k)
    (∀ j, s.full (.inl j)=C.symm X (headIx l j)) ∧ (∀ j, s.full (.inr j)=C.symm X (tailIx l j)) := by
  let i := address l t z k
  let R := LinearAdaptedPivot.read C v c (pivot l) hp X
  let u := inputPrefix l z
  let q := pack z/l.F
  have hsplit := split_rest l R.2 z hz
  obtain ⟨hti,hq,_⟩ := parts l t z k
  have hphys : FreeFramePackedAlign.physical l C v c u i=X := by
    rw [←LinearAdaptedPivot.synth_read C v c (pivot l) hp hn X]
    change C (prefixVector l u)+(C (survivor l (i/2/l.F)).val+(((i%2:ℕ):Bit)+c (C (survivor l (i/2/l.F)).val)) • v)=
      C R.2.val+(c X+c (C R.2.val)) • v
    rw [show i/2/l.F=q from hq,show ((i%2:ℕ):Bit)=t from hti,hsplit,map_add,map_add,vanishes l C c hc,zero_add,ht,add_assoc]
  have hh := full_at l C v c enc u i (address_lt l t z k)
  rw [hphys] at hh
  exact hh

end
end AdaptiveDFT.FreeFramePackedIngress


