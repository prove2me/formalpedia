-- Prove2me | Definitions.hex_35.hex_c0.Def_DSubmissionAdaptiveNativeBundleBitOrder
-- name    : DSubmissionAdaptiveNativeBundleBitOrder
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T21:35:07.305077+00:00
-- url     : https://prove2.me/theorems/35c06700-4457-508f-8bbf-41527f5da7d6
-- title:
--   D module Submission.AdaptiveNative.BundleBitOrder
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_3e.hex_f9.Def_DSubmissionAdaptiveNativeAdaptiveAxisPassRAM
import Definitions.hex_9f.hex_24.Def_DSubmissionRippleRoleMoves

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Bit order of a gathered Walsh fiber

The offset builder appends each new physical bit to the high end of its
own tape. The witness here embeds each compressed axis at its physical
position and identifies the emitted offsets with binary addresses.
-/

namespace AdaptiveDFT.BundleBitOrder
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.Binary Finset
open AdaptiveAxisPassRAM (bitOffsets doubleOffsets)
noncomputable section

def count (pick : ℕ → Bool) (side : Bool) : ℕ → ℕ
  | 0 => 0
  | k+1 => count pick side k + if pick k=side then 1 else 0

def offsets (pick : ℕ → Bool) (side : Bool) (k : ℕ) :=
  if side then (bitOffsets pick k).2 else (bitOffsets pick k).1

theorem offsets_succ (pick : ℕ → Bool) (side : Bool) (k : ℕ) :
    offsets pick side (k+1) =
      if pick k=side then doubleOffsets (2^k) (offsets pick side k) else offsets pick side k := by
  cases side <;> cases h : pick k <;> simp [offsets,bitOffsets,h]

theorem offsets_len (pick : ℕ → Bool) (side : Bool) (k : ℕ) :
    (offsets pick side k).len=2^(count pick side k) := by
  induction k with
  | zero => cases side <;> rfl
  | succ k ih => by_cases h : pick k=side <;> simp [offsets_succ,count,h,ih,doubleOffsets,pow_succ']

theorem countCast (pick : ℕ → Bool) (side : Bool) (k : ℕ) (b : ℕ)
    (h : (if pick k=side then 1 else 0)=b) : count pick side (k+1)=count pick side k+b :=
  congrArg (count pick side k+·) h

/-- In increasing tape order, compressed bits are mapped to precisely
the selected physical positions. -/
def axis (pick : ℕ → Bool) (side : Bool) : (k : ℕ) → Fin (count pick side k) → Fin k
  | 0 => Fin.elim0
  | k+1 => fun i =>
    if h : pick k=side then
      Fin.lastCases (Fin.last k) (fun j => (axis pick side k j).castSucc)
        (i.cast (countCast pick side k 1 (if_pos h)))
    else (axis pick side k (i.cast ((countCast pick side k 0 (if_neg h)).trans (Nat.add_zero _)))).castSucc

theorem axis_old (pick : ℕ → Bool) (side : Bool) (k : ℕ) (h : pick k≠side) (i : Fin (count pick side k)) :
    axis pick side (k+1) (i.cast (((countCast pick side k 0 (if_neg h)).trans (Nat.add_zero _))).symm) =
      (axis pick side k i).castSucc := by
  simp only [axis,dif_neg h]
  rfl

theorem axis_castSucc (pick : ℕ → Bool) (side : Bool) (k : ℕ) (h : pick k=side) (i : Fin (count pick side k)) :
    axis pick side (k+1) (i.castSucc.cast (countCast pick side k 1 (if_pos h)).symm) =
      (axis pick side k i).castSucc := by
  simp only [axis,dif_pos h]
  exact Fin.lastCases_castSucc ..

theorem axis_last (pick : ℕ → Bool) (side : Bool) (k : ℕ) (h : pick k=side) :
    axis pick side (k+1) ((Fin.last (count pick side k)).cast (countCast pick side k 1 (if_pos h)).symm) =
      Fin.last k := by
  simp only [axis,dif_pos h]
  exact Fin.lastCases_last ..

theorem low_index (k : ℕ) (x : Bits (k+1)) :
    (bits (k+1)).loc x = (bits k).loc (fun i => x i.castSucc)+(x (Fin.last k)).val*2^k := by
  rw [bits_loc,bits_loc,Fin.sum_univ_castSucc]
  rfl

theorem cast_index (n k : ℕ) (h : n=k) (x : Bits n) :
    (bits n).loc x=(bits k).loc (fun i => x (i.cast h.symm)) := by subst k; rfl

/-- The physical offset for a compressed bit word is the binary sum
over the positions chosen by the mask, with its original bit order. -/
theorem offset_word (pick : ℕ → Bool) (side : Bool) (k : ℕ) (x : Bits (count pick side k)) :
    (offsets pick side k).look ((bits (count pick side k)).loc x) 0 =
      ∑ i : Fin (count pick side k), (x i).val*2^((axis pick side k i).val) := by
  induction k with
  | zero =>
    have hsum : (∑ i : Fin (count pick side 0), (x i).val*2^((axis pick side 0 i).val))=0 :=
      sum_eq_zero fun i _ => Fin.elim0 i
    rw [hsum]
    cases side <;> simp [offsets,bitOffsets,Tape.look_tab]
  | succ k ih =>
    by_cases h : pick k=side
    · let e := countCast pick side k 1 (if_pos h)
      let y : Bits (count pick side k+1) := fun i => x (i.cast e.symm)
      let z : Bits (count pick side k) := fun i => y i.castSucc
      let n := 2^(count pick side k)
      have hl : (bits (count pick side (k+1))).loc x = (bits (count pick side k)).loc z +
          (y (Fin.last (count pick side k))).val*n := (cast_index _ _ e x).trans (low_index _ y)
      have hZ : (bits (count pick side k)).loc z<n := (bits _).bd _
      have hb : (y (Fin.last (count pick side k))).val<2 := ZMod.val_lt _
      have ht : (bits (count pick side k)).loc z+(y (Fin.last (count pick side k))).val*n<2*n := by
        interval_cases (y (Fin.last (count pick side k))).val <;> omega
      rw [offsets_succ,if_pos h,hl,doubleOffsets,offsets_len]
      rw [Tape.look_tab,if_pos ht]
      rw [show ((bits (count pick side k)).loc z+(y (Fin.last (count pick side k))).val*n)%n =
          (bits (count pick side k)).loc z by rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hZ]]
      rw [show ((bits (count pick side k)).loc z+(y (Fin.last (count pick side k))).val*n)/n =
          (y (Fin.last (count pick side k))).val by
        rw [Nat.add_mul_div_right _ _ (by dsimp [n]; positivity), Nat.div_eq_of_lt hZ,zero_add]]
      rw [ih z,←(finCongr e).symm.sum_comp,Fin.sum_univ_castSucc]
      simp only [finCongr_symm,finCongr_apply,axis_castSucc pick side k h,axis_last pick side k h,Fin.val_castSucc,Fin.val_last]
      rfl
    · let e := (countCast pick side k 0 (if_neg h)).trans (Nat.add_zero _)
      let y : Bits (count pick side k) := fun i => x (i.cast e.symm)
      rw [offsets_succ,if_neg h,cast_index _ _ e x,ih y,←(finCongr e).symm.sum_comp]
      simp only [finCongr_symm,finCongr_apply,axis_old pick side k h,Fin.val_castSucc]
      rfl

theorem axis_selected (pick : ℕ → Bool) (side : Bool) (k : ℕ) (i : Fin (count pick side k)) :
    pick (axis pick side k i).val=side := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    by_cases h : pick k=side
    · let e := finCongr (countCast pick side k 1 (if_pos h))
      obtain ⟨i,rfl⟩ := e.symm.surjective i
      refine Fin.lastCases (motive:=fun j => pick (axis pick side (k+1) (e.symm j)).val=side) ?_ (fun j => ?_) i
      · change pick (axis pick side (k+1) ((Fin.last _).cast (countCast pick side k 1 (if_pos h)).symm)).val=side
        rw [axis_last pick side k h]
        exact h
      · change pick (axis pick side (k+1) (j.castSucc.cast (countCast pick side k 1 (if_pos h)).symm)).val=side
        rw [axis_castSucc pick side k h]
        exact ih j
    · let e := finCongr ((countCast pick side k 0 (if_neg h)).trans (Nat.add_zero _))
      obtain ⟨i,rfl⟩ := e.symm.surjective i
      change pick (axis pick side (k+1) (i.cast
        ((countCast pick side k 0 (if_neg h)).trans (Nat.add_zero _)).symm)).val=side
      rw [axis_old pick side k h]
      exact ih i

theorem axis_previous (pick : ℕ → Bool) (side : Bool) (k : ℕ) (i : Fin (count pick side k)) :
    ∃ j, axis pick side (k+1) j=(axis pick side k i).castSucc := by
  by_cases h : pick k=side
  · exact ⟨_,axis_castSucc pick side k h i⟩
  · exact ⟨_,axis_old pick side k h i⟩

theorem axis_onto (pick : ℕ → Bool) (side : Bool) (k : ℕ) (i : Fin k) (hi : pick i.val=side) :
    ∃ j, axis pick side k j=i := by
  induction k with
  | zero => exact Fin.elim0 i
  | succ k ih =>
    revert hi
    refine Fin.lastCases ?_ (fun j hj => ?_) i
    · intro h
      exact ⟨_,axis_last pick side k h⟩
    · obtain ⟨a,ha⟩ := ih j hj
      obtain ⟨b,hb⟩ := axis_previous pick side k a
      exact ⟨b,hb.trans (congrArg Fin.castSucc ha)⟩

theorem count_split (pick : ℕ → Bool) (k : ℕ) : count pick false k+count pick true k=k := by
  induction k with
  | zero => rfl
  | succ k ih => cases h : pick k <;> simp [count,h] <;> omega

/-- Together the two offset orders form a permutation of the physical
bit axes. Each half keeps exactly the positions promised by its mask. -/
def axes (pick : ℕ → Bool) (k : ℕ) : Fin (count pick false k) ⊕ Fin (count pick true k) ≃ Fin k :=
  Equiv.ofBijective (Sum.elim (axis pick false k) (axis pick true k))
    ((Fintype.bijective_iff_surjective_and_card _).2 ⟨fun i => by
      cases h : pick i.val
      · obtain ⟨j,hj⟩ := axis_onto pick false k i h
        exact ⟨.inl j,hj⟩
      · obtain ⟨j,hj⟩ := axis_onto pick true k i h
        exact ⟨.inr j,hj⟩,by simpa using count_split pick k⟩)

def word (pick : ℕ → Bool) (k : ℕ) :
    Bits k ≃ Bits (count pick false k) × Bits (count pick true k) :=
  ((axes pick k).symm.arrowCongr (Equiv.refl F)).trans (Equiv.sumArrowEquivProdArrow ..)

theorem word_base (pick : ℕ → Bool) (k : ℕ) (x : Bits k) (i : Fin (count pick false k)) :
    (word pick k x).1 i=x (axis pick false k i) := by
  change x ((axes pick k).symm.symm (.inl i))=x (axis pick false k i)
  rfl

theorem word_fiber (pick : ℕ → Bool) (k : ℕ) (x : Bits k) (i : Fin (count pick true k)) :
    (word pick k x).2 i=x (axis pick true k i) := by
  change x ((axes pick k).symm.symm (.inr i))=x (axis pick true k i)
  rfl

theorem packed (pick : ℕ → Bool) (k : ℕ) (x : Bits k) :
    (bits k).loc x =
      (offsets pick false k).look ((bits (count pick false k)).loc (word pick k x).1) 0 +
      (offsets pick true k).look ((bits (count pick true k)).loc (word pick k x).2) 0 := by
  rw [bits_loc,←(axes pick k).sum_comp,Fintype.sum_sum_type,
    offset_word,offset_word]
  simp only [word_base,word_fiber]
  rfl

theorem fiber_dot (pick : ℕ → Bool) (k : ℕ) (x y : Bits k) :
    dot (word pick k x).2 (word pick k y).2 = ∑ i, if pick i.val then x i*y i else 0 := by
  unfold dot
  rw [←(axes pick k).sum_comp,Fintype.sum_sum_type]
  simp only [word_fiber]
  change (∑ j, x (axis pick true k j)*y (axis pick true k j)) =
    (∑ j, if pick (axis pick false k j).val then x (axis pick false k j)*y (axis pick false k j) else 0)+
      ∑ j, if pick (axis pick true k j).val then x (axis pick true k j)*y (axis pick true k j) else 0
  simp [axis_selected]

theorem base_eq (pick : ℕ → Bool) (k : ℕ) (x y : Bits k) :
    (word pick k x).1=(word pick k y).1 ↔ ∀ i : Fin k, pick i.val=false → x i=y i := by
  constructor
  · intro h i hi
    obtain ⟨j,rfl⟩ := axis_onto pick false k i hi
    exact congrFun h j
  · intro h
    funext j
    rw [word_base,word_base]
    exact h _ (axis_selected pick false k j)

end
end AdaptiveDFT.BundleBitOrder


