-- Prove2me | Definitions.hex_16.hex_95.Def_DSubmissionAdaptiveNativeFreeFrameWalshAxes
-- name    : DSubmissionAdaptiveNativeFreeFrameWalshAxes
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T21:50:53.482275+00:00
-- url     : https://prove2.me/theorems/1695e25f-819f-5d01-b240-6b9a25f31275
-- title:
--   D module Submission.AdaptiveNative.FreeFrameWalshAxes
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_ba.hex_7b.Def_DSubmissionAdaptiveNativeFreeFrameGeneratedEndpoint
import Definitions.hex_21.hex_8c.Def_DSubmissionAdaptiveNativeBundleFiberSemantics

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The actual free Walsh child in the physical column axis order

Each column has two consecutive halves and each half tests the same local
mask. On the free interval the Walsh character uses the prefix; all
remaining coordinates require equality. -/
namespace AdaptiveDFT.FreeFrameWalshAxes
open OAI.PowerSaving OAI.PowerSaving.Binary Finset
open AdaptiveLabelFrames (Bit)
open PairedWalshProduct (Address left right)
open PackedWalshGauge (Half axis reaxis)
noncomputable section

def chosen (m h q i : ℕ) : Bool := decide ((m ≤ i ∧ i < m + h) ∨ i=q)
def localAxis {H f : ℕ} (j : Half H f ⊕ Half H f) : Fin H := (j.elim id id).2

theorem selected_axis {H f : ℕ} (m h q : ℕ) (z : Half H f ⊕ Half H f) :
    LinearBundleRAM.selected (LinearBundleAxesRAM.table H m h q) ((axis H f z).val)=chosen m h q (localAxis z) := by
  have hh (i : Fin H) (k : ℕ) (hk : k<2*H) (he : k%H=i.val) (c : Fin f) :
      LinearBundleRAM.selected (LinearBundleAxesRAM.table H m h q) (c.val*(2*H)+k)=chosen m h q i := by
    simp only [LinearBundleRAM.selected,LinearBundleAxesRAM.table,Tape.len_tab,Nat.mul_add_mod_self_right,
      Nat.mod_eq_of_lt hk,Tape.look_tab,if_pos hk,he,chosen,LinearBundleAxesRAM.flag_on]
  rcases z with ⟨c,i⟩|⟨c,i⟩
  · rw [PackedWalshGauge.axis_left]
    exact hh i i (by have := i.isLt; omega) (Nat.mod_eq_of_lt i.isLt) c
  · rw [PackedWalshGauge.axis_right,add_assoc]
    exact hh i (H+i) (by have := i.isLt; omega) (by simp [Nat.add_mod_left,Nat.mod_eq_of_lt i.isLt]) c

/-- The numeric fiber entry of the actual charged or free mask, in paired
column coordinates. The chart's physical reindexing appears on both words. -/
theorem numeric_entry {H f : ℕ} (m h q : ℕ) (Y X : Address (Half H f)) :
    BundleFiberSemantics.entry (LinearBundleRAM.selected (LinearBundleAxesRAM.table H m h q)) (reaxis H f Y) (reaxis H f X)=
      if ∀ j, chosen m h q (localAxis j)=false → X j=Y j then
        sign (∑ j, if chosen m h q (localAxis j) then Y j*X j else 0) else 0 := by
  classical
  let e := axis H f
  let p := LinearBundleRAM.selected (LinearBundleAxesRAM.table H m h q)
  have hs (j) : p (e j).val=chosen m h q (localAxis j) := selected_axis _ _ _ _
  have hr (Z : Address (Half H f)) (j) : reaxis H f Z (e j)=Z j := by
    change Z (e.symm (e j))=_; rw [Equiv.symm_apply_apply]
  have hf : (∀ i : Fin (2*H*f), p i.val=false → reaxis H f X i=reaxis H f Y i) ↔
      ∀ j, chosen m h q (localAxis j)=false → X j=Y j := by
    rw [←e.forall_congr_right]; simp only [hs,hr]
  unfold BundleFiberSemantics.entry
  by_cases hfix : ∀ j, chosen m h q (localAxis j)=false → X j=Y j
  · rw [if_pos (hf.mpr hfix),if_pos hfix]
    apply congrArg sign
    exact ((e.sum_comp (fun i => if p i.val then reaxis H f Y i*reaxis H f X i else 0)).symm).trans
      (sum_congr rfl fun i _ => by rw [hs,hr,hr])
  · rw [if_neg (hfix ∘ hf.mp),if_neg hfix]

/-- The actual Walsh entry when the extra query slot is absent. -/
theorem free_entry {H f : ℕ} (m h : ℕ) (Y X : Address (Half H f)) :
    BundleFiberSemantics.entry (LinearBundleRAM.selected (LinearBundleAxesRAM.table H m h H)) (reaxis H f Y) (reaxis H f X)=
      if ∀ j, ¬(m ≤ (localAxis j).val ∧ (localAxis j).val < m + h) → X j=Y j then
        sign (∑ j, if m ≤ (localAxis j).val ∧ (localAxis j).val < m + h then Y j*X j else 0) else 0 := by
  rw [numeric_entry]; simp [chosen,ne_of_lt (Fin.isLt _)]

/-- In one physical half, the count bits precede the adapted Walsh prefix,
and the remaining auxiliary bits follow it. -/
structure Word (m h b f : ℕ) where
  counts : Space (Fin f×Fin m)
  front : Space (Fin f×Fin h)
  rest : Space (Fin f×Fin b)

def slots (m h b : ℕ) : Fin m ⊕ (Fin h ⊕ Fin b) ≃ Fin (m+(h+b)) :=
  (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv

namespace Word
variable {m h b f : ℕ}
def half (x : Word m h b f) (i : Half (m+(h+b)) f) : Bit :=
  ((slots m h b).symm i.2).elim (fun j => x.counts (i.1,j))
    (Sum.elim (fun j => x.front (i.1,j)) (fun j => x.rest (i.1,j)))
def pair (x y : Word m h b f) : Address (Half (m+(h+b)) f) := Sum.elim x.half y.half
def same (x y : Word m h b f) := x.counts=y.counts ∧ x.rest=y.rest

instance (x y : Word m h b f) : Decidable (x.same y) := inferInstanceAs (Decidable (_ ∧ _))

def inside (j : Fin (m+(h+b))) := m ≤ j.val ∧ j.val < m+h
instance (j : Fin (m+(h+b))) : Decidable (inside j) := inferInstanceAs (Decidable (_ ∧ _))
theorem left_off (i : Fin m) : ¬inside (slots m h b (.inl i)) := by
  change ¬(m ≤ i.val ∧ _); have := i.isLt; omega
theorem center_on (i : Fin h) : inside (slots m h b (.inr (.inl i))) := by
  change m ≤ m+i.val ∧ m+i.val < m+h; have := i.isLt; omega
theorem right_off (i : Fin b) : ¬inside (slots m h b (.inr (.inr i))) := by
  change ¬(m ≤ m+(h+i.val) ∧ m+(h+i.val) < m+h); omega

theorem fixed (x y : Word m h b f) :
    (∀ i : Half (m+(h+b)) f, ¬inside i.2 → x.half i=y.half i) ↔ x.same y := by
  constructor
  · intro he
    refine ⟨?_,?_⟩
    · funext ⟨c,j⟩
      simpa [half] using he (c,slots m h b (.inl j)) (left_off j)
    · funext ⟨c,j⟩
      simpa [half] using he (c,slots m h b (.inr (.inr j))) (right_off j)
  · intro he ⟨c,j⟩ hj
    obtain ⟨u,rfl⟩ := (slots m h b).surjective j
    rcases u with i|⟨i|i⟩
    · simp [half,he.1]
    · exact (hj (center_on i)).elim
    · simp [half,he.2]

theorem one_dot (y x : Word m h b f) :
    (∑ i : Half (m+(h+b)) f, if inside i.2 then y.half i*x.half i else 0)=dot y.front x.front := by
  unfold dot
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl; intro c _
  rw [←(slots m h b).sum_comp,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [left_off,center_on,right_off,half]

/-- The exact verifier fiber entry on physical words split into their three
fields. It is the ordinary prefix Walsh product and tests equality of all
count and residual bits in their respective original halves. -/
theorem entry (yp yd xp xd : Word m h b f) :
    let H := m+(h+b)
    BundleFiberSemantics.entry (LinearBundleRAM.selected (LinearBundleAxesRAM.table H m h H))
      (reaxis H f (yp.pair yd)) (reaxis H f (xp.pair xd)) =
    if xp.same yp ∧ xd.same yd then sign (dot yp.front xp.front+dot yd.front xd.front) else 0 := by
  intro H
  rw [free_entry]
  let X := xp.pair xd
  let Y := yp.pair yd
  have hfix : (∀ j : Half H f ⊕ Half H f, ¬inside (localAxis j) → X j=Y j) ↔ xp.same yp ∧ xd.same yd := by
    simp only [Sum.forall,localAxis,Sum.elim_inl,Sum.elim_inr,id_eq,X,Y,pair]
    exact and_congr (fixed xp yp) (fixed xd yd)
  have hd : (∑ j : Half H f ⊕ Half H f, if inside (localAxis j) then Y j*X j else 0)=dot yp.front xp.front+dot yd.front xd.front := by
    rw [Fintype.sum_sum_type]
    exact congrArg₂ (·+·) (one_dot yp xp) (one_dot yd xd)
  change (if ∀ j, ¬inside (localAxis j) → X j=Y j then sign (∑ j, if inside (localAxis j) then Y j*X j else 0) else 0)=_
  by_cases he : xp.same yp ∧ xd.same yd
  · rw [if_pos (hfix.mpr he),if_pos he]; exact congrArg sign hd
  · rw [if_neg (he ∘ hfix.mp),if_neg he]

end Word
end
end AdaptiveDFT.FreeFrameWalshAxes


