-- Prove2me | solution 1 for Kyprianou.Ch05.bivariateKilledMarkedEventAtClockV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:39:58.582447+00:00
-- url     : https://prove2.me/submissions/e98746b6-847b-4f9a-9300-20bc9d0543d0

import Theorems.hex_d4.hex_b6.Thm_Kyprianou_Ch05_killedMarkedEventAtClockV1
import Mathlib.Data.ENNReal.Basic
import Mathlib.Topology.Order.LeftRightLim
open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch05
open scoped NNReal ENNReal Classical
set_option autoImplicit false

theorem solution
    {Ω : Type} (X Y Xleft Yleft : NNReal → Ω → ℝ)
    (death : Ω → WithTop NNReal) (x : ℝ) (hx : 0 < x) (w : Ω)
    (T S B A : Set ℝ) (hBp : B ⊆ Icc (0 : ℝ) x) (hAp : A ⊆ Ioi (0 : ℝ))
    (hz : Y 0 w = 0) (u : ENNReal)
    (hclock : (strictUpcrossing Y death x w : ENNReal) =
      if u < (death w : ENNReal) then u else ⊤)
    (hleftX : ∀ t : NNReal, 0 < t → Xleft t w = Function.leftLim (fun s => X s w) t)
    (hleftY : ∀ t : NNReal, 0 < t → Yleft t w = Function.leftLim (fun s => Y s w) t) :
    let t := passageFiniteTime Y death x w
    (PassageFinite Y death x w ∧ X t w-Xleft t w ∈ T ∧ Xleft t w ∈ S ∧
      x-Yleft t w ∈ B ∧ Y t w-x ∈ A) ↔
      ((0 < u.toNNReal ∧ Y u.toNNReal w > x ∧
        Function.leftLim (fun s => Y s w) u.toNNReal ∈ Icc (0 : ℝ) x ∧
        Y u.toNNReal w-x ∈ A ∧ x-Function.leftLim (fun s => Y s w) u.toNNReal ∈ B ∧
        X u.toNNReal w-Function.leftLim (fun s => X s w) u.toNNReal ∈ T ∧
        Function.leftLim (fun s => X s w) u.toNNReal ∈ S) ∧ u < (death w : ENNReal)) := by
  dsimp only
  by_cases hd : u < (death w : ENNReal)
  · have hf : u ≠ ⊤ := ne_of_lt (hd.trans_le le_top)
    have hk : (strictUpcrossing Y death x w : ENNReal) = u := by rwa [if_pos hd] at hclock
    have hfin : PassageFinite Y death x w := by
      unfold PassageFinite
      intro h
      exact hf (hk.symm.trans h)
    have ht : passageFiniteTime Y death x w = u.toNNReal :=
      congrArg ENNReal.toNNReal hk
    simp only [hfin,true_and,ht,hd,and_true]
    constructor
    · rintro ⟨hT,hS,hB,hA⟩
      have ho := hAp hA
      have hp : 0 < u.toNNReal := by
        by_contra! hn
        have he : u.toNNReal = 0 := le_antisymm hn bot_le
        rw [he,hz] at ho
        exact (not_lt_of_ge (sub_nonpos.mpr hx.le)) ho
      rw [hleftX _ hp] at hT hS
      rw [hleftY _ hp] at hB
      have hb := hBp hB
      exact ⟨hp,by linarith [show 0 < Y u.toNNReal w-x from ho],
        ⟨by linarith [hb.2],by linarith [hb.1]⟩,hA,hB,hT,hS⟩
    · rintro ⟨hp,_,_,hA,hB,hT,hS⟩
      rw [hleftX _ hp,hleftY _ hp]
      exact ⟨hT,hS,hB,hA⟩
  · have hk : (strictUpcrossing Y death x w : ENNReal) = ⊤ := by rwa [if_neg hd] at hclock
    have hn : ¬ PassageFinite Y death x w := fun h => h hk
    simp [hn,hd]
