-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.atomRatioEventuallyBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T00:40:40.779524+00:00
-- url     : https://prove2.me/submissions/f4be261b-d7b2-4cec-9112-074daf86bbc2

import Theorems.hex_8a.hex_b2.Thm_Kyprianou_Ch05_WorkerF_atomWindowRatioBounds
import Theorems.hex_43.hex_33.Thm_Kyprianou_Ch05_WorkerF_atomForwardWindow
import Theorems.hex_1b.hex_e8.Thm_Kyprianou_Ch05_WorkerF_atomBackwardWindow
open MeasureTheory Filter Set
open scoped Topology
open Kyprianou.Ch05.WorkerF
set_option autoImplicit false

/-- Small positive windows bound the normalized creeping probability eventually in the width and level, using supermultiplicativity and the occupation identity. -/
theorem solution (p H : ℝ → ℝ) (d : ℝ)
    (hH : ∀ x, 0 ≤ x → 0 < H x)
    (hn : ∀ t, 0 < t → 0 ≤ p t)
    (hs : ∀ x y, 0 < x → 0 < y → p x*p y ≤ p (x+y))
    (hp : Tendsto p (nhdsWithin 0 (Ioi 0)) (nhds 1))
    (hi : ∀ x y, 0 < x → x < y → IntegrableOn p (Ioo x y))
    (hw : ∀ x y, 0 < x → x < y →
      (∫ t in Ioo x y, p t) = d*(H x-H y)) :
    ∀ᶠ c in nhdsWithin (1 : ℝ) (Iio 1),
      ∀ᶠ h in nhdsWithin (0 : ℝ) (Ioi 0), ∀ᶠ x in atTop,
        c*d*(H (x-h)/H x-1)/h ≤ p x/H x ∧
        p x/H x ≤ d*(1-H (x+h)/H x)/(h*c) := by
  let lc := nhdsWithin (1 : ℝ) (Iio 1)
  let lh := nhdsWithin (0 : ℝ) (Ioi 0)
  have hc : ∀ᶠ c in lc, 0 < c ∧ c < 1 :=
    Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [hc] with c hc'
  have hnear : ∀ᶠ t in lh, c < p t := hp.eventually_const_lt hc'.2
  obtain ⟨δ,hδ,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hnear
  filter_upwards [Ioo_mem_nhdsGT hδ] with h hm
  have hs' : ∀ t ∈ Ioo (0 : ℝ) h, c ≤ p t := by
    intro t ht
    exact (hsub ⟨ht.1,ht.2.trans hm.2⟩).le
  filter_upwards [eventually_gt_atTop h] with x hx
  have hx0 : 0 < x := hm.1.trans hx
  have hxh : x < x+h := by linarith [hm.1]
  have hxx : 0 < x-h := sub_pos.mpr hx
  have hxx' : x-h < x := by linarith [hm.1]
  have hf := atomForwardWindow p x h c hx0 hm.1 (hn x hx0) hs hs'
    (hi x (x+h) hx0 hxh)
  have hb := atomBackwardWindow p x h c hx hm.1 hn hs hs'
    (hi (x-h) x hxx hxx')
  rw [hw x (x+h) hx0 hxh] at hf
  rw [hw (x-h) x hxx hxx'] at hb
  exact atomWindowRatioBounds p H d c h x hm.1 hc'.1 (hH x hx0.le) hf
    (by simpa only [mul_assoc] using hb)
