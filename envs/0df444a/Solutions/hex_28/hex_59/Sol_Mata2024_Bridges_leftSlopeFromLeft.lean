-- Prove2me | solution 1 for Mata2024.Bridges.leftSlopeFromLeft
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:08:20.802595+00:00
-- url     : https://prove2.me/submissions/dcaa2788-9588-43de-ba1d-e2cd54bda557

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_8a.hex_3f.Thm_Mata2024_Bridges_concaveRightSlopes
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution (w : ℝ→ℝ) (C : ℝ)
    (hW : ContinuousOn w (Ici 0)) (hC : ConcaveOn ℝ (Ici 0) w)
    (hB : ∀ x ≥ 0, ∀ y ≥ x, 0≤w y-w x ∧ w y-w x≤C*(y-x))
    (x : ℝ) (hx : 0<x) :
    Tendsto (fun y => rightSlope w (max 0 y)) (𝓝[<] x) (𝓝 (leftSlope w x)) ∧
      leftSlope w x ∈ Icc 0 C := by
  obtain ⟨_,hRange,hChord,_⟩ := Mata2024.Bridges.concaveRightSlopes w C hC hB
  let R (y : ℝ) := rightSlope w (max 0 y)
  have hA : Antitone R := by
    intro a b hab
    rcases (max_le_max_left 0 hab).eq_or_lt with he|hl
    · simp [R,he]
    · exact (hChord _ (le_max_left 0 a) _ hl).1.trans (hChord _ (le_max_left 0 a) _ hl).2
  have hBr : BddBelow (R '' Iio x) := ⟨0, by
    rintro z ⟨y,hy,rfl⟩
    exact (hRange _ (le_max_left 0 y)).1⟩
  let L : ℝ := sInf (R '' Iio x)
  have hR : Tendsto R (𝓝[<] x) (𝓝 L) := (hA.antitoneOn (s := Iio x)).tendsto_nhdsLT hBr
  have hL : L ∈ Icc 0 C := isClosed_Icc.mem_of_tendsto hR
    (Eventually.of_forall (fun y => hRange _ (le_max_left 0 y)))
  have hLower (z : ℝ) (hz : 0 ≤ z) (hzx : z<x) :
      L ≤ (w x-w z)/(x-z) := by
    have hu : Tendsto w (𝓝[<] x) (𝓝 (w x)) := by
      apply (hW x hx.le).mono_left
      apply le_inf nhdsWithin_le_nhds
      apply le_principal_iff.mpr
      exact nhdsWithin_le_nhds (Ici_mem_nhds hx)
    have hT := (hu.sub_const (w z)).div
      ((show Tendsto (fun y : ℝ => y) (𝓝[<] x) (𝓝 x) from nhdsWithin_le_nhds).sub_const z)
      (sub_ne_zero.mpr hzx.ne')
    apply ge_of_tendsto hT
    filter_upwards [self_mem_nhdsWithin (a := x) (s := Iio x),
      nhdsWithin_le_nhds (Ioi_mem_nhds hzx)] with y hy hyz
    have hyz : z<y := hyz
    have hy0 := hz.trans hyz.le
    have H := csInf_le hBr (show R y ∈ R '' Iio x from ⟨y,hy,rfl⟩)
    rw [show R y = rightSlope w y by simp [R,max_eq_right hy0]] at H
    exact H.trans (hChord z hz y hyz).1
  have hS : Tendsto (fun h : ℝ => x-h) (𝓝[>]0) (𝓝[<] x) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hcont :
          Continuous (fun h : ℝ => x-h) := continuous_const.sub continuous_id
      exact (show Tendsto (fun h : ℝ => x-h) (𝓝 0) (𝓝 x) from by simpa only [sub_zero] using hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with h hh
      exact sub_lt_self x (mem_Ioi.mp hh)
  have he : ∀ᶠ h : ℝ in 𝓝[>]0,
      L ≤ (w x-w (x-h))/h ∧ (w x-w (x-h))/h ≤ R (x-h) := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
      nhdsWithin_le_nhds (Iio_mem_nhds hx)] with h hp hs
    have hp : 0<h := hp
    have hs : h<x := hs
    have hz := sub_nonneg.mpr hs.le
    have hzx := sub_lt_self x hp
    have H := hLower (x-h) hz hzx
    have H' := (hChord (x-h) hz x hzx).2
    rw [sub_sub_cancel] at H H'
    exact ⟨H,by simpa only [R,max_eq_right hz] using H'⟩
  have hQ : Tendsto (fun h => (w x-w (x-h))/h) (𝓝[>]0) (𝓝 L) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hR.comp hS)
      (he.mono (fun _ H => H.1)) (he.mono (fun _ H => H.2))
  have hEq : leftSlope w x = L := hQ.limUnder_eq
  exact ⟨hEq ▸ hR,hEq ▸ hL⟩
