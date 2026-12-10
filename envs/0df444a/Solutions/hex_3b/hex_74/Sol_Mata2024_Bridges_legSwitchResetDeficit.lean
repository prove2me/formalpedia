-- Prove2me | solution 1 for Mata2024.Bridges.legSwitchResetDeficit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T18:42:11.549835+00:00
-- url     : https://prove2.me/submissions/b9079338-0dbf-4300-a36b-f29875162e66

import Definitions.hex_a4.hex_a3.Def_LeanLevy_Processes_Cadlag
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal Topology
set_option autoImplicit false

theorem solution (Y : ℝ≥0 → ℝ) (hy : IsCadlag Y) (h : ℝ≥0) (hh : 0 < h)
    (L R : StieltjesFunction ℝ) (z m C : ℝ) (hC : 0 ≤ C)
    (hY : ∀ s ≤ h, |Y s| ≤ C)
    (hU : ∀ s < h, 0 ≤ z+Y s-L (s:ℝ)+R (s:ℝ)) :
    let x := z+Y h+m-leftLim L (h:ℝ)+leftLim R (h:ℝ)
    max 0 (-x) ≤ 2*C+|m| := by
  dsimp only
  obtain ⟨y,hy⟩ := (hy h).2
  haveI : NeBot (𝓝[<] h) := nhdsWithin_Iio_neBot' ⟨0,hh⟩ le_rfl
  have hPos : ∀ᶠ u in 𝓝[<] h, u < h := self_mem_nhdsWithin
  have hya : |y| ≤ C := by
    refine isClosed_Iic.mem_of_tendsto hy.abs ?_
    exact hPos.mono (fun u hu => hY u hu.le)
  have hc : Tendsto (fun u : ℝ≥0 => (u:ℝ)) (𝓝[<] h) (𝓝[<] (h:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    exact ⟨NNReal.continuous_coe.continuousWithinAt.tendsto,
      hPos.mono (fun _ hu => by exact_mod_cast hu)⟩
  have hL := (L.mono.tendsto_leftLim (h:ℝ)).comp hc
  have hR := (R.mono.tendsto_leftLim (h:ℝ)).comp hc
  have hf : Tendsto (fun s : ℝ≥0 => z+Y s-L (s:ℝ)+R (s:ℝ)) (𝓝[<] h)
      (𝓝 (z+y-leftLim L (h:ℝ)+leftLim R (h:ℝ))) :=
    ((tendsto_const_nhds.add hy).sub hL).add hR
  have hlo : 0 ≤ z+y-leftLim L (h:ℝ)+leftLim R (h:ℝ) :=
    isClosed_Ici.mem_of_tendsto hf (hPos.mono fun s hs => hU s hs)
  apply max_le (by positivity)
  have hb₀ : -C ≤ Y h := (neg_le_abs _).trans (hY h le_rfl) |> fun H => by linarith
  have hb₁ : y ≤ C := (le_abs_self y).trans hya
  linarith [neg_abs_le m]
