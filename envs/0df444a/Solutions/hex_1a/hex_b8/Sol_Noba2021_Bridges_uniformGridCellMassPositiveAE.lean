-- Prove2me | solution 1 for Noba2021.Bridges.uniformGridCellMassPositiveAE
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T20:08:03.403177+00:00
-- url     : https://prove2.me/submissions/385d3385-59a0-4324-a9bc-ae66b14b812a

import Theorems.hex_b9.hex_ba.Thm_Noba2021_Bridges_uniformTimeGridCell
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ) (T : ℝ) (hT : 0 < T) :
    let δ (n : ℕ) := T/((n:ℝ)+1)
    let k (n : ℕ) (s : ℝ) := ⌈s/δ n⌉₊ - 1
    ∀ᵐ s ∂μ.restrict (Ioc 0 T), ∀ n,
      0 < μ (Ioc ((k n s:ℝ)*δ n) (((k n s:ℝ)+1)*δ n)) := by
  let δ (n : ℕ) := T/((n:ℝ)+1)
  let k (n : ℕ) (s : ℝ) := ⌈s/δ n⌉₊ - 1
  let A (n i : ℕ) := Ioc ((i:ℝ)*δ n) (((i:ℝ)+1)*δ n)
  change ∀ᵐ s ∂μ.restrict (Ioc 0 T), ∀ n, 0<μ (A n (k n s))
  have h (n i : ℕ) : ∀ᵐ s ∂μ, s∈A n i → 0<μ (A n i) := by
    by_cases hz : μ (A n i)=0
    · have he : ∀ᵐ s ∂μ, s∉A n i := ae_iff.mpr (by simpa using hz)
      exact he.mono (fun s hs hmem => (hs hmem).elim)
    · exact Eventually.of_forall (fun _ _ => bot_lt_iff_ne_bot.mpr hz)
  have he : ∀ᵐ s ∂μ, ∀ n i, s∈A n i → 0<μ (A n i) :=
    ae_all_iff.mpr (fun n => ae_all_iff.mpr (h n))
  filter_upwards [ae_mono Measure.restrict_le_self he,ae_restrict_mem (μ:=μ) measurableSet_Ioc] with s hg hs
  intro n
  exact hg n (k n s) (Noba2021.Bridges.uniformTimeGridCell T s hT hs n).2.1
