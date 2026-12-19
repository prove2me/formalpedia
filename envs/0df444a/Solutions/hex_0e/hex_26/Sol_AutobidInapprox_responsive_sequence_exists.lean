-- Prove2me | solution 1 for AutobidInapprox.responsive_sequence_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:47:43.895502+00:00
-- url     : https://prove2.me/submissions/55b2d321-1c4b-44ad-8087-06f6ae15e444

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Theorems.hex_b7.hex_aa.Thm_AutobidInapprox_equilibrium_above_safe_exists
import Theorems.hex_f2.hex_b3.Thm_AutobidInapprox_equilibrium_responsive

open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hV : I.Valid) (hNR : I.NoReserve) (T : ℕ) (hT : 1 ≤ T) (α β μ : ℝ)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (hμ0 : 0 < μ) (hμ1 : μ < 1) :
    ∃ (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ), I.IsResponsive T α β μ m x := by
  obtain ⟨m, x, heq, hsafe⟩ := equilibrium_above_safe_exists I hV hNR μ hμ0 hμ1
  exact ⟨fun _ => m, fun _ => x,
    (equilibrium_responsive I hNR m x heq T hT α β μ hα hβ hsafe).1⟩
