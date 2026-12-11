-- Prove2me | solution 1 for HooftMonopole.hedgehog_emField_dirac
-- status  : ACCEPTED   (prove)
-- author  : @steinfurt
-- created : 2026-12-11T19:49:11.122622+00:00
-- url     : https://prove2.me/submissions/69318f80-72d1-4457-b16e-25c26284ae33

import Mathlib
import Definitions.hex_7c.hex_b8.Def_HooftMonopole_Defs
import Definitions.hex_00.hex_6d.Def_HooftMonopole_Radial
import Theorems.hex_ee.hex_b6.Thm_HooftMonopole_profiles_differentiable
import Theorems.hex_f6.hex_88.Thm_HooftMonopole_hedgehog_emField_dirac_diff

open MeasureTheory Filter Topology Real

theorem solution (e : ℝ) (he : 0 < e) (q w : ℝ → ℝ) (x : HooftMonopole.Space) (hx : x ≠ 0)
    (hQ : ContDiff ℝ (⊤ : ℕ∞) (HooftMonopole.hedgehogHiggs q))
    (hW : ∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (HooftMonopole.hedgehogGauge w i))
    (hq : 0 < q ‖x‖) (i j : Fin 3) :
    HooftMonopole.emField e (HooftMonopole.hedgehogHiggs q)
        (HooftMonopole.hedgehogGauge w) i j x =
      -(1 / (e * ‖x‖ ^ 3)) * ∑ a, HooftMonopole.levi i j a * x a := by
  obtain ⟨hqd, hwd⟩ := HooftMonopole.profiles_differentiable q w x hx hq hQ hW
  exact HooftMonopole.hedgehog_emField_dirac_diff e he q w x hx hqd hwd hq i j
