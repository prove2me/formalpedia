-- Prove2me | solution 1 for ConstructiveBundling.corollary_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:58:55.855226+00:00
-- url     : https://prove2.me/submissions/ba61331c-ac6f-4a79-9a01-e1ce1c03ed2f

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model
import Definitions.hex_97.hex_7f.Def_ConstructiveBundling_Assumptions
import Definitions.hex_c8.hex_a1.Def_ConstructiveBundling_Dominance

open ConstructiveBundling

private lemma emptyZero {n : ℕ} {tlo thi : ℝ} {f : ℝ → ℝ} {v : Bundle n → ℝ → ℝ}
    (hv : IsValuation tlo thi v) {t : ℝ} (ht : t ∈ typeSpace tlo thi) :
    virtualValue tlo thi f v ∅ t = 0 := by
  have he : Set.EqOn (v ∅) (fun _ => (0 : ℝ)) (typeSpace tlo thi) := hv.1
  simp [virtualValue, hv.1 t ht, derivWithin_congr he (he ht)]

theorem solution {n : ℕ} (tlo thi : ℝ) (f : ℝ → ℝ) (v : Bundle n → ℝ → ℝ) (hS : Standing tlo thi f v) (hA2 : Assumption2 tlo thi f v) :
    ∃ b : Bundle n, StrictBestResponse tlo thi f v b := by
  have ht : tlo ∈ typeSpace tlo thi := Set.left_mem_Icc.mpr hS.1.1.le
  refine ⟨∅, tlo, ht, fun b hb => ?_⟩
  rw [emptyZero hS.2.1 ht]
  exact hS.2.2.2 b hb
