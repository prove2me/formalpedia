-- Prove2me | solution 1 for EnvyFreeCakeCore.eps_envy_free_implies_proportional
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T09:08:54.769746+00:00
-- url     : https://prove2.me/submissions/23e7e6a7-ddef-4804-87f3-fae51c8911f3

import Definitions.hex_22.hex_87.Def_EnvyFreeCakeCore_86AS8D
import Theorems.hex_4d.hex_3b.Thm_EnvyFreeCakeCore_sumFin_const
import Theorems.hex_41.hex_3f.Thm_EnvyFreeCakeCore_sumFin_le_sumFin

open EnvyFreeCakeCore

theorem solution {n : Nat} (v : Fin n → Int) (i : Fin n) (eps : Int)
    (hef : ∀ j : Fin n, v j ≤ v i + eps) :
    sumFin v ≤ (n : Int) * (v i + eps) := by
  have h1 : sumFin v ≤ sumFin (fun _ : Fin n => v i + eps) := sumFin_le_sumFin v _ hef
  rw [sumFin_const] at h1
  exact h1
