-- Prove2me | solution 1 for ProperEqExtensive.Sec21.uvec_update_self
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:50:59.724627+00:00
-- url     : https://prove2.me/submissions/f9b83430-d8d7-48f9-8b95-b10f2e21b110

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec21

open ProperEqExtensive

theorem uvec_update_self' (Γ : EFG) (i : Fin Γ.n) (x : Γ.Profile) (y : Fin (Γ.T i).m → ℝ) :
    Γ.uvec i (Function.update x i y) = Γ.uvec i x := by
  funext σ
  unfold EFG.uvec
  congr 1
  refine List.map_congr_left fun t _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

end ProperEqExtensive.Sec21

open ProperEqExtensive in
theorem solution (Γ : EFG) (i : Fin Γ.n) (x : Γ.Profile) (y : Fin (Γ.T i).m → ℝ) :
    Γ.uvec i (Function.update x i y) = Γ.uvec i x :=
  ProperEqExtensive.Sec21.uvec_update_self' Γ i x y
