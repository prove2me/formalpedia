-- Prove2me | solution 1 for ProperEqExtensive.Sec21.U_uvec_continuous
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:55:33.616502+00:00
-- url     : https://prove2.me/submissions/0d6ba414-72f9-41a6-bdf9-f5eebb0e17b9

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

namespace ProperEqExtensive.Sec21

open ProperEqExtensive

theorem U_uvec_continuous' (Γ : EFG) (i : Fin Γ.n) :
    Continuous (fun x : Γ.Profile => Γ.U i x) ∧ Continuous (fun x : Γ.Profile => Γ.uvec i x) := by
  constructor
  · unfold EFG.U
    exact continuous_list_sum _ fun t _ => by fun_prop
  · refine continuous_pi fun σ => ?_
    unfold EFG.uvec
    exact continuous_list_sum _ fun t _ => by fun_prop

end ProperEqExtensive.Sec21

open ProperEqExtensive in
theorem solution (Γ : EFG) (i : Fin Γ.n) :
    Continuous (fun x : Γ.Profile => Γ.U i x) ∧ Continuous (fun x : Γ.Profile => Γ.uvec i x) :=
  ProperEqExtensive.Sec21.U_uvec_continuous' Γ i
