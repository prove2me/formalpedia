-- Prove2me | solution 2 for Nikodym.LowerBound.liftGrid_injective
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T16:10:38.622522+00:00
-- url     : https://prove2.me/submissions/3212633b-c625-4279-a154-560ba2fda654

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
omit [Fintype F]
variable (K)

theorem solution :
    Function.Injective (fun x : Fin d → F ↦ fun i ↦ algebraMap F K (x i)) := by
  intro x y h
  funext i
  exact (algebraMap F K).injective (congrFun h i)

