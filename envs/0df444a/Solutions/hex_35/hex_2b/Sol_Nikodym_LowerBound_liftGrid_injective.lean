-- Prove2me | solution 1 for Nikodym.LowerBound.liftGrid_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:48.794135+00:00
-- url     : https://prove2.me/submissions/c565c333-583a-4e98-8398-40ce8a89fa89

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
omit [Fintype F]
variable (K)
namespace Nikodym.LowerBound
theorem _root_.solution :
    Function.Injective (fun x : Fin d → F ↦ fun i ↦ algebraMap F K (x i)) := fun _ _ h ↦
  funext fun i ↦ (algebraMap F K).injective (congr_fun h i)
end Nikodym.LowerBound
