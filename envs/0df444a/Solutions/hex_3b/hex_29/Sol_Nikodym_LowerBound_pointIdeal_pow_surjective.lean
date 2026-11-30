-- Prove2me | solution 1 for Nikodym.LowerBound.pointIdeal_pow_surjective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:18:04.55115+00:00
-- url     : https://prove2.me/submissions/0a776902-4da6-44d0-b18e-d921ad64a6a6

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
import Theorems.hex_c2.hex_2d.Thm_Nikodym_LowerBound_exists_pointIdeal_pow_eq

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {ι : Type*} [Finite ι] {x : ι → Fin d → K}
namespace Nikodym.LowerBound
theorem _root_.solution (hx : Function.Injective x) (r : ℕ) :
    Function.Surjective (RingHom.pi fun i ↦ Ideal.Quotient.mk (pointIdeal (x i) ^ r)) := by
  intro w
  obtain ⟨f, hf⟩ := exists_pointIdeal_pow_eq hx r w
  exact ⟨f, funext hf⟩
end Nikodym.LowerBound
