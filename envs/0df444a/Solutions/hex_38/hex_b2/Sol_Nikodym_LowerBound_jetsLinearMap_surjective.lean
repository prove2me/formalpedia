-- Prove2me | solution 1 for Nikodym.LowerBound.jetsLinearMap_surjective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:57:15.558677+00:00
-- url     : https://prove2.me/submissions/3004399d-8a20-4bad-b715-11fccc7ef216

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
import Theorems.hex_7b.hex_ca.Thm_Nikodym_LowerBound_exists_jets_eq

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {ι : Type*} (I : Ideal (MvPolynomial (Fin d) K)) (x : ι → Fin d → K) (r : ℕ)
variable {x}
namespace Nikodym.LowerBound
theorem _root_.solution [Finite ι] (hx : Function.Injective x) :
    Function.Surjective (jetsLinearMap I x r) := by
  intro w
  obtain ⟨f, hf⟩ := exists_jets_eq I hx r w
  exact ⟨f, funext hf⟩
end Nikodym.LowerBound
