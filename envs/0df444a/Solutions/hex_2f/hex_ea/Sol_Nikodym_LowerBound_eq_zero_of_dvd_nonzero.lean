-- Prove2me | solution 1 for Nikodym.LowerBound.eq_zero_of_dvd_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:47:55.214223+00:00
-- url     : https://prove2.me/submissions/b7863104-e408-434a-8191-2e6b5d2ec412

import Definitions.hex_38.hex_68.Def_Nikodym_LowerBound_Lines_Jets
import Definitions.hex_84.hex_7a.Def_Nikodym_LowerBound_Lines_Vanishing
import Theorems.hex_40.hex_0b.Thm_Nikodym_LowerBound_eq_zero_of_dvd_pow_sub_C

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
namespace Nikodym.LowerBound
theorem _root_.solution {f : Polynomial K} (r : ℕ)
    (hdeg : f.natDegree < r * (Fintype.card F - 1))
    (hdvd : ∀ a : F, a ≠ 0 → (Polynomial.X - Polynomial.C (algebraMap F K a)) ^ r ∣ f) :
    f = 0 := by
  classical
  let s := Finset.univ.erase (0 : F)
  have hcard : s.card = Fintype.card F - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  refine eq_zero_of_dvd_pow_sub_C s (algebraMap F K) ?_ r ?_ ?_
  · exact Set.injOn_of_injective (algebraMap F K).injective
  · rwa [hcard]
  · intro a ha
    exact hdvd a (Finset.ne_of_mem_erase ha)
end Nikodym.LowerBound
