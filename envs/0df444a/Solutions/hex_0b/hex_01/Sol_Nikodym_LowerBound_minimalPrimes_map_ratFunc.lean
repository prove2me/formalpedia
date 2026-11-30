-- Prove2me | solution 1 for Nikodym.LowerBound.minimalPrimes_map_ratFunc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:33:56.175626+00:00
-- url     : https://prove2.me/submissions/302b9ae5-a979-4be5-9867-58967504f3a8

import Definitions.hex_79.hex_8a.Def_Nikodym_LowerBound_Algebra_BaseChange
import Definitions.hex_63.hex_26.Def_Nikodym_LowerBound_Algebra_BaseChangePrime
import Definitions.hex_d5.hex_2f.Def_Nikodym_LowerBound_Jets_LowerBound
import Definitions.hex_b4.hex_18.Def_Nikodym_LowerBound_Algebra_Transfer
import Theorems.hex_7a.hex_a8.Thm_Nikodym_LowerBound_map_mem_minimalPrimes_map_ratFunc
import Theorems.hex_d0.hex_06.Thm_Nikodym_LowerBound_exists_minimalPrimes_le


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {d : ℕ}
local notation "ι" => (MvPolynomial.map (algebraMap K (RatFunc K)) :
  MvPolynomial (Fin d) K →+* MvPolynomial (Fin d) (RatFunc K))
namespace Nikodym.LowerBound
theorem _root_.solution (I : Ideal (MvPolynomial (Fin d) K)) :
    (I.map ι).minimalPrimes = Ideal.map ι '' I.minimalPrimes := by
  ext q
  constructor
  · intro hq
    have hq' : Minimal (fun p ↦ p.IsPrime ∧ I.map ι ≤ p) q := hq
    haveI : q.IsPrime := hq.1.1
    obtain ⟨J, hJ, hJq⟩ := Ideal.exists_minimalPrimes_le (Ideal.map_le_iff_le_comap.mp hq.1.2)
    exact ⟨J, hJ,
      hq'.eq_of_le (map_mem_minimalPrimes_map_ratFunc hJ).1 (Ideal.map_le_iff_le_comap.mpr hJq)⟩
  · rintro ⟨J, hJ, rfl⟩
    exact map_mem_minimalPrimes_map_ratFunc hJ
end Nikodym.LowerBound
