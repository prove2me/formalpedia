-- Prove2me | solution 1 for Nikodym.LowerBound.quotDim_sup_span_singleton_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:39:20.261134+00:00
-- url     : https://prove2.me/submissions/c1bdc308-9db1-4777-bdd5-9faee8259c70

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Theorems.hex_1a.hex_7e.Thm_Nikodym_LowerBound_quotDim_idealOfVars
import Theorems.hex_3e.hex_51.Thm_Nikodym_LowerBound_sup_span_range_ne_top
import Theorems.hex_d0.hex_06.Thm_Nikodym_LowerBound_exists_minimalPrimes_le
import Theorems.hex_02.hex_5a.Thm_Nikodym_LowerBound_idealOfVars_isMaximal
import Theorems.hex_dc.hex_b8.Thm_Nikodym_LowerBound_quotDim_anti
import Theorems.hex_cd.hex_30.Thm_Nikodym_LowerBound_quotDim_le_of_forall_isPrime
import Theorems.hex_6d.hex_dd.Thm_Nikodym_LowerBound_quotDim_lt_of_lt


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {J : Ideal (MvPolynomial (Fin n) K)} (hJ : J ≠ ⊤)
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) (hpos : 1 ≤ quotDim J)
    {y : MvPolynomial (Fin n) K} (hy1 : y.IsHomogeneous 1)
    (hy : ∀ p ∈ J.minimalPrimes, p ≠ idealOfVars (Fin n) K → y ∉ p) :
    quotDim (J ⊔ Ideal.span {y}) < quotDim J := by
  have hJ' : J ⊔ Ideal.span {y} ≠ ⊤ := by
    have h := sup_span_range_ne_top hJ hJh (y := fun _ : Fin 1 ↦ y) (fun _ ↦ hy1)
    rwa [Set.range_const] at h
  have hle : quotDim (J ⊔ Ideal.span {y}) ≤ quotDim J - 1 := by
    refine quotDim_le_of_forall_isPrime (fun q hq hJq ↦ ?_) hJ'
    haveI := hq
    obtain ⟨p, hp, hpq⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hJq)
    haveI := hp.1.1
    by_cases hpm : p = idealOfVars (Fin n) K
    · have hqm : q = idealOfVars (Fin n) K :=
        (idealOfVars_isMaximal.eq_of_le hq.ne_top (hpm ▸ hpq)).symm
      rw [hqm, quotDim_idealOfVars]
      exact Nat.zero_le _
    · have hyq : y ∈ q := hJq (Ideal.mem_sup_right (Ideal.mem_span_singleton_self y))
      have hlt : p < q := lt_of_le_of_ne hpq fun h ↦ hy p hp hpm (h ▸ hyq)
      have h1 := quotDim_lt_of_lt hlt
      have h2 := quotDim_anti hp.1.2 hp.1.1.ne_top
      omega
  omega
end Nikodym.LowerBound
