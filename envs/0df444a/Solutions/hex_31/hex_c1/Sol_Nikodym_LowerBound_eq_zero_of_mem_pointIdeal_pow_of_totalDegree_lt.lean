-- Prove2me | solution 1 for Nikodym.LowerBound.eq_zero_of_mem_pointIdeal_pow_of_totalDegree_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:24:13.727909+00:00
-- url     : https://prove2.me/submissions/d8874c52-8d80-4e56-bb41-b340f52aed87

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
import Theorems.hex_5e.hex_05.Thm_P2M_Nikodym_LowerBound_totalDegree_aeval_le_of_totalDegree_le_one__dc6572bcea49
import Theorems.hex_06.hex_ff.Thm_Nikodym_LowerBound_LineIn_le


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {k : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {a : Fin k → K} {m : ℕ}
    {g : MvPolynomial (Fin k) K} (hg : g ∈ pointIdeal a ^ m) (hdeg : g.totalDegree < m) :
    g = 0 := by
  rw [pointIdeal_pow_eq_map, Ideal.mem_map_iff_of_surjective
    (translate a : MvPolynomial (Fin k) K →+* MvPolynomial (Fin k) K) (translate a).surjective]
    at hg
  obtain ⟨g', hg', rfl⟩ := hg
  have hle : g'.totalDegree ≤ (translate a g').totalDegree := by
    have h := totalDegree_aeval_le_of_totalDegree_le_one' (f := fun i ↦ X i + C (a i))
      (fun i ↦ (totalDegree_add _ _).trans
        (max_le (totalDegree_X i).le (by rw [totalDegree_C]; exact Nat.zero_le _)))
      (translate a g')
    rwa [← translate_symm_apply, AlgEquiv.symm_apply_apply] at h
  rw [mem_pow_idealOfVars_iff] at hg'
  have h0 : g' = 0 := by
    by_contra hne
    obtain ⟨α, hα⟩ := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hne)
    have h1 := hg' α hα
    have h2 : α.degree ≤ g'.totalDegree := le_totalDegree hα
    rw [RingHom.coe_coe] at hdeg
    omega
  rw [RingHom.coe_coe, h0, map_zero]
end Nikodym.LowerBound
