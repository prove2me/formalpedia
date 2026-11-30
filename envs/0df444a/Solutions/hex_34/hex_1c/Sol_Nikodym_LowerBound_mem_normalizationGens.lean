-- Prove2me | solution 1 for Nikodym.LowerBound.mem_normalizationGens
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:53:15.996162+00:00
-- url     : https://prove2.me/submissions/df2fc9cc-2d1e-4e23-b572-dc452f28bf03

import Definitions.hex_29.hex_9d.Def_Nikodym_LowerBound_Algebra_HypersurfaceDegree
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_e3.hex_ae.Def_Nikodym_LowerBound_Algebra_PolyAsymptotics
import Definitions.hex_43.hex_a7.Def_Nikodym_LowerBound_Algebra_ComponentDegree
import Theorems.hex_26.hex_5a.Thm_Nikodym_LowerBound_mem_exponentsLE


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module Filter
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {N : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {J : Ideal (MvPolynomial (Fin N) K)} {s : ℕ}
    {y : Fin s → MvPolynomial (Fin N) K} {r t : ℕ} {α : Fin s →₀ ℕ} {β : Fin N →₀ ℕ}
    (hβ : β.degree < r) (hαβ : α.degree + β.degree = t) :
    Ideal.Quotient.mk J (aeval y (monomial α (1 : K)) * monomial β 1) ∈
      normalizationGens J y r t := by
  classical
  rw [normalizationGens, Finset.mem_biUnion]
  refine ⟨β, Finset.mem_filter.mpr ⟨mem_exponentsLE.mpr (by omega), hβ⟩,
    Finset.mem_image.mpr ⟨α, ?_, rfl⟩⟩
  rw [Finset.mem_finsuppAntidiag]
  refine ⟨?_, Finset.subset_univ _⟩
  rw [← Finsupp.degree_eq_sum]
  omega
end Nikodym.LowerBound
