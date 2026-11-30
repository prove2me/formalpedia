-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.exists_prime_colon
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:56:08.889534+00:00
-- url     : https://prove2.me/submissions/1085876a-ca3e-49d7-bb9b-5556fcafaa18

import Definitions.hex_c1.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurvePt
import Definitions.hex_80.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurveFilt
import Theorems.hex_8e.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_colon_isHomogeneous
import Theorems.hex_f9.hex_24.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isPrime_of_forms

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]
variable [DecidableEq K]
attribute [local instance] MvPolynomial.weightedGradedAlgebra
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
theorem _root_.solution {I : Ideal (MRingOver F ι)}
    (hI : I.IsHomogeneous (weightedHomogeneousSubmodule F (mw (ι := ι)))) (hIt : I ≠ ⊤) :
    ∃ (g : MRingOver F ι) (δ : K → ℕ), g ∈ weightedHomogeneousSubmodule F (mw (ι := ι)) δ ∧ g ∉ I ∧
      (I.colon {g}).IsPrime := by
  classical
  have hone : (1 : MRingOver F ι) ∈ weightedHomogeneousSubmodule F (mw (ι := ι)) 0 := by
    rw [mem_weightedHomogeneousSubmodule]
    exact isWeightedHomogeneous_one _ _
  have h1I : (1 : MRingOver F ι) ∉ I := (Ideal.ne_top_iff_one I).mp hIt
  let S : Set (Ideal (MRingOver F ι)) :=
    {J | ∃ (g : MRingOver F ι) (δ : K → ℕ),
      g ∈ weightedHomogeneousSubmodule F (mw (ι := ι)) δ ∧ g ∉ I ∧ J = I.colon {g}}
  have hS : S.Nonempty := ⟨I.colon {1}, 1, 0, hone, h1I, rfl⟩
  obtain ⟨J, ⟨g, δ, hg, hgI, rfl⟩, hmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherianRing (MRingOver F ι)) S hS
  refine ⟨g, δ, hg, hgI, ?_⟩
  refine isPrime_of_forms (colon_isHomogeneous hI hg) ?_ ?_
  · intro htop
    apply hgI
    have h1 : (1 : MRingOver F ι) ∈ I.colon {g} := by
      rw [htop]
      exact Submodule.mem_top
    rw [Submodule.mem_colon_singleton, smul_eq_mul, one_mul] at h1
    exact h1
  · intro x y a b hx hy hxy
    by_cases hxJ : x ∈ I.colon {g}
    · exact Or.inl hxJ
    · right
      have hxg : x * g ∉ I := by
        rwa [Submodule.mem_colon_singleton, smul_eq_mul] at hxJ
      have hle : I.colon {g} ≤ I.colon {x * g} := by
        intro z hz
        rw [Submodule.mem_colon_singleton, smul_eq_mul] at hz ⊢
        have hz' : z * (x * g) = x * (z * g) := by ring
        rw [hz']
        exact I.mul_mem_left x hz
      have hmem : x * g ∈ weightedHomogeneousSubmodule F (mw (ι := ι)) (a + δ) := by
        rw [mem_weightedHomogeneousSubmodule] at hx hg ⊢
        exact hx.mul hg
      have heq : I.colon {g} = I.colon {x * g} := by
        by_contra hne
        exact hmax _ ⟨x * g, a + δ, hmem, hxg, rfl⟩ (lt_of_le_of_ne hle hne)
      rw [heq, Submodule.mem_colon_singleton, smul_eq_mul]
      rw [Submodule.mem_colon_singleton, smul_eq_mul] at hxy
      have hyx : y * (x * g) = x * y * g := by ring
      rw [hyx]
      exact hxy
end ReciprocityTheory.ChartRestriction.G.AI.I1
