-- Prove2me | solution 1 for Nikodym.LowerBound.exists_homogeneous_conductor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:40:01.43213+00:00
-- url     : https://prove2.me/submissions/d263d302-cdb2-449a-9421-55ce8b45e8e0

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Theorems.hex_38.hex_c5.Thm_Nikodym_LowerBound_algebraMap_eq_mk_aeval
import Theorems.hex_80.hex_4c.Thm_Nikodym_LowerBound_mk_homogeneousComponent_mem_span
import Theorems.hex_68.hex_0e.Thm_Nikodym_LowerBound_IsHomogeneousElem_mul


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
attribute [local instance] FractionRing.liftAlgebra MvPolynomial.gradedAlgebra
set_option synthInstance.maxHeartbeats 80000
namespace Nikodym.LowerBound
theorem _root_.solution
    (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) (hy : ∀ i, (y i).IsHomogeneous 1)
    [Algebra (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J)]
    (halg : algebraMap (MvPolynomial (Fin s) K) (MvPolynomial (Fin n) K ⧸ J) =
      (MvPolynomial.aeval fun i ↦ Ideal.Quotient.mk J (y i)).toRingHom)
    {Δ : ℕ} {r : Fin Δ → MvPolynomial (Fin n) K ⧸ J} {e : Fin Δ → ℕ}
    (hr : ∀ i, IsHomogeneousElem J (r i) (e i)) {c : MvPolynomial (Fin s) K} (hc : c ≠ 0)
    (hcond : ∀ x : MvPolynomial (Fin n) K ⧸ J,
      c • x ∈ Submodule.span (MvPolynomial (Fin s) K) (Set.range r)) :
    ∃ (c' : MvPolynomial (Fin s) K) (γ : ℕ), c' ≠ 0 ∧ c'.IsHomogeneous γ ∧
      ∀ x : MvPolynomial (Fin n) K ⧸ J,
        c' • x ∈ Submodule.span (MvPolynomial (Fin s) K) (Set.range r) := by
  classical
  set M := Submodule.span (MvPolynomial (Fin s) K) (Set.range r) with hM
  -- a nonzero homogeneous component of `c`
  obtain ⟨γ, hγ⟩ : ∃ γ, homogeneousComponent γ c ≠ 0 := by
    by_contra h
    apply hc
    rw [← sum_homogeneousComponent c]
    exact Finset.sum_eq_zero fun γ _ ↦ by_contra fun h' ↦ h ⟨γ, h'⟩
  have hγle : γ ∈ Finset.range (c.totalDegree + 1) := by
    rw [Finset.mem_range, Nat.lt_succ_iff]
    by_contra h
    exact hγ (homogeneousComponent_eq_zero _ _ (not_le.mp h))
  refine ⟨homogeneousComponent γ c, γ, hγ, homogeneousComponent_isHomogeneous γ c, fun x ↦ ?_⟩
  obtain ⟨G, rfl⟩ := Ideal.Quotient.mk_surjective x
  -- reduce to homogeneous `x = mk J F` of degree `t`, via the submodule `{x | c' • x ∈ M}`
  suffices key : ∀ t, Ideal.Quotient.mk J (homogeneousComponent t G) ∈
      M.comap (LinearMap.lsmul (MvPolynomial (Fin s) K) _ (homogeneousComponent γ c)) by
    have := Submodule.sum_mem _ fun t (_ : t ∈ Finset.range (G.totalDegree + 1)) ↦ key t
    rw [← map_sum, sum_homogeneousComponent] at this
    exact this
  intro t
  rw [Submodule.mem_comap, LinearMap.lsmul_apply]
  set F := homogeneousComponent t G with hF
  have hFt : F.IsHomogeneous t := homogeneousComponent_isHomogeneous t G
  have h1 : Ideal.Quotient.mk J (MvPolynomial.aeval y c * F) ∈ M := by
    rw [map_mul, ← algebraMap_eq_mk_aeval halg, ← Algebra.smul_def]
    exact hcond _
  have h2 := mk_homogeneousComponent_mem_span hJh hy halg hr h1 (γ + t)
  have h3 : homogeneousComponent (γ + t) (MvPolynomial.aeval y c * F) =
      MvPolynomial.aeval y (homogeneousComponent γ c) * F := by
    conv_lhs => rw [← sum_homogeneousComponent c, map_sum, Finset.sum_mul, map_sum]
    rw [Finset.sum_eq_single γ]
    · have hhom : MvPolynomial.aeval y (homogeneousComponent γ c) * F ∈
          homogeneousSubmodule (Fin n) K (1 * γ + t) :=
        ((homogeneousComponent_isHomogeneous γ c).aeval y hy).mul hFt
      rw [homogeneousComponent_of_mem hhom, if_pos (by omega)]
    · intro δ _ hδ
      have hhom : MvPolynomial.aeval y (homogeneousComponent δ c) * F ∈
          homogeneousSubmodule (Fin n) K (1 * δ + t) :=
        ((homogeneousComponent_isHomogeneous δ c).aeval y hy).mul hFt
      rw [homogeneousComponent_of_mem hhom, if_neg (by omega)]
    · intro h
      exact absurd hγle h
  rw [h3, map_mul, ← algebraMap_eq_mk_aeval halg, ← Algebra.smul_def] at h2
  exact h2
end Nikodym.LowerBound
