-- Prove2me | solution 1 for Nikodym.LowerBound.exists_conductor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:28:04.014233+00:00
-- url     : https://prove2.me/submissions/1869ac02-f071-4153-ae27-6ca44135a569

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {S R : Type*} [CommRing S] [IsDomain S] [CommRing R] [IsDomain R] [Algebra S R]
  [FaithfulSMul S R]
attribute [local instance] FractionRing.liftAlgebra
namespace Nikodym.LowerBound
theorem _root_.solution [Module.Finite S R] {Δ : ℕ} {r : Fin Δ → R}
    (hb : ∃ b : Module.Basis (Fin Δ) (FractionRing S) (FractionRing R),
      ∀ i, b i = algebraMap R (FractionRing R) (r i)) :
    ∃ c : S, c ≠ 0 ∧ ∀ x : R, c • x ∈ Submodule.span S (Set.range r) := by
  classical
  obtain ⟨b, hb⟩ := hb
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := S) (M := R)
  set f : R →ₐ[S] FractionRing R := IsScalarTower.toAlgHom S R (FractionRing R) with hf
  set M := Submodule.span S (Set.range r) with hM
  -- the coefficients of the generators
  set c : T × Fin Δ → FractionRing S := fun p ↦ b.repr (f p.1) p.2 with hc
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors S) Finset.univ c
  refine ⟨d, nonZeroDivisors.coe_ne_zero d, ?_⟩
  have key : ∀ t ∈ T, (d : S) • t ∈ M := by
    intro t ht
    choose a ha using fun i ↦ hd (⟨t, ht⟩, i) (Finset.mem_univ _)
    have heq : (d : S) • t = ∑ i, a i • r i := by
      apply IsFractionRing.injective R (FractionRing R)
      have hft : f t = ∑ i, c (⟨t, ht⟩, i) • b i := (b.sum_repr (f t)).symm
      calc algebraMap R (FractionRing R) ((d : S) • t) = f ((d : S) • t) := rfl
        _ = (d : S) • f t := map_smul f _ _
        _ = ∑ i, ((d : S) • c (⟨t, ht⟩, i)) • b i := by
          rw [hft, Finset.smul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ (smul_assoc (d : S) _ _).symm
        _ = ∑ i, a i • f (r i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← ha i, algebraMap_smul, hb i]
          rfl
        _ = algebraMap R (FractionRing R) (∑ i, a i • r i) := by
          change _ = f (∑ i, a i • r i)
          rw [map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ (map_smul f _ _).symm
    rw [heq]
    exact Submodule.sum_mem _ fun i _ ↦ M.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)
  intro x
  have hx : x ∈ Submodule.span S (T : Set R) := hT ▸ Submodule.mem_top
  have hle : Submodule.span S (T : Set R) ≤ M.comap (LinearMap.lsmul S R d) :=
    Submodule.span_le.mpr fun t ht ↦ key t ht
  exact hle hx
end Nikodym.LowerBound
