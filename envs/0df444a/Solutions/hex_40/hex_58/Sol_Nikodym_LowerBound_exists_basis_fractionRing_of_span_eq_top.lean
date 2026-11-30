-- Prove2me | solution 1 for Nikodym.LowerBound.exists_basis_fractionRing_of_span_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:25:15.871213+00:00
-- url     : https://prove2.me/submissions/25073782-fd9a-4083-ab09-7bf8633ef876

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Theorems.hex_85.hex_e7.Thm_Nikodym_LowerBound_span_image_algebraMap_fractionRing_eq_top

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
variable {S R : Type*} [CommRing S] [IsDomain S] [CommRing R] [IsDomain R] [Algebra S R]
  [FaithfulSMul S R]
attribute [local instance] FractionRing.liftAlgebra
namespace Nikodym.LowerBound
theorem _root_.solution {ι : Type*} [Finite ι] {v : ι → R}
    (hspan : Submodule.span S (Set.range v) = ⊤) :
    ∃ (Δ : ℕ) (a : Fin Δ → ι), LinearIndependent S (v ∘ a) ∧
      ∃ b : Module.Basis (Fin Δ) (FractionRing S) (FractionRing R),
        ∀ i, b i = algebraMap R (FractionRing R) (v (a i)) := by
  set f : R →ₐ[S] FractionRing R := IsScalarTower.toAlgHom S R (FractionRing R) with hf
  have htop : Submodule.span (FractionRing S) (Set.range (⇑f ∘ v)) = ⊤ := by
    rw [Set.range_comp]
    exact span_image_algebraMap_fractionRing_eq_top (Set.finite_range v) hspan
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' (FractionRing S) (⇑f ∘ v)
  cases nonempty_fintype ι
  haveI : Fintype κ := Fintype.ofInjective a ha
  set e := Fintype.equivFin κ with he
  have hli' : LinearIndependent (FractionRing S) ((⇑f ∘ v) ∘ a ∘ e.symm) := by
    rw [← Function.comp_assoc]
    exact hli.comp e.symm e.symm.injective
  refine ⟨Fintype.card κ, a ∘ e.symm, ?_, ?_⟩
  · have hS : LinearIndependent S (⇑f.toLinearMap ∘ (v ∘ a ∘ e.symm)) :=
      hli'.restrict_scalars' S
    exact LinearIndependent.of_comp f.toLinearMap hS
  · have hsp' : ⊤ ≤ Submodule.span (FractionRing S) (Set.range ((⇑f ∘ v) ∘ a ∘ e.symm)) := by
      rw [← Function.comp_assoc, e.symm.surjective.range_comp, hsp, htop]
    refine ⟨Module.Basis.mk hli' hsp', fun i ↦ ?_⟩
    rw [Module.Basis.mk_apply]
    rfl
end Nikodym.LowerBound
