-- Prove2me | solution 1 for Nikodym.LowerBound.inf_homogeneousSubmodule_sup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:56:00.58865+00:00
-- url     : https://prove2.me/submissions/894fbcd4-adcd-45ae-a827-76ce9c83901a

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
variable {A B : Ideal (MvPolynomial σ K)}
namespace Nikodym.LowerBound
theorem _root_.solution (hA : A.IsHomogeneous (homogeneousSubmodule σ K))
    (hB : B.IsHomogeneous (homogeneousSubmodule σ K)) (t : ℕ) :
    (A ⊔ B).restrictScalars K ⊓ homogeneousSubmodule σ K t =
      (A.restrictScalars K ⊓ homogeneousSubmodule σ K t) ⊔
        (B.restrictScalars K ⊓ homogeneousSubmodule σ K t) := by
  apply le_antisymm
  · intro x hx
    obtain ⟨hxAB, hxt⟩ := Submodule.mem_inf.mp hx
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      Submodule.mem_sup.mp ((Submodule.restrictScalars_mem _ _ _).mp hxAB)
    have hx : homogeneousComponent t (a + b) = a + b := homogeneousComponent_eq_self hxt
    rw [map_add] at hx
    rw [← hx, Submodule.mem_sup]
    exact ⟨_, ⟨homogeneousComponent_mem_of_mem hA ha t, homogeneousComponent_mem _ _⟩,
      _, ⟨homogeneousComponent_mem_of_mem hB hb t, homogeneousComponent_mem _ _⟩, rfl⟩
  · exact sup_le (inf_le_inf_right _ (Submodule.restrictScalars_mono K le_sup_left))
      (inf_le_inf_right _ (Submodule.restrictScalars_mono K le_sup_right))
end Nikodym.LowerBound
