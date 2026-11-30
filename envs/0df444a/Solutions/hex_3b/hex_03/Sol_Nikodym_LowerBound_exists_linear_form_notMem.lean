-- Prove2me | solution 1 for Nikodym.LowerBound.exists_linear_form_notMem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:49:53.866656+00:00
-- url     : https://prove2.me/submissions/4b92d56d-0f3d-41e3-b694-1f419da0e0f4

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution [Infinite K] {ι : Type*} [Finite ι]
    (p : ι → Ideal (MvPolynomial (Fin n) K)) (hp : ∀ i, ¬ idealOfVars (Fin n) K ≤ p i) :
    ∃ y : MvPolynomial (Fin n) K, y.IsHomogeneous 1 ∧ ∀ i, y ∉ p i := by
  let V : ι → Submodule K (homogeneousSubmodule (Fin n) K 1) := fun i ↦
    ((p i).restrictScalars K).comap (homogeneousSubmodule (Fin n) K 1).subtype
  have hV : ∀ i, V i ≠ ⊤ := by
    intro i hi
    apply hp i
    rw [idealOfVars, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    have hmem : (⟨X j, isHomogeneous_X K j⟩ : homogeneousSubmodule (Fin n) K 1) ∈ V i :=
      hi ▸ Submodule.mem_top
    exact hmem
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top V hV
  exact ⟨x, x.2, fun i hi ↦ hx i hi⟩
end Nikodym.LowerBound
