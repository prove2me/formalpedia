-- Prove2me | solution 1 for Nikodym.LowerBound.homHilbert_inf_add_homHilbert_sup
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:03:25.051186+00:00
-- url     : https://prove2.me/submissions/5649ce95-ec4d-48b1-a1ca-0d42a388a17a

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Theorems.hex_06.hex_87.Thm_Nikodym_LowerBound_homHilbert_add_finrank_inf
import Theorems.hex_d0.hex_8f.Thm_Nikodym_LowerBound_inf_homogeneousSubmodule_inf
import Theorems.hex_2b.hex_cc.Thm_Nikodym_LowerBound_inf_homogeneousSubmodule_sup

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
variable {A B : Ideal (MvPolynomial σ K)}
namespace Nikodym.LowerBound
theorem _root_.solution [Finite σ]
    (hA : A.IsHomogeneous (homogeneousSubmodule σ K))
    (hB : B.IsHomogeneous (homogeneousSubmodule σ K)) (t : ℕ) :
    homHilbert (A ⊓ B) t + homHilbert (A ⊔ B) t = homHilbert A t + homHilbert B t := by
  have hAt : FiniteDimensional K ↥(A.restrictScalars K ⊓ homogeneousSubmodule σ K t) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have hBt : FiniteDimensional K ↥(B.restrictScalars K ⊓ homogeneousSubmodule σ K t) :=
    Submodule.finiteDimensional_of_le inf_le_right
  have h1 := homHilbert_add_finrank_inf A t
  have h2 := homHilbert_add_finrank_inf B t
  have h3 := homHilbert_add_finrank_inf (A ⊓ B) t
  have h4 := homHilbert_add_finrank_inf (A ⊔ B) t
  rw [inf_homogeneousSubmodule_inf] at h3
  rw [inf_homogeneousSubmodule_sup hA hB] at h4
  have h5 := Submodule.finrank_sup_add_finrank_inf_eq
    (A.restrictScalars K ⊓ homogeneousSubmodule σ K t)
    (B.restrictScalars K ⊓ homogeneousSubmodule σ K t)
  omega
end Nikodym.LowerBound
