-- Prove2me | solution 1 for GlobalTheory.DedekindCodim.dedekind_finiteType_codim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:36:57.755112+00:00
-- url     : https://prove2.me/submissions/7bd332d0-0625-405f-9803-cff50688e07f

import Mathlib
import Definitions.hex_83.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DedekindFiniteTypeIdealCodimension
import Theorems.hex_5b.hex_d0.Thm_GlobalTheory_DedekindCodim_maximal_part
import Theorems.hex_8f.hex_da.Thm_GlobalTheory_DedekindCodim_finite_quot
import Theorems.hex_0a.hex_79.Thm_GlobalTheory_DedekindCodim_finrank_quot_mul
import Theorems.hex_b9.hex_74.Thm_GlobalTheory_DedekindCodim_eq_of_le_of_finrank_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
open GlobalTheory.DedekindCodim
variable {k A : Type} [Field k] [IsAlgClosed k] [CommRing A] [IsDedekindDomain A] [Algebra k A]
  [Algebra.FiniteType k A]
namespace GlobalTheory.DedekindCodim
theorem _root_.solution : ∀ (k A : Type) [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing A] [IsDedekindDomain A] [Algebra k A] [Algebra.FiniteType k A],
    (∀ I : Ideal A, I ≠ ⊥ → Module.Finite k (A ⧸ I)) ∧
    (∀ P : Ideal A, P.IsMaximal → Module.finrank k (A ⧸ P) = 1 ∧
      ∃ φ : A →ₐ[k] k, ∀ u, u ∈ P ↔ φ u = 0) ∧
    (∀ I J : Ideal A, I ≠ ⊥ → J ≠ ⊥ →
      Module.finrank k (A ⧸ (I * J)) = Module.finrank k (A ⧸ I) + Module.finrank k (A ⧸ J)) ∧
    (∀ I J : Ideal A, I ≠ ⊥ → I ≤ J → Module.finrank k (A ⧸ I) ≤ Module.finrank k (A ⧸ J) →
      I = J) := by
  intro k A _ _ _ _ _ _ _
  exact ⟨fun I hI => finite_quot I hI, fun P hP => maximal_part P hP,
    fun I J hI hJ => finrank_quot_mul I J hI hJ,
    fun I J hI hIJ hr => eq_of_le_of_finrank_le I J hI hIJ hr⟩
end GlobalTheory.DedekindCodim
