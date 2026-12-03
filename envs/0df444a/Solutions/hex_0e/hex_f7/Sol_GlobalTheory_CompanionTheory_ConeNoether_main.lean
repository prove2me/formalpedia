-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeNoether.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T00:06:01.610535+00:00
-- url     : https://prove2.me/submissions/620a8c88-5975-4dc5-8520-9b4cfe6d5437

import Mathlib
import Definitions.hex_3c.hex_a1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailMore
import Definitions.hex_56.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NoetherNormalizationHomogeneous
import Theorems.hex_df.hex_6b.Thm_GlobalTheory_CompanionTheory_ConeNoether_exists_linear_of_integral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MvPolynomial
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeNoether
namespace GlobalTheory.CompanionTheory.ConeNoether
theorem _root_.solution : ∀ (K : Type) [Field K] [Infinite K] (N : ℕ)
    (I : Ideal (MvPolynomial (Fin (N + 1)) K)), I ≠ ⊤ →
    (∀ f ∈ I, ∀ n : ℕ, MvPolynomial.homogeneousComponent n f ∈ I) →
    ∃ (e m : ℕ) (y : Fin m → MvPolynomial (Fin (N + 1)) K), 0 < e ∧
      (∀ i, (y i).IsHomogeneous e) ∧
      AlgebraicIndependent K (fun i => Ideal.Quotient.mk I (y i)) ∧
      Module.Finite (Algebra.adjoin K (Set.range fun i => Ideal.Quotient.mk I (y i)))
        (MvPolynomial (Fin (N + 1)) K ⧸ I) := by
  intro K _ _ N I hne hI
  have htop : ∀ s : MvPolynomial (Fin (N + 1)) K ⧸ I,
      s ∈ Algebra.adjoin K (Set.range fun i => Ideal.Quotient.mk I (X i)) := by
    intro s
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective s
    induction f using MvPolynomial.induction_on with
    | C a => exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  obtain ⟨m, y, hy, hind, hint⟩ := exists_linear_of_integral I hI hne _ (Fin (N + 1)) X rfl
    (fun i => isHomogeneous_X K i)
    (fun s => isIntegral_algebraMap (x := (⟨s, htop s⟩ :
      Algebra.adjoin K (Set.range fun i => Ideal.Quotient.mk I (X i)))))
  refine ⟨1, m, y, one_pos, hy, hind, ?_⟩
  have : Algebra.IsIntegral (Algebra.adjoin K (Set.range fun i => Ideal.Quotient.mk I (y i)))
      (MvPolynomial (Fin (N + 1)) K ⧸ I) := ⟨hint⟩
  have : Algebra.FiniteType K (MvPolynomial (Fin (N + 1)) K ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K I) (Ideal.Quotient.mkₐ_surjective K I)
  have : Algebra.FiniteType (Algebra.adjoin K (Set.range fun i => Ideal.Quotient.mk I (y i)))
      (MvPolynomial (Fin (N + 1)) K ⧸ I) :=
    Algebra.FiniteType.of_restrictScalars_finiteType K _ _
  exact Algebra.IsIntegral.finite
end GlobalTheory.CompanionTheory.ConeNoether
