-- Prove2me | solution 1 for GlobalTheory.T.local_free_lagrangian_complement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:41:23.851448+00:00
-- url     : https://prove2.me/submissions/d21c965f-3acc-4ff2-892c-625d13bfa250

import Mathlib
import Definitions.hex_db.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFreeLagrangianComplement
import Mathlib
import Definitions.hex_39.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalFreeLagrangianComplementStatement
import Theorems.hex_9a.hex_4c.Thm_GlobalTheory_AdaptedBasis_exists_adapted_basis_away


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M] (g : ℕ) (P : Submodule R M),
    (∃ N : Submodule R M, IsCompl P N) → Module.Finite R M → Module.Projective R M →
    (∀ q : PrimeSpectrum R, Module.rankAtStalk M q = 2 * g) →
    Module.Finite R P → Module.Projective R P → (∀ q : PrimeSpectrum R, Module.rankAtStalk P q = g) →
    ∀ q : PrimeSpectrum R, ∃ r : R, r ∈ q.asIdeal.primeCompl ∧
      ∀ (R' : Type) [CommRing R'] [Algebra R R'] [IsLocalization.Away r R']
        (M' : Type*) [AddCommGroup M'] [Module R' M'] [Module R M'] [IsScalarTower R R' M']
        (f : M →ₗ[R] M'), IsLocalizedModule (Submonoid.powers r) f →
        ∃ c : Module.Basis (Fin (2 * g)) R' M',
          Submodule.span R' (f '' P) = Submodule.span R' (c '' {j | (j : ℕ) < g}) := by
  first | exact @GlobalTheory.AdaptedBasis.exists_adapted_basis_away | exact GlobalTheory.AdaptedBasis.exists_adapted_basis_away | (intros; apply GlobalTheory.AdaptedBasis.exists_adapted_basis_away <;> assumption)
end _root_.GlobalTheory.T
