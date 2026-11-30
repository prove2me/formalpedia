-- Prove2me | solution 1 for GlobalTheory.finite_projective_of_constant_fiber_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:34:08.947454+00:00
-- url     : https://prove2.me/submissions/6105d8ec-e11a-40d7-bd0c-1fc429fc270a

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Definitions.hex_a7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProjectiveCokerOfIsLocallyConstantFinrankRange
import Theorems.hex_51.hex_29.Thm_GlobalTheory_projective_of_finite_of_finrank_fiber_eq
import Theorems.hex_dc.hex_2d.Thm_GlobalTheory_finite_projective_of_isLocallyConstant_finrank_range
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct Module Function Filter Topology
open GlobalTheory
open Semicont
universe u v w
namespace GlobalTheory
theorem _root_.solution {R : Type*} [CommRing R] [IsReduced R] :
    (∀ {E F : Type w} [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
      [Module.Finite R E] [Module.Projective R E] [Module.Finite R F] [Module.Projective R F]
      (φ : E →ₗ[R] F) (ρ : ℕ),
      (∀ p : PrimeSpectrum R, finrank p.asIdeal.ResidueField
        (LinearMap.range (φ.baseChange p.asIdeal.ResidueField)) = ρ) →
      (Module.Finite R (LinearMap.range φ) ∧ Module.Projective R (LinearMap.range φ)) ∧
      (Module.Finite R (LinearMap.ker φ) ∧ Module.Projective R (LinearMap.ker φ)) ∧
      (Module.Finite R (F ⧸ LinearMap.range φ) ∧ Module.Projective R (F ⧸ LinearMap.range φ)) ∧
      (∃ P : Submodule R E, IsCompl (LinearMap.ker φ) P) ∧
      (∃ Q : Submodule R F, IsCompl (LinearMap.range φ) Q) ∧
      (∀ p : PrimeSpectrum R, Module.rankAtStalk (LinearMap.range φ) p = ρ) ∧
      (∀ (S : Type u) (N : Type v) [CommRing S] [Algebra R S] [AddCommGroup N] [Module R N]
        [Module S N] [IsScalarTower R S N], Bijective (LinearMap.tensorKer S N φ)) ∧
      ∀ (S : Type u) [CommRing S] [Algebra R S],
        (LinearMap.ker φ).baseChange S = LinearMap.ker (φ.baseChange S) ∧
          Injective ((LinearMap.ker φ).subtype.baseChange S)) ∧
    ∀ {M : Type w} [AddCommGroup M] [Module R M] [Module.Finite R M] (ρ : ℕ),
      (∀ p : PrimeSpectrum R,
        finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R] M) = ρ) →
      Module.Projective R M ∧ ∀ p : PrimeSpectrum R, Module.rankAtStalk M p = ρ := by
  refine ⟨fun φ ρ h => ?_, fun ρ h => projective_of_finite_of_finrank_fiber_eq ρ h⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, -, h7, h8⟩ :=
    finite_projective_of_isLocallyConstant_finrank_range.{u, v} φ
      (IsLocallyConstant.of_constant _ fun p q => (h p).trans (h q).symm)
  exact ⟨h1, h2, h3, h4, h5, fun p => (h6 p).trans (h p), fun S N _ _ _ _ _ _ => (h7 S N).1, h8⟩
end GlobalTheory
