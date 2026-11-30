-- Prove2me | solution 1 for GlobalTheory.Semicont.grauert_linearMap_homology
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:17:46.268568+00:00
-- url     : https://prove2.me/submissions/e8542a50-5e64-4f2b-989e-a756c8127801

import Mathlib
import Definitions.hex_81.hex_68.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MapSpanBaseChangeEquivSubmoduleOf
import Definitions.hex_4c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisMapOfLiftBaseChangeSurjective
import Definitions.hex_db.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsFiniteProjectiveComplexQuasiIso
import Definitions.hex_dc.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ProjectiveOfIsLocallyConstantFinrankFiber
import Theorems.hex_f4.hex_a0.Thm_GlobalTheory_Semicont_exists_comp_comp_eq_of_projective
import Theorems.hex_15.hex_90.Thm_GlobalTheory_Semicont_exists_baseChange_homology_equiv
import Theorems.hex_ba.hex_88.Thm_GlobalTheory_Semicont_exists_homology_retract
import Theorems.hex_95.hex_53.Thm_GlobalTheory_Semicont_projective_coker_of_isLocallyConstant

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
open GlobalTheory.Semicont
variable {R : Type*} [CommRing R] {M₀ M₁ M₂ : Type*} [AddCommGroup M₀] [Module R M₀]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
namespace GlobalTheory.Semicont
theorem _root_.solution [IsReduced R] [Module.Finite R M₀]
    [Module.Finite R M₁] [Module.Projective R M₁] [Module.Finite R M₂] [Module.Projective R M₂]
    (f : M₀ →ₗ[R] M₁) (g : M₁ →ₗ[R] M₂) (hfg : g ∘ₗ f = 0)
    (h : IsLocallyConstant fun p : PrimeSpectrum R => finrank p.asIdeal.ResidueField
      (LinearMap.ker (g.baseChange p.asIdeal.ResidueField) ⧸
        (LinearMap.range (f.baseChange p.asIdeal.ResidueField)).submoduleOf
          (LinearMap.ker (g.baseChange p.asIdeal.ResidueField)))) :
    Module.Finite R (LinearMap.ker g ⧸ (LinearMap.range f).submoduleOf (LinearMap.ker g)) ∧
    Module.Projective R (LinearMap.ker g ⧸ (LinearMap.range f).submoduleOf (LinearMap.ker g)) ∧
    ∀ (S : Type*) [CommRing S] [Algebra R S],
      ∃ e : S ⊗[R] (LinearMap.ker g ⧸ (LinearMap.range f).submoduleOf (LinearMap.ker g)) ≃ₗ[S]
          LinearMap.ker (g.baseChange S) ⧸
            (LinearMap.range (f.baseChange S)).submoduleOf (LinearMap.ker (g.baseChange S)),
        ∀ (a : S) (x : LinearMap.ker g), e (a ⊗ₜ Submodule.Quotient.mk x) =
          Submodule.Quotient.mk ⟨a ⊗ₜ (x : M₁), by simp⟩ := by
  obtain ⟨h1, h2⟩ := projective_coker_of_isLocallyConstant f g hfg h
  obtain ⟨u, hu⟩ := exists_comp_comp_eq_of_projective f
  obtain ⟨s, hs⟩ := exists_comp_comp_eq_of_projective g
  obtain ⟨ι, ρ, hρ⟩ := exists_homology_retract f g hfg u hu s hs
  exact ⟨Module.Finite.of_surjective ρ
      (RightInverse.surjective (g := ι) (LinearMap.congr_fun hρ)),
    Module.Projective.of_split ι ρ hρ,
    fun S _ _ => exists_baseChange_homology_equiv S f g hfg s hs⟩
end GlobalTheory.Semicont
