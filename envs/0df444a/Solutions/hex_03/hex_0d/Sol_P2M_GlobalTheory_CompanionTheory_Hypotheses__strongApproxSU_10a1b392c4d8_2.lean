-- Prove2me | solution 2 for P2M_GlobalTheory_CompanionTheory_Hypotheses__strongApproxSU_10a1b392c4d8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:14:48.144162+00:00
-- url     : https://prove2.me/submissions/d00cdbd1-cc41-4f99-9fba-b94c53e2a13a

import Mathlib
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_fc.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjMemSupp
import Definitions.hex_5f.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxProductStatement
import Definitions.hex_3c.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxGeneratorStatement
import Definitions.hex_10.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxHoldsStatement
import Definitions.hex_60.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ImportsBis
import Theorems.hex_ef.hex_02.Thm_GlobalTheory_CompanionTheory_StrongApproxSub_propSub
import Theorems.hex_29.hex_8c.Thm_GlobalTheory_T_plane_strong_approx_generator
import Theorems.hex_f6.hex_9d.Thm_GlobalTheory_T_plane_strong_approx_holds
import Theorems.hex_06.hex_f2.Thm_GlobalTheory_T_plane_strong_approx_product
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂
namespace GlobalTheory.CompanionTheory.Hypotheses₂
theorem _root_.solution : GlobalTheory.Published.StrongApproxSU := by
  intro F E _ _ _ _ _ σ hCM M J hM hJ S₁ S₂ ε hε hnc g hg
  obtain ⟨N, hN⟩ := GlobalTheory.CompanionTheory.StrongApproxSub.propSub F E σ M J ε
  have hcl : IsClosed (N : Set (HA (AF F) σ J)) := hN ▸ isClosed_closure
  have hS : SUSupp σ J ε ⊆ N := by
    intro h hh
    have : h ∈ closure (SASet σ J ε) := subset_closure ⟨1, one_mem _, h, hh, (one_mul h).symm⟩
    rw [← hN] at this
    exact this
  have hplane : ∀ u₀ u₁ : Fin M → E, PlaneND σ J u₀ u₁ → ¬ IsCompact (PlaneSupp σ J ε u₀ u₁) →
      ∀ (T₁ : Finset (InfinitePlace F)) (T₂ : Finset (HeightOneSpectrum (𝓞 F))) (δ : AF F), IsPlacesIdem T₁ T₂ δ →
        PlaneSupp σ J δ u₀ u₁ ⊆ N := by
    intro u₀ u₁ hnd hc T₁ T₂ δ hδ x hx
    have h := GlobalTheory.T.plane_strong_approx_holds F E σ hCM M J hM hJ S₁ S₂ ε hε u₀ u₁ hnd hc T₁ T₂ δ hδ hx
    rw [← hN] at h
    exact h
  have hgen := GlobalTheory.T.plane_strong_approx_generator F E σ hCM M J hM hJ S₁ S₂ ε hε hnc N hcl hS hplane
  have hmem : g ∈ N := GlobalTheory.T.plane_strong_approx_product F E σ M J N hcl hgen g hg
  have : g ∈ (N : Set (HA (AF F) σ J)) := hmem
  rwa [hN] at this
end GlobalTheory.CompanionTheory.Hypotheses₂
