-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JN.lift_case_a_odd_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:11:32.102998+00:00
-- url     : https://prove2.me/submissions/e9187d28-0002-4627-bbe9-7e44a0669369

import Definitions.hex_f5.hex_cc.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_LiftCaseAHerrSources
import Definitions.hex_2f.hex_52.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_InvariantsShortExact
import Definitions.hex_18.hex_35.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_GammaSubOneInvariantsHolds
import Definitions.hex_57.hex_da.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_LiftCaseAHerrSources
import Theorems.hex_e9.hex_02.Thm_P2M_Formalism_RepresentationBoundsCohomology_JN_card_unit__93f8584c3b66
import Theorems.hex_97.hex_02.Thm_Formalism_RepresentationBoundsCohomology_JN_extension_nonlinear_holds
import Theorems.hex_2f.hex_f1.Thm_Formalism_RepresentationBoundsCohomology_JN_composition_case_a
import Theorems.hex_c2.hex_b9.Thm_Formalism_RepresentationBoundsCohomology_JN_delta_basis_holds
import Theorems.hex_92.hex_4f.Thm_Formalism_RepresentationBoundsCohomology_JN_gamma_quotient_case_a
import Theorems.hex_9a.hex_87.Thm_Formalism_RepresentationBoundsCohomology_JN_gamma_sub_one_invariants_holds
import Theorems.hex_79.hex_70.Thm_Formalism_RepresentationBoundsCohomology_JN_invariants_short_exact
import Theorems.hex_81.hex_20.Thm_Formalism_RepresentationBoundsCohomology_JN_wach_invariants_holds
import Theorems.hex_6b.hex_6f.Thm_Formalism_RepresentationBoundsCohomology_N1_wach_top_statement


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JN
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.JN
theorem _root_.solution : LiftCaseAOddPrime := by
  intro ℓ _ hℓ2 A A₀ _ _ _ _ S B Δ _ _ _ IB ι _ pr D₀ D₁ D₂ _ _ _ _ _ _ _ _ _ _ _ _ W₀ W₁ W₂ E M h M₀ H
    ρ₀ ρ₁ ρ₂ D₀' D₁' D₂' _ _ _ _ _ _ _ _ _ _ _ _ j₀ j₁ j₂ φ₀ γ₀ φ₁ γ₁ φ₂ γ₂ u jumps hℓ hs hc hu hR hD
    a0 a1 a2 b0 b1 b2 c0 c1 c2 hP6 hM hH hp hcard hΔ hmodπ hcap hreg hQL hdiv hjac i0 i1 i2 d0 d1 d2
    hι hπ hnt
  have hGQ := gamma_quotient_case_a ℤ_[ℓ] A₀ B hQL hdiv hjac
  obtain ⟨n0, κ0, _, β0, hβ0⟩ := delta_basis_holds ℤ_[ℓ] A S Δ ι pr D₀ W₀ ρ₀ hR (card_unit' ℓ A _ hcard) d0
  obtain ⟨n1, κ1, _, β1, hβ1⟩ := delta_basis_holds ℤ_[ℓ] A S Δ ι pr D₁ W₁ ρ₁ hR (card_unit' ℓ A _ hcard) d1
  obtain ⟨n2, κ2, _, β2, hβ2⟩ := delta_basis_holds ℤ_[ℓ] A S Δ ι pr D₂ W₂ ρ₂ hR (card_unit' ℓ A _ hcard) d2
  obtain ⟨s0, -, q0, -, -⟩ := d0
  obtain ⟨s1, -, q1, -, -⟩ := d1
  obtain ⟨s2, -, q2, -, -⟩ := d2
  have g0 := gamma_sub_one_invariants_holds ℤ_[ℓ] A A₀ S B Δ IB ι pr D₀ W₀ ρ₀ κ0 β0 hs a0 s0 n0 hβ0 q0 hcap
  have g1 := gamma_sub_one_invariants_holds ℤ_[ℓ] A A₀ S B Δ IB ι pr D₁ W₁ ρ₁ κ1 β1 hs a1 s1 n1 hβ1 q1 hcap
  have g2 := gamma_sub_one_invariants_holds ℤ_[ℓ] A A₀ S B Δ IB ι pr D₂ W₂ ρ₂ κ2 β2 hs a2 s2 n2 hβ2 q2 hcap
  obtain ⟨x1, x2, x3, x4, x5, x6⟩ := i0
  obtain ⟨y1, y2, y3, y4, y5, y6⟩ := i1
  obtain ⟨z1, z2, z3, z4, z5, z6⟩ := i2
  obtain ⟨V₀, J₀, e0, e0φ, e0γ⟩ := wach_invariants_holds ℤ_[ℓ] A A₀ S B Δ IB ι pr D₀ W₀ ρ₀ M h M₀ D₀' j₀ φ₀ γ₀ hs
    hΔ hGQ b0 hM x1 x2 x3 x4 x5 x6 g0
  obtain ⟨V₁, J₁, e1, e1φ, e1γ⟩ := wach_invariants_holds ℤ_[ℓ] A A₀ S B Δ IB ι pr D₁ W₁ ρ₁ M h M₀ D₁' j₁ φ₁ γ₁ hs
    hΔ hGQ b1 hM y1 y2 y3 y4 y5 y6 g1
  obtain ⟨V₂, J₂, e2, e2φ, e2γ⟩ := wach_invariants_holds ℤ_[ℓ] A A₀ S B Δ IB ι pr D₂ W₂ ρ₂ M h M₀ D₂' j₂ φ₂ γ₂ hs
    hΔ hGQ b2 hM z1 z2 z3 z4 z5 z6 g2
  obtain ⟨-, -, -, hsat, -⟩ := wach_top_statement ℤ_[ℓ] A S ι pr D₀ D₁ D₂ W₀ W₁ W₂ E M h M₀ H H hR hD a0 a1 a2 b0 b1
    b2 c0 c1 c2 hP6 hM (fun i => by have := hH i; omega) hH
  have k0 : J₀.Compat := ⟨by rw [e0, e0φ]; exact x4, by rw [e0, e0γ]; exact x5⟩
  have k1 : J₁.Compat := ⟨by rw [e1, e1φ]; exact y4, by rw [e1, e1γ]; exact y5⟩
  have k2 : J₂.Compat := ⟨by rw [e2, e2φ]; exact z4, by rw [e2, e2γ]; exact z5⟩
  obtain ⟨Sq, hSι, hSπ⟩ := invariants_short_exact ℤ_[ℓ] A A₀ S B Δ IB ι pr D₀ D₁ D₂ W₀ W₁ W₂ E ρ₀ ρ₁ ρ₂ M₀ D₀' D₁'
    D₂' V₀ V₁ V₂ J₀ J₁ J₂ k0 k1 k2 hι hπ hsat
  refine ⟨V₀, V₁, V₂, Sq, J₀, J₁, J₂, ⟨e0, e0φ, e0γ⟩, ⟨e1, e1φ, e1γ⟩, ⟨e2, e2φ, e2γ⟩, hSι, hSπ, ?_⟩
  intro δ R P ρ κ _ _ _ _ _ _ _ L H₁ H₂ _ _ _ _ cl₁ cl₂ Hf₁ Hf₂ g _ hδ hP4 hj hnat hc1 hc2 hinj he1 he2
    hrat
  exact composition_case_a ℓ hℓ2 A A₀ S B Δ IB ι pr D₀ D₁ D₂ W₀ W₁ W₂ E M h M₀ H ρ₀ ρ₁ ρ₂ D₀' D₁' D₂' V₀ V₁ V₂
    Sq J₀ J₁ J₂ u jumps δ R P ρ κ L H₁ H₂ cl₁ cl₂ Hf₁ Hf₂ g hℓ hs hc hu hR hD a0 a1 a2 b0 b1 b2 c0 c1 c2
    hP6 hM hH hp hcard hΔ hmodπ hcap hreg hQL hdiv hjac k0 k1 k2 ⟨n1, hπ, s2⟩ hSπ hδ hnt hP4 hj hnat hc1
    hc2 hinj
    (extension_nonlinear_holds ℓ A A₀ S B Δ IB ι pr D₁ W₁ ρ₁ M₀ D₁' V₁ J₁ H₁ cl₁ Hf₁ M h H hs hR hD a1 b1 c1 hM hH
      hcard hΔ hGQ hcap k1 he1)
    (extension_nonlinear_holds ℓ A A₀ S B Δ IB ι pr D₂ W₂ ρ₂ M₀ D₂' V₂ J₂ H₂ cl₂ Hf₂ M h H hs hR hD a2 b2 c2 hM hH
      hcard hΔ hGQ hcap k2 he2) hrat
end Formalism.RepresentationBoundsCohomology.JN
