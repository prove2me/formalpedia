-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JN.composition_case_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:56:01.584557+00:00
-- url     : https://prove2.me/submissions/07a51974-69df-4a35-b135-fa79d4b90728

import Definitions.hex_ff.hex_68.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_ExtInputNA
import Definitions.hex_fe.hex_24.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_RegulatorQuotientCaseA
import Definitions.hex_44.hex_bf.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_CompositionCaseA
import Theorems.hex_84.hex_20.Thm_Formalism_RepresentationBoundsCohomology_JN_extension_case_a
import Theorems.hex_c7.hex_53.Thm_Formalism_RepresentationBoundsCohomology_JN_base_case_a
import Theorems.hex_cb.hex_ad.Thm_Formalism_RepresentationBoundsCohomology_JN_base_case_b
import Theorems.hex_92.hex_4f.Thm_Formalism_RepresentationBoundsCohomology_JN_gamma_quotient_case_a
import Theorems.hex_70.hex_e8.Thm_Formalism_RepresentationBoundsCohomology_JN_regulator_quotient_case_a
import Theorems.hex_a5.hex_3d.Thm_Formalism_RepresentationBoundsCohomology_JN_semilinear_case_a
import Theorems.hex_25.hex_b7.Thm_Formalism_RepresentationBoundsCohomology_JN_x_kills_case_a
import Theorems.hex_aa.hex_fb.Thm_Formalism_RepresentationBoundsCohomology_N1_consequence_five_holds
import Theorems.hex_66.hex_36.Thm_Formalism_RepresentationBoundsCohomology_N2_lift_exists_first_case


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
theorem _root_.solution : StatCompA := by
  intro ℓ _ hℓ2 A A₀ _ _ _ _ S B Δ _ _ _ IB ι _ pr D₀ D₁ D₂ _ _ _ _ _ _ _ _ _ _ _ _ W₀ W₁ W₂ E M h M₀ H
    ρ₀ ρ₁ ρ₂ D₀' D₁' D₂' _ _ _ _ _ _ _ _ _ _ _ _ V₀ V₁ V₂ Sq J₀ J₁ J₂ u jumps δ R P ρ κ _ _ _ _ _ _ _ L
    H₁ H₂ _ _ _ _ cl₁ cl₂ Hf₁ Hf₂ g _ hℓ hs hc hu hR hD a0 a1 a2 b0 b1 b2 c0 c1 c2 hP6 hM hH hp hcard
    hΔ hmodπ hcap hreg hQL hdiv hjac _ _ _ hΔM hF hδ hnt hP4 hj hnat hc1 hc2 hinj he1 he2 hrat
  obtain ⟨-, -, -, -, -, -, -, q8, -, -⟩ := base_case_b ℓ A S hℓ
  have hval : PadicInt.valuation ((u : ℤ_[ℓ]) - 1) = 1 := by rw [hu, q8 hc, hs]
  obtain ⟨hPhi, hGX⟩ := base_case_a ℤ_[ℓ] A A₀ S B Δ IB hs hΔ hmodπ hcap hreg
  rw [hcard] at hPhi hGX
  rw [← hu] at hGX
  have hGQ := gamma_quotient_case_a ℤ_[ℓ] A₀ B hQL hdiv hjac
  obtain ⟨c, hcc, -, -⟩ := consequence_five_holds ℓ u hℓ2 hval
  obtain ⟨l1, l3⟩ := regulator_quotient_case_a ℓ A A₀ S B Δ IB ι pr D₀ W₀ ρ₀ M₀ D₀' V₀ J₀ hℓ c0
  obtain ⟨d1, d2, d3⟩ := hΔM
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ := hP4
  have hQI : B.Q ∈ Ideal.span {(ℓ : A₀), B.X} := by
    have hQ' : B.Q = B.X + (B.p : A₀) := hQL
    rw [hQ', hp]
    exact Ideal.add_mem _ (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))
  have hφI : ∀ a ∈ Ideal.span {(ℓ : A₀), B.X}, B.φ a ∈ Ideal.span {(ℓ : A₀), B.X} := by
    intro a ha
    have : Ideal.span {(ℓ : A₀), B.X} ≤ (Ideal.span {(ℓ : A₀), B.X}).comap (B.φ : A₀ →+* A₀) := by
      rw [Ideal.span_le]
      rintro x (rfl | rfl)
      · show (B.φ : A₀ →+* A₀) (ℓ : A₀) ∈ Ideal.span {(ℓ : A₀), B.X}
        rw [map_natCast]
        exact Ideal.subset_span (by simp)
      · show B.φ B.X ∈ Ideal.span {(ℓ : A₀), B.X}
        obtain ⟨v, hv⟩ := B.φX
        rw [hv]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp))
    exact this ha
  exact lift_exists_first_case ℓ hℓ2 A₀ B M₀ u H jumps c hp hPhi hGX hval hcc D₀' D₁' D₂' V₀ V₁ V₂ Sq δ H₁ H₂ cl₁
    cl₂ Hf₁ Hf₂ g (Ideal.span {(ℓ : A₀), B.X}) hδ hQI hφI l1 (l3 hnt)
    (x_kills_case_a ℓ A A₀ S B Δ IB ι pr D₀ D₁ D₂ W₀ W₁ W₂ E M h M₀ H ρ₁ ρ₂ D₁' D₂' V₁ V₂ Sq.π J₁ J₂ hℓ
      hs hR hD a0 a1 a2 b0 b1 b2 c0 c1 c2 hP6 hM hH hcard hΔ d1 d2 d3 hF)
    (semilinear_case_a ℓ A₀ R B M₀ D₀' P V₀ δ u c jumps ρ κ L.t L.γR L.locA L.loc L.γl L.n L.a hGQ hδ p1 p2
      p3 p4 p5 p6 p7 p8 hcc p9 p10 p11 hj)
    hnat hc1 hc2 hinj
    (extension_case_a ℓ A A₀ S B Δ IB ι pr D₁ W₁ M₀ D₁' V₁ H₁ cl₁ Hf₁ M h H hℓ hs hR hD a1 b1 c1 hM hH hcard
      hΔ he1)
    (extension_case_a ℓ A A₀ S B Δ IB ι pr D₂ W₂ M₀ D₂' V₂ H₂ cl₂ Hf₂ M h H hℓ hs hR hD a2 b2 c2 hM hH hcard
      hΔ he2) hrat
end Formalism.RepresentationBoundsCohomology.JN
