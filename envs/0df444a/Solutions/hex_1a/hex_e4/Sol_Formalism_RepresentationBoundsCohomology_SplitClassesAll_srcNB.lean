-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.SplitClassesAll.srcNB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:42:44.555326+00:00
-- url     : https://prove2.me/submissions/4f580325-cdd5-4a8a-abc8-386a10db5380

import Definitions.hex_5b.hex_f7.Def_Formalism_WachLatticeTwists_SplitClassesAll_StatSrcNB
import Definitions.hex_4f.hex_25.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_ShortExactSequenceHolds
import Definitions.hex_7c.hex_69.Def_Formalism_WachLatticeTwists_SplitClassesAll_SplitClassesProofs_SrcNO
import Theorems.hex_cb.hex_ad.Thm_Formalism_RepresentationBoundsCohomology_JN_base_case_b
import Theorems.hex_cd.hex_91.Thm_Formalism_RepresentationBoundsCohomology_JN_extension_holds
import Theorems.hex_4b.hex_73.Thm_Formalism_RepresentationBoundsCohomology_JN_semilinear_case_b
import Theorems.hex_96.hex_81.Thm_Formalism_RepresentationBoundsCohomology_JN_short_exact_sequence_holds
import Theorems.hex_4b.hex_97.Thm_Formalism_RepresentationBoundsCohomology_JN_wach_lattice_holds


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SplitClassesAll
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2 Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JN
namespace Formalism.RepresentationBoundsCohomology.SplitClassesAll
theorem _root_.solution : StatSrcNB := by
  intro ℓ _ H₁ H₂ _ _ _ _ Hf₁ Hf₂ g e hS
  obtain ⟨A, _, _, S, ι, _, pr, D₀, D₁, D₂, _, _, _, _, _, _, _, _, _, _, _, _, W₀, W₁, W₂, E, M, h, M₀, H, u,
    jumps, R, P, ρ, κ, _, _, _, _, _, _, _, L, _, hℓ, hc, hu, hR, hD, a0, a1, a2, b0, b1, b2, c0, c1, c2, hP6,
    hM, hH, hreg, hnt, hP4, hT, hj, hGal, hrat, he⟩ := hS
  obtain ⟨V₀, V₁, V₂, Sq, v0, v1, v2, hi, hp, hX⟩ := short_exact_sequence_holds ℤ_[ℓ] A S ι pr D₀ D₁ D₂ W₀ W₁ W₂ E M h
    M₀ H hR hD a0 a1 a2 b0 b1 b2 c0 c1 c2 hP6 hM hH
  obtain ⟨cl₁, cl₂, hnat, hc1, hc2, hinj, he1, he2⟩ := hGal V₀ V₁ V₂ Sq v0 v1 v2 hi hp
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩ := base_case_b ℓ A S hℓ
  obtain ⟨l1, l2, l3⟩ := wach_lattice_holds ℓ A S ι pr D₀ W₀ M₀ V₀ hℓ v0
  have hcomp : IsAdicComplete (mI S) V₀.N := by rw [v0.1]; infer_instance
  exact ⟨A, inferInstance, inferInstance, S.base, M₀, u, S.s, H, jumps, (ι → D₀), (ι → D₁), (ι → D₂),
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    V₀, V₁, V₂, Sq, cl₁, cl₂, mI S, hcomp, q1, q2, hu ▸ q3, q4 hR, q5, q6,
    (by rw [hu]; exact q8 hc), q9, q10, l2 hreg, l1 c0, l3 hnt, hX,
    semilinear_case_b ℓ A S ι pr D₀ W₀ M₀ V₀ R P ρ κ L u jumps hR v0 hP4 hT hj, hnat, hc1, hc2, hinj,
    extension_holds ℓ A S ι pr D₁ W₁ M₀ V₁ H₁ cl₁ Hf₁ M h H hR hD v1 a1 b1 c1 hM hH he1,
    extension_holds ℓ A S ι pr D₂ W₂ M₀ V₂ H₂ cl₂ Hf₂ M h H hR hD v2 a2 b2 c2 hM hH he2, hrat, he⟩
end Formalism.RepresentationBoundsCohomology.SplitClassesAll
