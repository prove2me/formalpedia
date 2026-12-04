-- Prove2me | solution 1 for GlobalTheory.JSW.MirSemi.locSpan_continuous_moderate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:21:40.988796+00:00
-- url     : https://prove2.me/submissions/cc545b15-3804-49e6-b41e-f1e642ff678b

import Definitions.hex_30.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerInfMemLocSpan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_06.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KerInfIntegrableOfMemRspan
import Definitions.hex_09.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactUniformBound
import Definitions.hex_ed.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormModerateGrowthCompact
import Theorems.hex_67.hex_f6.Thm_GlobalTheory_JSW_MirSemi_IsLocModerate_bound_of_isCompact
import Theorems.hex_26.hex_b7.Thm_GlobalTheory_JSW_MirSemi_locSpan_le_regSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Filter Matrix
open NumberField IsDedekindDomain GlobalTheory.CuspRep Formalism.UG GlobalTheory.LFun Matrix MeasureTheory
namespace GlobalTheory.JSW.MirSemi
theorem _root_.solution :
    ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (S : Finset (HeightOneSpectrum (𝓞 E)))
      (π : CuspSub E a) (φ : Sm E a), φ ∈ π.V → ∀ F ∈ GlobalTheory.JSW.MirSemi.locSpan S φ.1, Continuous F ∧
        ∀ K : Set (GA E a), IsCompact K → ∃ (C : ℝ) (N : ℕ), ∀ g ∈ K, ∀ y : GL (Fin a) (Cinf E),
          ‖F (g * infGL E a y)‖ ≤ C * height y ^ N := by
  intro E _ _ _ a S π φ hφ F hF
  have hG := GlobalTheory.JSW.MirSemi.locSpan_le_regSpan hφ S hF
  refine ⟨hG.2.1, fun K hK => ?_⟩
  obtain ⟨C, N, -, h⟩ := hG.2.2.bound_of_isCompact hK
  exact ⟨C, N, h⟩
end GlobalTheory.JSW.MirSemi
