-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.Additive.exists_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:46:19.366124+00:00
-- url     : https://prove2.me/submissions/ff5a2ced-3830-448f-a65b-58dce6931e6c

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_76.hex_fb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsSupported
import Definitions.hex_e2.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeakApproximationIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology NumberField.mixedEmbedding
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.Additive
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.PlaneSA.Additive
theorem _root_.solution : ∃ B : ℝ≥0, ∀ f : InfinitePlace F → ℝ≥0, B ≤ ∏ w, f w ^ w.mult →
    ∃ a : 𝓞 F, a ≠ 0 ∧ ∀ w : InfinitePlace F, w (a : F) < f w := by
  have hc : convexBodyLTFactor F ≠ 0 := convexBodyLTFactor_ne_zero F
  have hm := (minkowskiBound_lt_top F 1).ne
  obtain ⟨m, hm'⟩ : ∃ m : ℝ≥0, minkowskiBound F 1 = m := ⟨_, (ENNReal.coe_toNNReal hm).symm⟩
  refine ⟨m / convexBodyLTFactor F + 1, fun f hf => ?_⟩
  apply exists_ne_zero_mem_ringOfIntegers_lt F
  rw [convexBodyLT_volume, hm', ← ENNReal.coe_mul, ENNReal.coe_lt_coe]
  have hpos : 0 < convexBodyLTFactor F := pos_iff_ne_zero.2 hc
  calc m < m + convexBodyLTFactor F := lt_add_of_pos_right _ hpos
    _ = convexBodyLTFactor F * (m / convexBodyLTFactor F + 1) := by
        generalize convexBodyLTFactor F = c at hc
        field_simp
    _ ≤ _ := mul_le_mul_right hf _
end GlobalTheory.CompanionTheory.PlaneSA.Additive
