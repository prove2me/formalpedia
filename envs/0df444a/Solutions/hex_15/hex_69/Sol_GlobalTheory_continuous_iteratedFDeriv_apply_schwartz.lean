-- Prove2me | solution 1 for GlobalTheory.continuous_iteratedFDeriv_apply_schwartz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:50:21.99251+00:00
-- url     : https://prove2.me/submissions/2fb1b3a5-175b-45f1-8ac5-f78f53214767

import Mathlib
import Definitions.hex_88.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzContinuousAtOfPointwiseOfBounded
import Definitions.hex_23.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FourierModulatedSchwartzBoundsStatement
import Definitions.hex_43.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFourierSuperpositionStatement
import Definitions.hex_c9.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedFDerivWeightedIntegralStatement
import Definitions.hex_d2.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyPairingIntegralCommuteStatement
import Definitions.hex_8f.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TemperedFunctionalVanishMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (n : ℕ) (x : V) :
    Continuous (fun f : SchwartzMap V ℂ => iteratedFDeriv ℝ n f x) := by
  let L : SchwartzMap V ℂ →ₗ[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => V) ℂ :=
    { toFun := fun f => iteratedFDeriv ℝ n f x
      map_add' := fun f g => iteratedFDeriv_add_apply ((f.smooth n).contDiffAt) ((g.smooth n).contDiffAt)
      map_smul' := fun c f => by
        simpa using iteratedFDeriv_const_smul_apply (𝕜 := ℝ) (a := c) ((f.smooth n).contDiffAt) }
  have : Continuous L := by
    refine Seminorm.cont_withSeminorms_normedSpace _ (schwartz_withSeminorms ℝ V ℂ) L ⟨{(0, n)}, 1, fun f => ?_⟩
    simp only [Seminorm.comp_apply, coe_normSeminorm, Finset.sup_singleton, one_smul]
    simpa [L] using SchwartzMap.le_seminorm ℝ 0 n f x
  exact this
end GlobalTheory
