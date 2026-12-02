-- Prove2me | solution 1 for PositivityTheory.KB.StabilizationIso.baseChange_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T16:37:11.433305+00:00
-- url     : https://prove2.me/submissions/4cd2f526-246a-4d3b-8a45-41021ede6dc1

import Definitions.hex_e1.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_KStability
import Definitions.hex_89.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_DedekindSR
import Definitions.hex_39.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TensorHomCubes_GrpHComp
import Definitions.hex_a5.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_BaseChangeStability_BaseChangeBijective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory UpperTheory.V.KL
open scoped TensorProduct
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.StabilizationIso
namespace PositivityTheory.KB.StabilizationIso
theorem _root_.solution {M N : ModuleCat.{0} ℤ} (f : M ⟶ N) [IsIso f] :
    Function.Bijective (LinearMap.baseChange ℝ f.hom) := by
  have h1 : (inv f).hom ∘ₗ f.hom = LinearMap.id := by
    rw [← ModuleCat.hom_comp, IsIso.hom_inv_id, ModuleCat.hom_id]
  have h2 : f.hom ∘ₗ (inv f).hom = LinearMap.id := by
    rw [← ModuleCat.hom_comp, IsIso.inv_hom_id, ModuleCat.hom_id]
  have l1 : (LinearMap.baseChange ℝ (inv f).hom) ∘ₗ LinearMap.baseChange ℝ f.hom = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, h1, LinearMap.baseChange_id]
  have l2 : (LinearMap.baseChange ℝ f.hom) ∘ₗ LinearMap.baseChange ℝ (inv f).hom = LinearMap.id := by
    rw [← LinearMap.baseChange_comp, h2, LinearMap.baseChange_id]
  refine ⟨Function.LeftInverse.injective (g := LinearMap.baseChange ℝ (inv f).hom) fun x => ?_,
    Function.RightInverse.surjective (g := LinearMap.baseChange ℝ (inv f).hom) fun x => ?_⟩
  · simpa using LinearMap.congr_fun l1 x
  · simpa using LinearMap.congr_fun l2 x
end PositivityTheory.KB.StabilizationIso
