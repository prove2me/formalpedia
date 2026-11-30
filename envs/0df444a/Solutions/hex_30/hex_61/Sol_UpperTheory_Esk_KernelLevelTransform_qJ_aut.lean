-- Prove2me | solution 1 for UpperTheory.Esk.KernelLevelTransform.qJ_aut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:14:18.804445+00:00
-- url     : https://prove2.me/submissions/72bfcc65-0e3b-4f94-bb7e-840734620117

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_26.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_AutomorphyFactorScalarMatrix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelLevelTransform
open UpperTheory.Esk Classical
set_option linter.unusedSectionVars false
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.KernelLevelTransform
theorem _root_.solution (hB : B1b) (k : I → ℕ) (γ g : GL (Fin 2) F) (z w : X I) :
    qq k (D.act γ z) (D.act (γ * g) w) * D.J k (γ * g) w = D.J k γ z * (qq k z (D.act g w) * D.J k g w) := by
  unfold qq Dat.J
  simp only [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun v _ => ?_
  change q1 (k v) (D.r v γ • z v) (D.r v (γ * g) • w v) * j1 (k v) (D.r v (γ * g)) (w v) =
    j1 (k v) (D.r v γ) (z v) * (q1 (k v) (z v) (D.r v g • w v) * j1 (k v) (D.r v g) (w v))
  rw [map_mul, mul_smul, hB.1, ← mul_assoc, hB.2.2.1, mul_assoc]
end UpperTheory.Esk.KernelLevelTransform
