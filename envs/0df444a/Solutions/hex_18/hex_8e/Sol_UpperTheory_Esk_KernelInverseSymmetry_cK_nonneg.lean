-- Prove2me | solution 1 for UpperTheory.Esk.KernelInverseSymmetry.cK_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:30:27.860796+00:00
-- url     : https://prove2.me/submissions/80e564da-6b97-4c8d-840c-410e25d058eb

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_89.hex_9c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelInverseSymmetry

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
open UpperTheory UpperTheory.Esk UpperTheory.Esk.KernelInverseSymmetry
open UpperTheory.Esk
variable {F I Gf : Type} [Field F] [Group Gf] [Fintype I] (D : Dat F I Gf)
namespace UpperTheory.Esk.KernelInverseSymmetry
theorem _root_.solution (k : I → ℕ) (hk : ∀ v, 4 ≤ k v) : 0 ≤ cK k :=
  Finset.prod_nonneg fun v _ => div_nonneg (by
    have h : (4 : ℝ) ≤ k v := by exact_mod_cast hk v
    linarith) (by positivity)
end UpperTheory.Esk.KernelInverseSymmetry
