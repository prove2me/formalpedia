-- Prove2me | solution 1 for UpperTheory.Esk.KernelInverseSymmetry.Kap_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T00:51:02.824277+00:00
-- url     : https://prove2.me/submissions/620cbe49-689e-4d32-8fb7-06c2a443a3e9

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_89.hex_9c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_KernelInverseSymmetry
import Theorems.hex_a8.hex_df.Thm_UpperTheory_Esk_KernelInverseSymmetry_Kap_smul
import Theorems.hex_4c.hex_b7.Thm_UpperTheory_Esk_KernelInverseSymmetry_Kap_symm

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
theorem _root_.solution (hB : B1b) (hBc : B1c) (k : I → ℕ) (γ : PG F) (z w : D.Xs) :
    Kap k z (γ • w : D.Xs) = Kap k w (γ⁻¹ • z : D.Xs) := by
  rw [← Kap_smul D hB k γ⁻¹ z (γ • w), inv_smul_smul]
  exact Kap_symm hBc k _ _
end UpperTheory.Esk.KernelInverseSymmetry
