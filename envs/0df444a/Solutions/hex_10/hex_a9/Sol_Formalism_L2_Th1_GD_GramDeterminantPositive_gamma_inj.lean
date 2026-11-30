-- Prove2me | solution 1 for Formalism.L2.Th1.GD.GramDeterminantPositive.gamma_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:13:52.636053+00:00
-- url     : https://prove2.me/submissions/b0ecac15-936e-45c7-9930-7cb6e5cd5aa2

import Definitions.hex_6d.hex_b4.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementF
import Definitions.hex_06.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_MatrixFormDiagBlocksBlockEmbed
import Definitions.hex_8a.hex_e7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_EigenCompatOf
import Theorems.hex_e1.hex_56.Thm_Formalism_L2_Th1_GD_GramDeterminantPositive_lin_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_a5.hex_83.Thm_Formalism_L2_Th1_D_GaussNormEstimates_normZ_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.H (cmL CmOK matH stdH stdLat blk4 pow4 imgLat relIdx IsIsom)
open Formalism.L2.Th1.D.GaussNormEstimates (normZ_le)
open Formalism.L2.Th1.GD.GramDeterminantPositive
open GramFrameLatticeLemmas
namespace Formalism.L2.Th1.GD.GramDeterminantPositive
theorem _root_.solution {K : Type} [Field K] (ι : ℂ ≃+* K) {Wt : Type} [Fintype Wt] [DecidableEq Wt]
    (g : (Wt → ℂ) ≃ₗ[ℂ] (Wt → ℂ)) (u : Wt → K)
    (h : ∀ w', ∑ w, ι (g.symm (Pi.single w 1) w') * u w = 0) (w : Wt) : u w = 0 := by
  have h' : ∀ w', ∑ w, g.symm (Pi.single w 1) w' * ι.symm (u w) = 0 := fun w' => by
    have h1 := congrArg ι.symm (h w')
    simpa [map_sum, map_mul] using h1
  have hz : g.symm (fun w => ι.symm (u w)) = 0 := by
    ext w'
    rw [show g.symm (fun w => ι.symm (u w)) w' =
      (g.symm : (Wt → ℂ) →ₗ[ℂ] (Wt → ℂ)) (fun w => ι.symm (u w)) w' from rfl, lin_apply]
    exact h' w'
  have h2 := congrArg (fun f => f w) (g.symm.injective (hz.trans (map_zero g.symm).symm))
  simpa using h2
end Formalism.L2.Th1.GD.GramDeterminantPositive
