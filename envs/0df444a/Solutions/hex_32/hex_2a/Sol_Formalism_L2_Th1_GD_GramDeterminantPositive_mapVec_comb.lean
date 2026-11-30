-- Prove2me | solution 1 for Formalism.L2.Th1.GD.GramDeterminantPositive.mapVec_comb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:14:02.628773+00:00
-- url     : https://prove2.me/submissions/bd381ce8-8706-4a0e-ad08-cd9ca7930a6d

import Definitions.hex_6d.hex_b4.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementF
import Definitions.hex_06.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_MatrixFormDiagBlocksBlockEmbed
import Definitions.hex_8a.hex_e7.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_EigenCompatOf
import Theorems.hex_e1.hex_56.Thm_Formalism_L2_Th1_GD_GramDeterminantPositive_lin_apply
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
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
theorem _root_.solution {K : Type} [Field K] (ι : ℂ ≃+* K) {n : Type} [Fintype n] [DecidableEq n]
    (T : (n → ℂ) →ₗ[ℂ] (n → ℂ)) {J : Type} [Fintype J] (v : J → n → ℂ) (X : J → K) (i : n) :
    mapVec (ι : ℂ →+* K) T (fun i' => ∑ j, ι (v j i') * X j) i = ∑ j, ι (T (v j) i) * X j := by
  have hv : ∀ j, ι (T (v j) i) = ∑ i', ι (T (Pi.single i' 1) i) * ι (v j i') := fun j => by
    rw [lin_apply T (v j) i, map_sum]
    simp only [map_mul]
  unfold mapVec
  simp only [hv, RingEquiv.coe_toRingHom, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
end Formalism.L2.Th1.GD.GramDeterminantPositive
