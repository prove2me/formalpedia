-- Prove2me | solution 1 for GlobalTheory.IsoTriv.LinChange.derivAt0_sumG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:26:15.593215+00:00
-- url     : https://prove2.me/submissions/c2a27ff6-c3dc-4d06-ab62-00171b2ecd92

import Mathlib
import Definitions.hex_18.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MvIsIntMapMap
import Definitions.hex_3d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivAt0EqSumOfSubset
import Definitions.hex_82.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalGroupOperatorDepthMulDisjointColumns
import Definitions.hex_21.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChgPfTP
import Definitions.hex_46.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstCoeffOperatorLinearSubstitutionProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IsoTriv GlobalTheory.IsoTriv.LinChange
open MvPowerSeries GlobalTheory.FGDepth
variable {K : Type} [Field K] {σ : Type}
namespace GlobalTheory.IsoTriv.LinChange
theorem _root_.solution {κ : Type} (s : Finset κ) (P : MvPolynomial σ K) (f : κ → MvPowerSeries σ K) :
    derivAt0 P (∑ i ∈ s, f i) = ∑ i ∈ s, derivAt0 P (f i) := by
  unfold derivAt0
  simp_rw [map_sum, Finset.mul_sum]
  exact Finset.sum_comm
end GlobalTheory.IsoTriv.LinChange
