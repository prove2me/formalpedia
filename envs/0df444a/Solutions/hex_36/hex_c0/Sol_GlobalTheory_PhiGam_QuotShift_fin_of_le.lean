-- Prove2me | solution 1 for GlobalTheory.PhiGam.QuotShift.fin_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:23:26.027932+00:00
-- url     : https://prove2.me/submissions/cb45a0c1-914a-49b7-8823-bd03e2af55df

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_a7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenEigenMultiplicityQuotientAdditiveChain
import Definitions.hex_00.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CloseVectorNeZero
import Definitions.hex_e2.hex_93.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NabBijectiveWindow
import Definitions.hex_67.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientMultiplicityShiftLatticeQuotient

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.QuotShift
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
variable {k U : Type} [Field k] [AddCommGroup U] [Module k U]
namespace GlobalTheory.PhiGam.QuotShift
theorem _root_.solution {A B C : Submodule k U} (h : C ≤ B) (hf : FiniteDimensional k (A.map C.mkQ)) :
    FiniteDimensional k (A.map B.mkQ) := by
  have : A.map B.mkQ = (A.map C.mkQ).map (Submodule.factor h) := by
    rw [← Submodule.map_comp]; rfl
  rw [this]; infer_instance
end GlobalTheory.PhiGam.QuotShift
