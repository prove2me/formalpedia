-- Prove2me | solution 1 for GlobalTheory.ScalarPoin.norm_det_of_isUpq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:53:42.68248+00:00
-- url     : https://prove2.me/submissions/0636e11f-c6b2-45cf-91f0-df4f3a38bf33

import Mathlib
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QSPow
import Definitions.hex_f8.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_SumBoundStatementPfA
import Definitions.hex_8a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormScalarPoincareDetRatioLactLeOne
import Theorems.hex_a3.hex_c9.Thm_GlobalTheory_ScalarPoin_normSq_det_of_isUpq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst GlobalTheory.ScalarPoin MeasureTheory
open GlobalTheory GlobalTheory.ScalarPoin
open Matrix
noncomputable section
namespace GlobalTheory.ScalarPoin
theorem _root_.solution {p q : ℕ} {g : Matrix (Fin p ⊕ Fin q) (Fin p ⊕ Fin q) ℂ} (h : IsUpq g) :
    ‖g.det‖ = 1 := by
  have h1 := normSq_det_of_isUpq h
  rw [Complex.normSq_eq_norm_sq] at h1
  have h0 := norm_nonneg g.det
  nlinarith
end GlobalTheory.ScalarPoin
