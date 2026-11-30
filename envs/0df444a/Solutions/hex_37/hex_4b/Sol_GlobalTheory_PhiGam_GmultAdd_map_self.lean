-- Prove2me | solution 1 for GlobalTheory.PhiGam.GmultAdd.map_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:00:32.318213+00:00
-- url     : https://prove2.me/submissions/f531c85f-2bde-494f-a870-c4332f409290

import Mathlib
import Definitions.hex_5d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PowerSeriesOneAddConstMulXMulInv
import Definitions.hex_a7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenEigenMultiplicityQuotientAdditiveChain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PhiGam
open scoped LaurentSeries PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.PhiGam GlobalTheory.PhiGam.GmultAdd
variable {k U : Type} [Field k] [AddCommGroup U] [Module k U]
namespace GlobalTheory.PhiGam.GmultAdd
theorem _root_.solution (S : Submodule k U) : S.map S.mkQ = ⊥ := by
  simp
end GlobalTheory.PhiGam.GmultAdd
