-- Prove2me | solution 1 for GlobalTheory.Harm.card_le_card_add_finrank_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T21:51:08.959601+00:00
-- url     : https://prove2.me/submissions/9933b0a4-8cd1-42b9-a0bf-7d798d621f2f

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_e1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsMinorProdEqSmulColActBasePoly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Module
open GlobalTheory GlobalTheory.Harm
variable {K : Type*} [Field K] {κ ι ι' : Type*} [Fintype κ]
namespace GlobalTheory.Harm
theorem _root_.solution [Fintype ι] (ε : ι → κ → K) :
    Fintype.card κ ≤ Fintype.card ι + finrank K (LinearMap.ker (Matrix.of ε).mulVecLin) := by
  have h1 := (Matrix.of ε).mulVecLin.finrank_range_add_finrank_ker
  have h2 := (LinearMap.range (Matrix.of ε).mulVecLin).finrank_le
  rw [finrank_fintype_fun_eq_card] at h1 h2
  omega
end GlobalTheory.Harm
