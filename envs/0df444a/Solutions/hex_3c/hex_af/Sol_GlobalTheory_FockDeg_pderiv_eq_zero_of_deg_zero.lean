-- Prove2me | solution 1 for GlobalTheory.FockDeg.pderiv_eq_zero_of_deg_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:55:37.513664+00:00
-- url     : https://prove2.me/submissions/26e3b57d-23f2-4e5c-9b49-5a183d8df86a

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_3f.hex_69.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineMatrixKroneckerLeftFactorEqZeroOfIsPC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockDeg
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg MvPolynomial Matrix
variable {σ : Type}
namespace GlobalTheory.FockDeg
theorem _root_.solution {P : MvPolynomial σ ℂ} (h : P.IsHomogeneous 0) (i : σ) :
    pderiv i P = 0 := by
  have h0 : P.totalDegree = 0 := Nat.le_zero.mp h.totalDegree_le
  rw [totalDegree_eq_zero_iff_eq_C] at h0
  rw [h0, pderiv_C]
end GlobalTheory.FockDeg
