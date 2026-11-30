-- Prove2me | solution 1 for GlobalTheory.SympUnivGroup.skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:48:32.509724+00:00
-- url     : https://prove2.me/submissions/cc8bd72e-bb2d-439d-9055-38acf01fefe5

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_c5.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsMoreLast
import Definitions.hex_b2.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealAdd
import Definitions.hex_05.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsFurtherAlt
import Definitions.hex_31.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapOfRealOne
import Definitions.hex_cb.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelActionIsMulAction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.SympUnivGroup
variable {g : ℕ}
variable {A B C D : Matrix (Fin g) (Fin g) ℂ}
namespace GlobalTheory.SympUnivGroup
theorem _root_.solution (h1 : Aᵀ * C = Cᵀ * A) (h2 : Bᵀ * D = Dᵀ * B) (h3 : Aᵀ * D - Cᵀ * B = 1)
    (Y Z : Matrix (Fin g) (Fin g) ℂ) :
    (Y * Cᵀ + Dᵀ) * (A * Z + B) - (Y * Aᵀ + Bᵀ) * (C * Z + D) = Z - Y := by
  have h3' : Dᵀ * A - Bᵀ * C = 1 := by
    have := congrArg Matrix.transpose h3
    simpa [transpose_sub, transpose_mul] using this
  have e : (Y * Cᵀ + Dᵀ) * (A * Z + B) - (Y * Aᵀ + Bᵀ) * (C * Z + D) =
      Y * (Cᵀ * A - Aᵀ * C) * Z - Y * (Aᵀ * D - Cᵀ * B) + (Dᵀ * A - Bᵀ * C) * Z +
        (Dᵀ * B - Bᵀ * D) := by noncomm_ring
  rw [e, h1, h2, h3, h3']
  noncomm_ring
end GlobalTheory.SympUnivGroup
