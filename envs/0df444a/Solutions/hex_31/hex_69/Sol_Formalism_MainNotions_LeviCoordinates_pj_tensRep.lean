-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.pj_tensRep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:01:50.240673+00:00
-- url     : https://prove2.me/submissions/edf7fdf6-952b-4d42-bb23-22377a047418

import Definitions.hex_b0.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjFdegAllPos
import Definitions.hex_e3.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjTrInnerPure
import Theorems.hex_c1.hex_ed.Thm_Formalism_MainNotions_LeviCoordinates_pj_tr_mul
import Theorems.hex_6d.hex_71.Thm_Formalism_MainNotions_LeviCoordinates_pj_tr_one
import Theorems.hex_49.hex_99.Thm_Formalism_MainNotions_LeviCoordinates_pj_tr_norm
import Theorems.hex_99.hex_b5.Thm_Formalism_MainNotions_LeviCoordinates_pj_tr_cont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
variable (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A)
include hX
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution : TensRep X :=
  ⟨pj_tr_mul X hX, pj_tr_one X hX, pj_tr_norm X hX, pj_tr_cont X hX⟩
end Formalism.MainNotions.LeviCoordinates
