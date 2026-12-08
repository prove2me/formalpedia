-- Prove2me | solution 2 for Formalism.MainNotions.LeviCoordinates.cn_hL_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:16:33.647598+00:00
-- url     : https://prove2.me/submissions/08770a51-eeeb-439f-937b-5f5e8f4e949e

import Definitions.hex_97.hex_a4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurableSetReg
import Definitions.hex_c0.hex_de.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_CnMeasurablePsi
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
theorem solution (f j : ℕ) (ts : ℝ) : Measurable (cn_hL f j ts) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold cn_hL; first | fun_prop | continuity | measurability | simp_all | aesop)
