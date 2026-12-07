-- Prove2me | solution 2 for Formalism.DworkPowerSeriesWeights.bnxM_false
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:36:39.202229+00:00
-- url     : https://prove2.me/submissions/92933d66-9d8a-4dc0-a4d3-96e0ed915e40

import Definitions.hex_e3.hex_27.Def_Formalism_GaussJetBounds_GenLogInverse
import Definitions.hex_86.hex_9b.Def_Formalism_FormalGroupWitt_WeightInvariance
import Definitions.hex_94.hex_af.Def_Formalism_GaussJetBounds_GaussJetProofs_SwappedParitySeriesBinomialForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
universe u
open Formalism Formalism.DworkPowerSeriesWeights
open MvPowerSeries Formalism.IncomingBounds
variable {K : Type u} [Field K] {d : ℕ} [NeZero d]
theorem solution (n : ZMod d →₀ ℕ) (k : ZMod d → ℕ) (s : ZMod d) : bnxM n k (false, s) = k s := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
