-- Prove2me | solution 1 for GlobalTheory.LiftPole.one_lt_re_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:10:57.670226+00:00
-- url     : https://prove2.me/submissions/0050fb37-938b-47e8-b40c-f6210e37cf6c

import Mathlib
import Definitions.hex_6d.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SimplePoleTwistedLift
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_b4.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyEqOfIsZetaCont

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LiftPole
open scoped Topology
open NumberField IsDedekindDomain Filter GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.SimplePoleTwistedLift
variable {K : Type} [Field K] [NumberField K] {T : Set (HeightOneSpectrum (𝓞 K))}
namespace GlobalTheory.LiftPole
theorem _root_.solution {t i : ℕ} (hi : i < t) {s : ℂ} (hs : ((t : ℝ) + 1) / 2 < s.re) :
    1 < (s + ((t : ℂ) - 1) / 2 - i).re := by
  have hre : (s + ((t : ℂ) - 1) / 2 - i).re = s.re + (((t : ℝ) - 1) / 2 - i) := by
    rw [show s + ((t : ℂ) - 1) / 2 - i = s + ((((t : ℝ) - 1) / 2 - i : ℝ) : ℂ) by push_cast; ring,
      Complex.add_re, Complex.ofReal_re]
  have hit : (i : ℝ) + 1 ≤ t := by exact_mod_cast hi
  rw [hre]
  linarith
end GlobalTheory.LiftPole
