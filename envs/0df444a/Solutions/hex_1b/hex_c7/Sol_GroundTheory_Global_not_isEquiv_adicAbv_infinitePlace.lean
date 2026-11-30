-- Prove2me | solution 1 for GroundTheory.Global.not_isEquiv_adicAbv_infinitePlace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T00:09:55.381873+00:00
-- url     : https://prove2.me/submissions/e5df0eb3-3e22-4ff7-ac86-9488d0323b47

import Mathlib
import Definitions.hex_45.hex_16.Def_GroundTheory_GlobalFields_Adele_WeakApprox

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Global
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) (w : InfinitePlace K) :
    ¬ (NumberField.HeightOneSpectrum.adicAbv K v).IsEquiv w.1 := by
  intro he
  have h1 : NumberField.HeightOneSpectrum.adicAbv K v (2 : K) ≤ 1 := by
    simpa using NumberField.HeightOneSpectrum.adicAbv_natCast_le_one K v 2
  rw [he.le_one_iff] at h1
  have h2 : w.1 (2 : K) = 2 := by
    have h := w.map_natCast 2
    rw [Nat.cast_ofNat, Nat.cast_ofNat] at h
    exact h
  linarith
end GroundTheory.Global
