-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol.det_ne_zero_of_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:37:42.793887+00:00
-- url     : https://prove2.me/submissions/1ab29fd7-db15-4609-8849-fbb765f78be6

import Mathlib
import Definitions.hex_5d.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FundamentalDomainRiemannForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol
namespace GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol
theorem _root_.solution {g : ℕ} {Hm : Matrix (Fin g) (Fin g) ℂ}
    (hpos : ∀ z : Fin g → ℂ, z ≠ 0 → 0 < (z ⬝ᵥ Hm.mulVec (star z)).re) : Hm.det ≠ 0 := by
  intro h
  obtain ⟨v, hv, hmv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have hz : star v ≠ 0 := by simpa using hv
  have := hpos (star v) hz
  simp [hmv] at this
end GlobalTheory.CompanionTheory.Ar.Sl.SelfDualCovol
