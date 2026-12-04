-- Prove2me | solution 1 for GroundTheory.PAdicHodge.ACris.not_mem_maximalIdeal_sq_of_span_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:31:11.89088+00:00
-- url     : https://prove2.me/submissions/284fa49d-21da-4c29-9866-14713a0ac950

import Mathlib
import Definitions.hex_79.hex_3a.Def_GroundTheory_PAdicHodge_WAKummerEps
import Definitions.hex_4a.hex_6d.Def_GroundTheory_PAdicHodge_FundamentalSeqLog
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Definitions.hex_2d.hex_ee.Def_GroundTheory_PAdicHodge_ACrisFrobFixed
import Definitions.hex_2d.hex_07.Def_GroundTheory_PAdicHodge_WAKummerLog

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open _root_.WittVector IsLocalRing
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.ACris
variable {p : ℕ} [hp : Fact p.Prime]
local notation "𝒪" => normInteger ℂ_[p]
local notation "𝒪♭" => PreTilt (normInteger ℂ_[p]) p
local notation "θ" => fontaineTheta (normInteger ℂ_[p]) p
local notation "𝔸" => Localization.Away (p : AInf ℂ_[p] p)
local notation "𝔭" => Ideal.span {(p : ACris ℂ_[p] p)}
omit hp
namespace GroundTheory.PAdicHodge.ACris
theorem _root_.solution {R : Type*} [CommRing R] [IsDomain R] [IsLocalRing R]
    {t : R} (ht : maximalIdeal R = Ideal.span {t}) (ht0 : t ≠ 0) : t ∉ maximalIdeal R ^ 2 := by
  intro h
  rw [ht, Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h
  obtain ⟨c, hc⟩ := h
  have h1 : t * (c * t) = t * 1 := by
    rw [mul_one]
    calc t * (c * t) = c * t ^ 2 := by ring
      _ = t := hc
  have h2 := mul_left_cancel₀ ht0 h1
  have htm : t ∈ maximalIdeal R := by rw [ht]; exact Ideal.mem_span_singleton_self t
  exact (IsLocalRing.mem_maximalIdeal t).1 htm ⟨⟨t, c, by rw [mul_comm]; exact h2, h2⟩, rfl⟩
end GroundTheory.PAdicHodge.ACris
