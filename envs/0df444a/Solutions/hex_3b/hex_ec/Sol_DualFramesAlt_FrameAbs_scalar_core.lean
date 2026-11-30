-- Prove2me | solution 1 for DualFramesAlt.FrameAbs.scalar_core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T16:24:08.446963+00:00
-- url     : https://prove2.me/submissions/42fdc7c4-6beb-4483-a687-276e05cd2303

import Mathlib
import Definitions.hex_db.hex_52.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaO
import Definitions.hex_aa.hex_be.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaJ
import Definitions.hex_88.hex_c4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaI
import Definitions.hex_bb.hex_3f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaB
import Definitions.hex_8e.hex_16.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrameAbs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.FrameAbs
open Matrix
variable {A : Type*} [CommRing A] {d : ℕ}
variable {σ : A →+* A} {π : A} {ev : ℕ → A}
namespace DualFramesAlt.FrameAbs
theorem _root_.solution (hσ : ∀ a : A, σ a - a ∈ (Ideal.span {π} : Ideal A))
    (hσπ : ∀ y : ℕ, σ (π ^ y) - (ev y + 1) * π ^ y ∈ (Ideal.span {π ^ (y + 1)} : Ideal A))
    (y : ℕ) (b : A) : ∃ r : A, σ (π ^ y * b) - π ^ y * b = π ^ y * (ev y * b + π * r) := by
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp (hσπ y)
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (hσ b)
  refine ⟨(ev y + 1) * s + t * b + t * s * π, ?_⟩
  have e1 : σ (π ^ y) = (ev y + 1) * π ^ y + t * π ^ (y + 1) := by rw [ht]; ring
  have e2 : σ b = b + s * π := by rw [hs]; ring
  rw [map_mul, e1, e2]; ring
end DualFramesAlt.FrameAbs
