-- Prove2me | solution 1 for DualFramesAlt.FrameAbs.invariants_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:35:37.458899+00:00
-- url     : https://prove2.me/submissions/10418c46-aeda-4cc3-aabe-f120d5455804

import Mathlib
import Definitions.hex_db.hex_52.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaO
import Definitions.hex_aa.hex_be.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaJ
import Definitions.hex_88.hex_c4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaI
import Definitions.hex_bb.hex_3f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CapelliComplements_FirstLemmaB
import Definitions.hex_8e.hex_16.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrameAbs
import Theorems.hex_fd.hex_1f.Thm_DualFramesAlt_FrameAbs_span_pow_mono
import Theorems.hex_58.hex_77.Thm_DualFramesAlt_FrameAbs_cancel_pow
import Theorems.hex_3b.hex_ec.Thm_DualFramesAlt_FrameAbs_scalar_core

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
variable {O : Type*} [CommRing O] [Algebra O A] {σ : A →+* A} {Γ : Matrix (Fin d) (Fin d) A}
  {π : A} {ev : ℕ → A}
namespace DualFramesAlt.FrameAbs
theorem _root_.solution (h : Hyp O σ Γ π ev) (M : ℕ) (hM : 1 ≤ M) (a : A)
    (ha : σ a - a ∈ (Ideal.span {π ^ M} : Ideal A)) :
    ∃ o : O, a - algebraMap O A o ∈ (Ideal.span {π ^ M} : Ideal A) := by
  obtain ⟨o, ho⟩ := h.hdec a
  refine ⟨o, ?_⟩
  suffices key : ∀ n, 1 ≤ n → n ≤ M → a - algebraMap O A o ∈ (Ideal.span {π ^ n} : Ideal A) from
    key M hM le_rfl
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => intro _; rw [pow_one]; exact ho
  | succ n hn ih =>
    intro hle
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp (ih (by omega))
    obtain ⟨r, hr⟩ := scalar_core h.hσ h.hσπ n b
    have ea : a = algebraMap O A o + π ^ n * b := by linear_combination -hb
    have e : σ a - a = π ^ n * (ev n * b + π * r) := by
      rw [← hr, ea, map_add, h.hO]; ring
    have hin : π ^ n * (ev n * b + π * r) ∈ (Ideal.span {π ^ (n + 1)} : Ideal A) := by
      rw [← e]; exact span_pow_mono π hle ha
    have e2 := cancel_pow h.hπ hin
    have e3 : ev n * b ∈ (Ideal.span {π} : Ideal A) := by
      have := Ideal.sub_mem _ e2 (Ideal.mul_mem_right r _ (Ideal.mem_span_singleton_self π))
      rwa [add_sub_cancel_right] at this
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton'.mp (h.hnzd n b hn e3)
    exact Ideal.mem_span_singleton'.mpr ⟨s, by rw [← hb, ← hs]; ring⟩
end DualFramesAlt.FrameAbs
