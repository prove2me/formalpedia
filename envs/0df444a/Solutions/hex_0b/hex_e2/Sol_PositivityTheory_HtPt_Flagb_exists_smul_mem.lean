-- Prove2me | solution 1 for PositivityTheory.HtPt.Flagb.exists_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:31:40.938892+00:00
-- url     : https://prove2.me/submissions/520a5369-8791-4ef1-9d14-adc5ab67a6b5

import Mathlib
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_cb.hex_30.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FlagbAlg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Flagb
open GlobalTheory.CompanionTheory.Ar
variable {A Ω W : Type} [CommRing A] [Field Ω] [Algebra A Ω] [AddCommGroup W] [Module Ω W] [Module A W]
  [IsScalarTower A Ω W]
namespace PositivityTheory.HtPt.Flagb
theorem _root_.solution (m : Ideal A) [hm : m.IsPrime] (R : Subring Ω)
    (hR : ∀ x ∈ R, ∃ s ∉ m, ∃ a : A, algebraMap A Ω s * x = algebraMap A Ω a) (N : Submodule A W) (w : W)
    (hw : w ∈ Submodule.span R (N : Set W)) : ∃ s ∉ m, s • w ∈ N := by
  have h1 : (1 : A) ∉ m := (Ideal.ne_top_iff_one m).1 hm.ne_top
  induction hw using Submodule.span_induction with
  | mem x hx => exact ⟨1, h1, by rwa [one_smul]⟩
  | zero => exact ⟨1, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨s, hs, hx⟩ := hx
    obtain ⟨u, hu, hy⟩ := hy
    refine ⟨s * u, fun h => (hm.mem_or_mem h).elim hs hu, ?_⟩
    rw [smul_add]
    refine N.add_mem ?_ ?_
    · rw [mul_comm, mul_smul]; exact N.smul_mem _ hx
    · rw [mul_smul]; exact N.smul_mem _ hy
  | smul c x _ hx =>
    obtain ⟨s, hs, hx⟩ := hx
    obtain ⟨u, hu, a, ha⟩ := hR c c.2
    refine ⟨u * s, fun h => (hm.mem_or_mem h).elim hu hs, ?_⟩
    have : (u * s) • c • x = a • s • x := by
      show (u * s) • (c : Ω) • x = _
      rw [← algebraMap_smul Ω (u * s), ← algebraMap_smul Ω a, ← algebraMap_smul Ω s, smul_smul, smul_smul, ← ha,
        map_mul]
      congr 1; ring
    rw [this]; exact N.smul_mem _ hx
end PositivityTheory.HtPt.Flagb
