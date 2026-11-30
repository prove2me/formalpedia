-- Prove2me | solution 1 for PositivityTheory.HtPt.Twomega.cong_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:35:45.385923+00:00
-- url     : https://prove2.me/submissions/e77a0dd6-01df-4a68-9452-fc60a2c3be99

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_fc.hex_8b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Twomega

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twomega
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT
variable {p : ℕ} {O : Type} [CommRing O] {M : Type} [AddCommGroup M] [Module O M]
namespace PositivityTheory.HtPt.Twomega
theorem _root_.solution {ι : Type} [Finite ι] (b : Module.Basis ι O M) (n : ℕ) (w w' : M) :
    (∃ u : M, w' = w + (p ^ n) • u) ↔ ∀ i, (p : O) ^ n ∣ b.equivFun w' i - b.equivFun w i := by
  constructor
  · rintro ⟨u, rfl⟩ i
    refine ⟨b.equivFun u i, ?_⟩
    rw [map_add, map_nsmul, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow, add_sub_cancel_left]
  · intro h
    choose c hc using h
    refine ⟨b.equivFun.symm c, b.equivFun.injective (funext fun i => ?_)⟩
    rw [map_add, map_nsmul, Pi.add_apply, Pi.smul_apply, nsmul_eq_mul, Nat.cast_pow,
      LinearEquiv.apply_symm_apply, ← hc, add_sub_cancel]
end PositivityTheory.HtPt.Twomega
