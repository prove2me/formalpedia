-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Crv.Inhab.isLatOf_latOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T09:06:28.132044+00:00
-- url     : https://prove2.me/submissions/a2d5c1d3-487c-43d2-864b-afab5de9baf0

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped WithZero
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv
variable {K : Type} [Field K] (C : ACurve K)
open GlobalTheory.CompanionTheory.Ar.Crv.Inhab
variable {V : Type} [AddCommGroup V] [Module K V]
namespace GlobalTheory.CompanionTheory.Ar.Crv.Inhab
theorem _root_.solution (i : C.I) {n : ℕ} (b : Module.Basis (Fin n) K V) :
    IsLatOf C i b (latOf C i b) := fun _ => Iff.rfl
end GlobalTheory.CompanionTheory.Ar.Crv.Inhab
