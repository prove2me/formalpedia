-- Prove2me | solution 2 for GlobalTheory.ThK.Dbl.Bmp.mem_lam
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:47:35.021473+00:00
-- url     : https://prove2.me/submissions/ffa80ac5-ff1e-4211-8fbd-47b52f53cd25

import Mathlib
import Definitions.hex_93.hex_7b.Def_Development_WeilBound_ThetaLifts_LatticeBasics_MemLam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Bmp
open Matrix
variable {O K : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Field K] [Algebra O K] [IsFractionRing O K]
variable {a : O} {n d : ℕ}
omit [IsDomain O] [IsPrincipalIdealRing O] [IsFractionRing O K]
theorem solution {Y : Matrix (Fin n) (Fin d) K} : Y ∈ lam K a n d ↔ ∃ α : Matrix (Fin n) (Fin d) O, a • α.map (algebraMap O K) = Y := by 
  exact Iff.rfl
