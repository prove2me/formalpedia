-- Prove2me | Definitions.hex_94.hex_85.Def_MTightCornerChenFocalTail
-- name    : MTightCornerChenFocalTail
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:17:54.778708+00:00
-- url     : https://prove2.me/theorems/94850b8f-f3a7-5831-9b5a-5246a0fc1c20
-- title:
--   Matroid prophet module Submission.TightCorner.ChenFocalTail
-- statement:
--   Module `Submission.TightCorner.ChenFocalTail` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenFocalTail.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_7a.hex_99.Def_MTightCornerChenRoleFamily
import Definitions.hex_43.hex_9c.Def_MTightCornerGhostTail

/-! Instantiate the frozen-family estimate with the actual chronological-family
certificate, including all realizable residuals at every threshold. -/

namespace TightCorner
open OAI.MatroidProphet OAI.MatroidProphet.Pivots MeasureTheory Finset

theorem chen_fixed_family_mean {n k : ℕ} {a : ℤ} {e : Fin 2}
    (M : Matroid (Fin n)) (hE : M.E = Set.univ) (fallback : Fin n)
    (F : ℤ → Set (Fin n)) (L : ParityWindow a e → Set (Fin n))
    (label : Fin k → Fin n) (hl : Function.Injective label) (Y : Finset (Fin k)) :
    uniformAverage (softErr (chenFixedRoleFamily M F L label Y)) ≤ ((alpha : ℝ) * k + ((bY : ℝ) + toll) * Y.card + 1) / (d : ℝ) := by
  obtain ⟨vfun, cfun, ha⟩ := chenFixedRoleFamily_affine M hE fallback F L label hl Y
  refine soft_mean _ Y (frozen_moment Y _ ?_ vfun cfun ha)
  intro r R hR
  have h := (mem_chenFixedRoleFamily M F L label Y r R).mp hR
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end TightCorner


