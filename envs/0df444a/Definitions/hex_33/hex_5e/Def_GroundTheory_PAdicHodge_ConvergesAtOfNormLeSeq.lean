-- Prove2me | Definitions.hex_33.hex_5e.Def_GroundTheory_PAdicHodge_ConvergesAtOfNormLeSeq
-- name    : GroundTheory_PAdicHodge_ConvergesAtOfNormLeSeq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T05:32:14.735233+00:00
-- url     : https://prove2.me/theorems/335e0576-fad1-5339-9580-5bc6df514dfc
-- title:
--   Converges At Of Norm Le Seq
-- statement:
--   Definitions and structural lemmas for Converges At Of Norm Le Seq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/ConvergesAtOfNormLeSeq.lean

import Mathlib
import Definitions.hex_0e.hex_c2.Def_GroundTheory_PAdicHodge_ExtRobbaRoot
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
set_option linter.unusedSectionVars false
namespace GroundTheory.PAdicHodge
namespace TeichLift
open Laurent Filter Topology UniformSpace Polynomial
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable [IsAlgClosed L] {ρ0 : Set.Ioo (0 : ℝ) 1}
section Iterate
variable [IsAlgClosed L] {ρ0 : Set.Ioo (0 : ℝ) 1} {x : T.RobbaExt ρ0} {r : ℝ}
structure GoodPt (x : T.RobbaExt ρ0) (r : ℝ) (h : 0 < r ∧ r < ρ0) where

  η : T.int
  hη : T.IsPrimOne η
  hrad : T.ptRad η = r
  hlt : ‖T.ptEval hη (hrad.trans_le h.2.le) x‖ < T.extNorm ρ0 ⟨r, h.1, h.2.le⟩ x
variable (h : 0 < r ∧ r < ρ0)
end Iterate
section Limit
variable [IsAlgClosed L] [CompleteSpace L] {ρ0 : Set.Ioo (0 : ℝ) 1} {x : T.RobbaExt ρ0} {r : ℝ}
  (h : 0 < r ∧ r < ρ0)
end Limit
end TeichLift
end GroundTheory.PAdicHodge


