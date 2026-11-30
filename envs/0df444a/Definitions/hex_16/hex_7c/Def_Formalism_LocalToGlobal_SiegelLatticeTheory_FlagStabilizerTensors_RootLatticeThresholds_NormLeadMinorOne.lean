-- Prove2me | Definitions.hex_16.hex_7c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormLeadMinorOne
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_NormLeadMinorOne
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:13:34.717048+00:00
-- url     : https://prove2.me/theorems/167c7ad5-df5e-58bf-8c37-91f8d9c22c0e
-- title:
--   Norm Lead Minor One
-- statement:
--   Definitions and structural lemmas for Norm Lead Minor One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/NormLeadMinorOne.lean

import Mathlib
import Definitions.hex_4b.hex_99.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PtCellUniq
import Definitions.hex_a7.hex_dc.Def_Formalism_HermitianCurvature_StatementC
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace Formalism.L2.SG.Pf.Carrier.WtDet
variable {N : ℕ}
section Lists
variable {K : Type*} [Field K]
open Formalism.L2.SG.PtCell
end Lists
section Weights
def FA (k r : ℕ) (GG : ℝ) : ℕ → List (ℂ × ℕ) → ℝ
  | _, [] => 1
  | b, (c, s) :: R => (if b + s - 1 = r + 1 ∧ s = 1 then GG ^ (k - 1)
      else ‖c‖ ^ (2 * (s : ℤ) * (Formalism.FourierDecayAlt.C.Mlev k r (b + s - 1) + s - 3))) * FA k r GG (b + s) R
def FH (r : ℕ) : ℕ → List (ℂ × ℕ) → ℝ
  | _, [] => 1
  | b, (c, s) :: R => ‖c‖ ^ (2 * s * (2 * (r + 1 - (b + s - 1)) + s - 1)) * FH r (b + s) R
end Weights
end Formalism.L2.SG.Pf.Carrier.WtDet


