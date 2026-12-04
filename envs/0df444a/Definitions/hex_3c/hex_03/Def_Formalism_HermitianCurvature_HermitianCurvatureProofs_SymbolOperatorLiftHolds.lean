-- Prove2me | Definitions.hex_3c.hex_03.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymbolOperatorLiftHolds
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_SymbolOperatorLiftHolds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T02:03:39.808574+00:00
-- url     : https://prove2.me/theorems/3c03229f-746d-5bf8-b1e0-e7622c76e89c
-- title:
--   Symbol Operator Lift Holds
-- statement:
--   Definitions and structural lemmas for Symbol Operator Lift Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymbolOperatorLiftHolds.lean

import Definitions.hex_38.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartEqsOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt NumberField Matrix
open scoped ContDiff
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def liftA {d o : ℕ} (a : (k : Fin (o + 1)) → (Fin k → Fin d) → (Fin d → ℝ) → ℂ) (m' : ℕ) :
    (k : Fin (m' + 1)) → (Fin k → Fin d) → (Fin d → ℝ) → ℂ :=
  fun k w x => if h : (k : ℕ) ≤ o then a ⟨k, by omega⟩ w x else 0
end
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity


