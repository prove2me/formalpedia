-- Prove2me | Definitions.hex_32.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymbolOperatorFieldHolds
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_SymbolOperatorFieldHolds
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T00:49:16.738891+00:00
-- url     : https://prove2.me/theorems/32f0c3ff-0dbb-534d-b157-5ac48c09e795
-- title:
--   Symbol Operator Field Holds
-- statement:
--   Definitions and structural lemmas for Symbol Operator Field Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/SymbolOperatorFieldHolds.lean

import Definitions.hex_38.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartEqsOfParts
import Theorems.hex_d8.hex_63.Thm_CCRuleCW_LieW_tail
import Theorems.hex_3c.hex_10.Thm_Formalism_FourierDecayAlt_P_Mx3_ord
import Theorems.hex_48.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx4_ord
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext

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
namespace SymbolOperatorExtension
variable {d : ℕ}
def ext (S : SOp d) (n : ℕ) (w : Fin n → Fin d) : (Fin d → ℝ) → ℂ :=
  if h : n < S.ord + 1 then S.a ⟨n, h⟩ w else fun _ => 0
def cD (S : SOp d) (V : (Fin d → ℝ) → (Fin d → ℝ)) (n : ℕ) (w : Fin n → Fin d) (x : Fin d → ℝ) : ℂ :=
  fderiv ℝ (ext S n w) x (V x)
def cE (S : SOp d) (V : (Fin d → ℝ) → (Fin d → ℝ)) : (n : ℕ) → (Fin n → Fin d) → (Fin d → ℝ) → ℂ
  | 0, _, _ => 0
  | n + 1, w, x => ext S n (Fin.tail w) x * ((V x (w 0) : ℝ) : ℂ)
def fieldOp (S : SOp d) (V : (Fin d → ℝ) → (Fin d → ℝ)) : SOp d :=
  ⟨S.ord + 1, fun k w x => cD S V k w x + cE S V k w x⟩
end SymbolOperatorExtension
end
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity


