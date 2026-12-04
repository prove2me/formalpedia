-- Prove2me | Definitions.hex_75.hex_d6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRPHPhaseSec
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRPHPhaseSec
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T12:51:11.022389+00:00
-- url     : https://prove2.me/theorems/75d67728-97e4-5eb9-92e4-9b7b79d493c0
-- title:
--   Cut JAPRPHPhase Sec
-- statement:
--   Definitions and structural lemmas for Cut JAPRPHPhase Sec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJAPRPHPhaseSec.lean

import Definitions.hex_7e.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRPhaseCut
import Definitions.hex_ae.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAPRDatumConst
import Theorems.hex_85.hex_ca.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_block

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q NumberField
open scoped ComplexConjugate Matrix
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH
noncomputable section
namespace PS
open Formalism.FourierDecayAlt.B2 Formalism.FourierDecayAlt.P.SettingConstruction Formalism.FourierDecayAlt.P.TwoByOneBlock Formalism.FourierDecayAlt.P.TheSec Formalism.FourierDecayAlt.P.TheSecStab
def eM (θ : ℝ) : ℂ := Complex.exp (-((θ : ℂ) * Complex.I))
def eP (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
section block
variable {k : ℕ}
def D1 (k : ℕ) (θ : ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := Matrix.diagonal fun j => if j = 0 then eM θ else 1
def D2 (k : ℕ) (θ : ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  Matrix.diagonal fun j => if j = Fin.last k then 1 else eM θ
def hA (k : ℕ) (a : Fin (k + 1) → ℂ) (T : ℝ) (θ : ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  gA k a T * D1 k θ * (gA k a T)⁻¹
def hB (k : ℕ) (b : Fin (k + 1) → ℂ) (T' : ℝ) (θ : ℝ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  (gB k b T')⁻¹ * D2 k θ * gB k b T'
end block
end PS
end
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Rep.Core.TC.PR.PH


