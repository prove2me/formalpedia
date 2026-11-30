-- Prove2me | Definitions.hex_1f.hex_da.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HermExpHasDeriv
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_HermExpHasDeriv
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:30:31.941733+00:00
-- url     : https://prove2.me/theorems/1fdac179-14d7-5477-a423-0105de045e85
-- title:
--   Herm Exp Has Deriv
-- statement:
--   Definitions and structural lemmas for Herm Exp Has Deriv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/HermExpHasDeriv.lean

import Mathlib
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
open Formalism.REAL (qdet GlRel IsHW)
open Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.QrD
noncomputable section
namespace GlobalTheory.TensorDualDifferential
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def hermLin {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ) (v w : Fin n → ℂ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] ℂ where
  toFun M := herm H (M *ᵥ v) w
  map_add' M N := by simp [herm, Matrix.add_mulVec, Matrix.mulVec_add]
  map_smul' c M := by simp [herm, Matrix.smul_mulVec, Matrix.mulVec_smul]
end GlobalTheory.TensorDualDifferential


