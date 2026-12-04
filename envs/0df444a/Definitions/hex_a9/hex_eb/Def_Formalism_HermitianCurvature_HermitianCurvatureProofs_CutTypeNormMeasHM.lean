-- Prove2me | Definitions.hex_a9.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeasHM
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeasHM
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T15:46:07.247659+00:00
-- url     : https://prove2.me/theorems/a9eb6179-5bfc-5f95-9f59-81e025b66f7d
-- title:
--   Cut Type Norm Meas HM
-- statement:
--   Definitions and structural lemmas for Cut Type Norm Meas HM, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutTypeNormMeasHM.lean

import Definitions.hex_aa.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutTypeNormMeas
import Definitions.hex_95.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsCompactZetaLe
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.CutBP.TNM.HM
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants MeasureTheory Matrix
open Formalism.FourierDecayAlt.P5.HerB
noncomputable section
variable {k r : ℕ}
section house
def pW (k r : ℕ) (z u : Fin (2 * r + k + 1) → ℂ) : Fin (2 * r + k + 1) → ℂ := D.prW k r z u
def aC (k r : ℕ) (z e u : Fin (2 * r + k + 1) → ℂ) : ℂ := herm (Hpk k r) (pW k r z u) e
def nR (k r : ℕ) (z u : Fin (2 * r + k + 1) → ℂ) : ℝ := Real.sqrt (herm (Hpk k r) (pW k r z u) (pW k r z u)).re
def sC (k r : ℕ) (z e u : Fin (2 * r + k + 1) → ℂ) : ℂ :=
  if aC k r z e u = 0 then (nR k r z u : ℂ) else (nR k r z u : ℂ) * (aC k r z e u / (‖aC k r z e u‖ : ℂ))
def vH (k r : ℕ) (z e u : Fin (2 * r + k + 1) → ℂ) : Fin (2 * r + k + 1) → ℂ := pW k r z u - sC k r z e u • e
def hh (k r : ℕ) (z e u : Fin (2 * r + k + 1) → ℂ) : B.Mat k r :=
  if (herm (Hpk k r) (vH k r z e u) (vH k r z e u)).re = 0 then 1
  else Formalism.FourierDecayAlt.P.TwoByOneBlock.qrefl (Hpk k r) (vH k r z e u)
    ((-2 / (herm (Hpk k r) (vH k r z e u) (vH k r z e u)).re : ℝ) : ℂ)
variable {k r : ℕ} {z e : Fin (2 * r + k + 1) → ℂ}
end house
section apply
variable {k r : ℕ} {z e : Fin (2 * r + k + 1) → ℂ}
end apply
section meas
variable {k r : ℕ}
end meas
end
end Formalism.FourierDecayAlt.P.CutBP.TNM.HM


