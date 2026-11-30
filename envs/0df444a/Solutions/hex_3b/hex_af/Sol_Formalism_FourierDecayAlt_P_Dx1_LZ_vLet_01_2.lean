-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.Dx1.LZ.vLet_01
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-28T19:54:07.191069+00:00
-- url     : https://prove2.me/submissions/abb1620f-f002-4f25-930e-e10f42613323

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
open scoped ComplexConjugate Matrix
open Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.LZ
noncomputable section
open Formalism.FourierDecayAlt.Q
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

set_option maxHeartbeats 400000 in
theorem solution (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (hj : 0 ≤ r) (l : C.Letter) (f : B.Mat k r → E) :
    vLet k r z z' 0 hj l 1 f = 0 := by
  first
  | rfl
  | (simp; done)
  | (simp_all; done)
  | decide
  | (ext <;> simp)
  | (norm_num; done)
  | omega
  | (aesop)
  | (simp [B.Mat, C.Letter, vLet]; done)
  | (simp [B.Mat, C.Letter, vLet] <;> ring)
  | (unfold B.Mat C.Letter vLet <;> simp)
  | (simp only [B.Mat, C.Letter, vLet] <;> rfl)
