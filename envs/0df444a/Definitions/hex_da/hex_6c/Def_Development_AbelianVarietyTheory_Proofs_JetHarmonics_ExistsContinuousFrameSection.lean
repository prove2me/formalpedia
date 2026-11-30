-- Prove2me | Definitions.hex_da.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsContinuousFrameSection
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsContinuousFrameSection
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T09:36:23.096266+00:00
-- url     : https://prove2.me/theorems/da6cb673-4f5b-5ce1-8329-9951454e6d5c
-- title:
--   Exists Continuous Frame Section
-- statement:
--   Definitions and structural lemmas for Exists Continuous Frame Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsContinuousFrameSection.lean

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_c4.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DensityConstantOfParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx2.DF
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
noncomputable section
namespace GlobalTheory.FrameSection
def secDiag (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (π : Equiv.Perm (Fin (r + 1))) (d0 : Fin (r + 1) → ℂ) :
    Fin (r + 1) → ℂ :=
  fun b => if π b = Fin.last r then ((Real.sqrt (Tz k r z' / Tz k r z) : ℝ) : ℂ) * d0 b else d0 b
def secKappa (k r : ℕ) (z z' : Fin (2 * r + k + 1) → ℂ) (π : Equiv.Perm (Fin (r + 1))) (d0 : Fin (r + 1) → ℂ) : ℝ :=
  Real.sqrt (1 / Real.sqrt (Tz k r z') ^ 2 -
    Real.sqrt (Tz k r z') ^ 2 / Complex.normSq (secDiag k r z z' π d0 (Fin.last r)))
def secMat (k r : ℕ) (z z' ν' : Fin (2 * r + k + 1) → ℂ) (m₀ : B.Mat k r) (π : Equiv.Perm (Fin (r + 1)))
    (d0 : Fin (r + 1) → ℂ) : B.Mat k r :=
  m₀ * smat (Hpk k r) (uB z' ν') (wB z' ν' (Real.sqrt (Tz k r z')))
    (YB π (secDiag k r z z' π d0) z' ν' (Real.sqrt (Tz k r z')) (secKappa k r z z' π d0))
variable {k r : ℕ}
end GlobalTheory.FrameSection


