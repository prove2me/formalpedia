-- Prove2me | Definitions.hex_f9.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_WordInductionOfPartsHolds
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_WordInductionOfPartsHolds
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T01:23:13.214027+00:00
-- url     : https://prove2.me/theorems/f9886422-46d0-513c-84c3-b2804272841c
-- title:
--   Word Induction Of Parts Holds
-- statement:
--   Definitions and structural lemmas for Word Induction Of Parts Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/WordInduction/WordInductionOfPartsHolds.lean

import Definitions.hex_e4.hex_b4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WordInduction_BasePointSmoothAndMem
import Definitions.hex_d9.hex_50.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixTranspose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff ComplexConjugate Matrix
noncomputable section
namespace Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
section es
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] {s : Set P}
def ES {m n : Type} (f : P → Matrix m n ℂ) (s : Set P) : Prop := ∀ a b, ContDiffOn ℝ ∞ (fun x => f x a b) s
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end es
section x0
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end x0
end Formalism.FourierDecayAlt.P.LevelPointCoordinates.WordIndPf


