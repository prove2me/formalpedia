-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx2.Adj.isAdj_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T11:38:29.935183+00:00
-- url     : https://prove2.me/submissions/f45ad459-09c4-4c80-bfd6-594ab2422bd2

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Definitions.hex_45.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WordStatementsAllHold
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_f4.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Interlace
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Theorems.hex_ec.hex_74.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_test_add
import Theorems.hex_65.hex_d4.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_inner_add_left_alt
import Theorems.hex_71.hex_05.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_inner_add_right_alt
import Theorems.hex_85.hex_e7.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_add_fst
import Theorems.hex_95.hex_6f.Thm_Formalism_FourierDecayAlt_P_MAx2_Adj_add_snd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx2 Formalism.FourierDecayAlt.P.MAx2.Adj
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable {r : ℕ} {TT : ℝ}
namespace Formalism.FourierDecayAlt.P.MAx2.Adj
theorem _root_.solution {a b : (anQ r TT).Pr} (ha : IsAdj a) (hb : IsAdj b) : IsAdj (a + b) :=
  ⟨fun f hf => by rw [add_fst]; exact test_add (ha.1 f hf) (hb.1 f hf),
    fun g hg => by rw [add_snd]; exact test_add (ha.2.1 g hg) (hb.2.1 g hg),
    fun f hf g hg =>
      calc ip0 ((a + b).1 f) g = ip0 (a.1 f + b.1 f) g := rfl
        _ = ip0 (a.1 f) g + ip0 (b.1 f) g := inner_add_left_alt (ha.1 f hf) (hb.1 f hf) g
        _ = ip0 f (a.2.unop g) + ip0 f (b.2.unop g) :=
          congrArg₂ (· + ·) (ha.2.2 f hf g hg) (hb.2.2 f hf g hg)
        _ = ip0 f (a.2.unop g + b.2.unop g) := (inner_add_right_alt hf _ _).symm
        _ = ip0 f ((a + b).2.unop g) := rfl⟩
end Formalism.FourierDecayAlt.P.MAx2.Adj
