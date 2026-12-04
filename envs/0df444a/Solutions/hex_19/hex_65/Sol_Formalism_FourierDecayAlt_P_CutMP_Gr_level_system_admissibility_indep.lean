-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.Gr.level_system_admissibility_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:20:45.455329+00:00
-- url     : https://prove2.me/submissions/513d4f48-45c0-4662-9569-c81889a1b034

import Definitions.hex_32.hex_42.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutRegFFName
import Definitions.hex_b8.hex_36.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGraded
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt MeasureTheory NumberField
open scoped ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gr
noncomputable section
namespace Formalism.FourierDecayAlt.P.CutMP.Gr
theorem _root_.solution (P : M.Par) (l : ℕ) (L : R.LevelData (MA.A P (MA.DQ P)) P.r)
    (j j' : M.Ty P → MA.SmQ P.r P.TT) (lam : Fin (P.k + 2 * P.r + 1) → ℝ) (α β Lb : ℝ) (c : LE.Cut) (N : ℕ)
    (w : List (Bool × ℝ)) :
    ((MA.sysQ P l L j lam α β Lb c N).admitted w ↔ (MA.sysQ P l L j' lam α β Lb c N).admitted w) ∧
      (MA.sysQ P l L j lam α β Lb c N).size w = (MA.sysQ P l L j' lam α β Lb c N).size w :=
  ⟨Iff.rfl, rfl⟩
end Formalism.FourierDecayAlt.P.CutMP.Gr
