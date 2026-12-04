-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.BStar.actA_fm_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:22:30.833213+00:00
-- url     : https://prove2.me/submissions/f5d71a87-2dff-4d67-8a67-844fa446271e

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_a4.hex_eb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJABStar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.BStar
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.P.MAx2.Adj Formalism.FourierDecayAlt.P.MAx1.An MeasureTheory
open scoped ComplexConjugate
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.CutMP.JA.BStar
theorem _root_.solution {b : A P (DQ P)} {β : M.Ty P → M.Ty P → (DQ P).R}
    (hβ : ∀ π π', b π π' = (DQ P).fnP (β π π') (cjD P (β π π'))) (V : M.Ty P → SmQ P.r P.TT) (π : M.Ty P)
    (q : Qp P.r P.TT) : evQ P (actA P b V π) q = ∑ π', evD P q (β π π') * evQ P (V π') q := by
  show evD P q (∑ π', (b π π').1 (V π')) = ∑ π', evD P q (β π π') * evD P q (V π')
  rw [map_sum]
  refine Finset.sum_congr rfl fun π' _ => ?_
  rw [hβ π π']
  rfl
end Formalism.FourierDecayAlt.P.CutMP.JA.BStar
