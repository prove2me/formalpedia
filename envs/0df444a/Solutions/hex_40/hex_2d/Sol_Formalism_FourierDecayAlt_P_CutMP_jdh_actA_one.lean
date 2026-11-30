-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.jdh_actA_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:32:25.766301+00:00
-- url     : https://prove2.me/submissions/1a024a8d-8ff8-49d9-97e5-5851f9ddb6b8

import Definitions.hex_9a.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJD
import Definitions.hex_45.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGaugeCut
import Definitions.hex_b3.hex_a3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJDHat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP
open NumberField
noncomputable section
variable (P : M.Par)
namespace Formalism.FourierDecayAlt.P.CutMP
theorem _root_.solution (f : M.Ty P → MA.SmQ P.r P.TT) : MA.actA P 1 f = f := by
  funext π
  show ∑ π', ((1 : MA.A P (MA.DQ P)) π π').1 (f π') = f π
  rw [Finset.sum_eq_single π (fun π' _ h => by rw [Matrix.one_apply_ne (Ne.symm h)]; rfl)
    (fun h => absurd (Finset.mem_univ π) h), Matrix.one_apply_eq]
  rfl
end Formalism.FourierDecayAlt.P.CutMP
