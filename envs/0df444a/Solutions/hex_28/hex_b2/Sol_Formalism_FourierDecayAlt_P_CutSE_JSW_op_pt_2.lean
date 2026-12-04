-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.CutSE.JSW.op_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:15:27.962484+00:00
-- url     : https://prove2.me/submissions/fc14e5bf-3fa8-4860-ae2d-8b6c0df4663f

import Definitions.hex_df.hex_2a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSliceCut
import Definitions.hex_e4.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FsvMulFsvNeg
import Definitions.hex_a2.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEJSWordNF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE Formalism.FourierDecayAlt.P.CutSE.JSW
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.CutSE.JSW
theorem _root_.solution (X : ActualOps k r z z' π π') (l : Fin r) (i : Fin 6) (Ψ : RadSp k r z z' π π') (p : Fin r → ℂ)
    (g : Mx k r) : (X.op l i Ψ : Fn k r (Wq →L[ℂ] Wp)) p g =
      opL l i (fun c' => (Ψ : Fn k r (Wq →L[ℂ] Wp)) c' g) p := by
  rw [X.op_apply]; rfl
end Formalism.FourierDecayAlt.P.CutSE.JSW
