-- Prove2me | solution 1 for Formalism.IndefR.SchurOrthogonalityAlt.expS_entry_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:19:12.089253+00:00
-- url     : https://prove2.me/submissions/00cd57f5-70ad-4493-b61a-2d1ccba11a19

import Definitions.hex_0f.hex_3b.Def_Formalism_LocalToGlobal_IndefiniteReal_SchurOrthogonality
import Definitions.hex_38.hex_6a.Def_Formalism_LocalToGlobal_IndefiniteReal_DKerHasCompactSupport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult
open Filter Topology Set Metric
open scoped ContDiff TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.SchurOrthogonalityAlt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PI.UpqRep PI.KFinSmoothW
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]
open scoped Matrix.Norms.Operator
namespace Formalism.IndefR.SchurOrthogonalityAlt
theorem _root_.solution (Z : Matrix (Fin n) (Fin n) ℂ) (t : ℝ) (i j : Fin n) :
    HasDerivAt (fun u : ℝ => (NormedSpace.exp (u • Z)) i j) ((NormedSpace.exp (t • Z) * Z) i j) t := by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) Z t
  let L : Matrix (Fin n) (Fin n) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  exact L.hasFDerivAt.comp_hasDerivAt t h
end Formalism.IndefR.SchurOrthogonalityAlt
