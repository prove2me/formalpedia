-- Prove2me | solution 1 for Formalism.MainNotions.S.Pv.AmpDDPf.measurable_mStab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:52:07.596169+00:00
-- url     : https://prove2.me/submissions/becf5f4b-bd11-4002-a18e-6cda800ad677

import Definitions.hex_cb.hex_fb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_InPairOfStab
import Definitions.hex_7c.hex_be.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_SigmaFiniteOfWeight

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Pv Formalism.MainNotions.S.Pv.AmpDDPf
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace Formalism.MainNotions.S.Pv.AmpDDPf
theorem _root_.solution (γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    Measurable (mStab (k := k) (r := r) γ) := by
  unfold mStab stabAct
  have c1 : Continuous (fun q : PairSp k r × Mt k r => (Matrix.of.symm (of q.2 * of q.1.1.2) : Mt k r)) :=
    continuous_snd.matrix_mul continuous_fst.fst.snd
  have c2 : Continuous (fun q : PairSp k r × Mt k r =>
      (Matrix.of.symm (γ⁻¹ * of q.2 * γ * of q.1.2.2) : Mt k r)) :=
    ((continuous_const.matrix_mul continuous_snd).matrix_mul continuous_const).matrix_mul
      continuous_fst.snd.snd
  exact (measurable_fst.fst.fst.prodMk c1.measurable).prodMk (measurable_fst.snd.fst.prodMk c2.measurable)
end Formalism.MainNotions.S.Pv.AmpDDPf
