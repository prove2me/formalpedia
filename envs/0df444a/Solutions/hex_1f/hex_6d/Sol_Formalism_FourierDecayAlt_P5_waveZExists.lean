-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.waveZExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:55:57.554063+00:00
-- url     : https://prove2.me/submissions/98b7b152-2ae8-4260-915b-a2e3458b4655

import Definitions.hex_c8.hex_d3.Def_Formalism_HermitianCurvature_CompositeFormulaLevelZero
import Definitions.hex_68.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermMulVecMulVec
import Theorems.hex_e4.hex_0a.Thm_Formalism_FourierDecayAlt_P5_mulOp_isMulOp
import Theorems.hex_88.hex_94.Thm_P2M_RH_Formalism_FourierDecayAlt_P5_contDiff_fsv_96a9e73be49d280f
import Theorems.hex_40.hex_0b.Thm_Formalism_FourierDecayAlt_P5_contDiff_zeta
import Theorems.hex_45.hex_5c.Thm_Formalism_FourierDecayAlt_P5_zeta_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate ComplexOrder ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P5
theorem _root_.solution : WaveZExists := by
  intro Wp Wq _ _ _ _ k r z z' π π' s
  exact ⟨mulOp (π := π) (π' := π') (fun x => fsv s (zeta k r z z' x.2))
    ((contDiff_fsv s).comp (contDiff_zeta (k := k) (r := r) (z := z) (z' := z')))
    (fun x _ h hh h' hh' => by
      show fsv s (zeta k r z z' (h * x.2 * h')) = fsv s (zeta k r z z' x.2)
      rw [zeta_inv _ _ _ hh hh']), mulOp_isMulOp _ _ _⟩
end Formalism.FourierDecayAlt.P5
