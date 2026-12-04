-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CmpZeroPf.lieW_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:45:34.050484+00:00
-- url     : https://prove2.me/submissions/eaef7f26-49c0-4755-aaf0-1db7905e86a5

import Definitions.hex_38.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChartEqsOfParts
import Definitions.hex_ce.hex_db.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HermSumRight
import Definitions.hex_8f.hex_c1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerFixesTailCoords
import Definitions.hex_89.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactZeroHolds
import Theorems.hex_ae.hex_aa.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_CmpZeroPf_lie_fix
import Theorems.hex_f4.hex_e8.Thm_Formalism_FourierDecayAlt_P_CutMP_SmoothTransferRegularity_LieSplitPf_lieHpk_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexOrder
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CmpZeroPf
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CmpZeroPf
theorem _root_.solution {z : Fin (2 * r + k + 1) → ℂ} {X : B.Mat k r} (hX : X ∈ JfS.lieOf (UWset k r z)) :
    B.inLie k r X ∧ (∀ a : Fin r, X *ᵥ bvec (eI k r a) = 0 ∧ X *ᵥ bvec (esI k r a) = 0) ∧ X *ᵥ z = 0 := by
  refine ⟨?_, fun a => ⟨?_, ?_⟩, ?_⟩
  · have := LieSplitPf.lieHpk_of (k := k) (r := r) (X := X) (fun t => (hX t).1)
    exact this
  · exact lie_fix (fun t => ((hX t).2.1 a).1)
  · exact lie_fix (fun t => ((hX t).2.1 a).2)
  · exact lie_fix (fun t => (hX t).2.2)
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.CmpZeroPf
