-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.phD_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:42:00.600588+00:00
-- url     : https://prove2.me/submissions/99562f61-bf5a-4d75-8ca8-dc8569034d1e

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_35.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDecomposition
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Matrix Formalism.REAL Formalism.QuantumDeterminants PI.UnitaryGroupMassFormula.GsFr
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
theorem _root_.solution {c : Fin r → ℂ} (hc : ∀ a, c a ≠ 0) : ‖phD c‖ = 1 := by
  have hP : (∏ i, c i) ≠ 0 := Finset.prod_ne_zero_iff.2 fun a _ => hc a
  unfold phD
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
  exact div_self (norm_ne_zero_iff.2 hP)
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
