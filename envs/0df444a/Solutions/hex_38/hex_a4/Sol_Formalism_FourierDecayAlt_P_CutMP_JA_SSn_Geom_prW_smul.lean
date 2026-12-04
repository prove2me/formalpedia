-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.prW_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:42:00.183758+00:00
-- url     : https://prove2.me/submissions/3cdb3aea-6ea2-4dc9-804e-fe19a5216aa1

import Definitions.hex_ed.hex_87.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomCut
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_35.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDecomposition
import Definitions.hex_11.hex_39.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LongWeylElement
import Definitions.hex_52.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomAtGq
import Theorems.hex_dc.hex_65.Thm_PI_UnitaryGroupMassFormula_GsFr_Pm_mulVec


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
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (a : ℂ) (v : Fin (2 * r + k + 1) → ℂ) :
    prW k r z (a • v) = a • prW k r z v := by
  rw [← Pm_mulVec, ← Pm_mulVec, mulVec_smul]
end Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
