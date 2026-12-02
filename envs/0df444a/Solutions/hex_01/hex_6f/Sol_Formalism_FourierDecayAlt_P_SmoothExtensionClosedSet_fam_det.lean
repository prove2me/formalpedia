-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet.fam_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:13:40.229785+00:00
-- url     : https://prove2.me/submissions/f22b95b5-3eb6-4034-aae1-2794b9ee467f

import Definitions.hex_3c.hex_27.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SupportPhiZeroSubset
import Definitions.hex_72.hex_fc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MajorantEstimate
import Definitions.hex_4a.hex_00.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FixedPointsGramVector
import Definitions.hex_9c.hex_1a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_IsoRightInv
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Definitions.hex_ca.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_NsqMulVecLe
import Definitions.hex_d2.hex_a6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnitaryQuotientCompactness_UnitaryWeylCompact
import Definitions.hex_2c.hex_0b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PointwiseBoundHolds
import Definitions.hex_71.hex_7a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FlagStabilizerFixesFrame
import Theorems.hex_be.hex_0c.Thm_Formalism_FourierDecayAlt_P_SmoothExtensionClosedSet_gram_eq
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_86.hex_64.Thm_Formalism_QuantumDeterminants_gGram
import Theorems.hex_ca.hex_50.Thm_PI_FrameInd_UPosW_gram_eq
import Theorems.hex_cc.hex_c9.Thm_PI_StabSplit_gram_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
open Finset Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt PI.PolynomialProperness PI.PolynomialProperness.CoreW
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
theorem _root_.solution (z z' : Fin (2 * r + k + 1) → ℂ) (hstd : C2.Std k r z z') {g : B.Mat k r}
    (hpos : C2.PosPt k r z z' g) : IsUnit (gramOf (Hpk k r) (gramVec k r z z' g)).det := by
  obtain ⟨-, ⟨hz, -⟩, ⟨hz', -⟩⟩ := hstd
  have h := gGram k r z z' hz hz' g hpos.1
  rw [gram_eq]
  refine isUnit_iff_ne_zero.mpr fun h0 => ?_
  rw [h0, mul_zero] at h
  have h2 : Gf k r z z' g = 0 := by exact_mod_cast h
  linarith [hpos.2]
end Formalism.FourierDecayAlt.P.SmoothExtensionClosedSet
