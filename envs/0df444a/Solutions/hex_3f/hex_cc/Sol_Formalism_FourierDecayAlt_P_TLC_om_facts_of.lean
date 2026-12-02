-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLC.om_facts_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:25:17.557999+00:00
-- url     : https://prove2.me/submissions/636dd455-617e-4658-ad7f-ef3ea66cde1d

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_f1.hex_5f.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_BlockMinorAbsoluteOfExplicit
import Definitions.hex_f0.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HomogeneityNaturalDegree
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
import Definitions.hex_f0.hex_bf.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_BFCell
import Definitions.hex_54.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OmpCofLPd
import Definitions.hex_a5.hex_5d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InvMulVecOfFixedVector
import Theorems.hex_23.hex_37.Thm_Formalism_FourierDecayAlt_P_TLC_om_norm
import Theorems.hex_d2.hex_f6.Thm_Formalism_FourierDecayAlt_P_TLC_om_equiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLC
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL
open scoped ComplexConjugate
noncomputable section
variable {k r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLC
theorem _root_.solution (h1 : OmPolyP) (h4 : OmCellP) : OmFacts := by
  intro k r Wp Wq _ _ _ _ _ Bs B0 hB
  exact ⟨h1 k r Wp Wq Bs B0 hB, fun g hg => om_norm Bs hB hg,
    fun p hp g hg => om_equiv Bs hB p hp hg.1, h4 k r Wp Wq Bs B0 hB⟩
end Formalism.FourierDecayAlt.P.TLC
