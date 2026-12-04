-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.germ_parts_compact_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:59:22.983531+00:00
-- url     : https://prove2.me/submissions/55f60f85-dbb1-4245-9015-3914ab713f2f

import Definitions.hex_37.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermLocalOfFibres
import Definitions.hex_69.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FmSmulLeft
import Definitions.hex_ea.hex_c8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveLocBOf
import Definitions.hex_cd.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBBLiftV
import Definitions.hex_64.hex_fb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCLoc
import Definitions.hex_ec.hex_52.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PsiNegBetaL
import Definitions.hex_fe.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositivityBoundOfActual
import Definitions.hex_d7.hex_2c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBJoint
import Definitions.hex_4e.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermPartsCompactSupport
import Theorems.hex_7c.hex_b2.Thm_Formalism_FourierDecayAlt_P_GermFibreKernels_germPartsC_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace Formalism.FourierDecayAlt.P
theorem _root_.solution :
    Formalism.FourierDecayAlt.P.GermFibreKernels.KerContB → Formalism.FourierDecayAlt.P.GermFibreKernels.GermRateB → Formalism.FourierDecayAlt.P5.ThmPActualCpt → Formalism.FourierDecayAlt.P.PBASM.GermPartsC :=
  Formalism.FourierDecayAlt.P.GermFibreKernels.germPartsC_of
end Formalism.FourierDecayAlt.P
