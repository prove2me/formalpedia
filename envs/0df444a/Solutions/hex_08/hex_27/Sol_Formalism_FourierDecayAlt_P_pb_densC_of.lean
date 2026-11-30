-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.pb_densC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T11:42:33.920148+00:00
-- url     : https://prove2.me/submissions/47a6d5c3-1147-499f-a82b-8b60cf8636b8

import Definitions.hex_4d.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KloostermanDensity
import Definitions.hex_c4.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DensityConstantOfParts
import Theorems.hex_43.hex_52.Thm_Formalism_FourierDecayAlt_P_PBJ_density_constant_of_parts
import Theorems.hex_75.hex_63.Thm_Formalism_FourierDecayAlt_P_kloosterman_density


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution (hPZ : Formalism.FourierDecayAlt.KB.PhiZero) (hBV : PBJ.BigCellVan) : Formalism.FourierDecayAlt.KB.DensC :=
  PBJ.density_constant_of_parts hPZ kloosterman_density hBV
end Formalism.FourierDecayAlt.P
