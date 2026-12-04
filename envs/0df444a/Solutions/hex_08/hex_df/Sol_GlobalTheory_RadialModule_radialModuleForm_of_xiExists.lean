-- Prove2me | solution 1 for GlobalTheory.RadialModule.radialModuleForm_of_xiExists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:58:26.3142+00:00
-- url     : https://prove2.me/submissions/bdbea273-0dd9-4e3b-bc05-1986c1897527

import Mathlib
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_57.hex_30.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_BetaIntegrandIntegrableOfXiExists
import Definitions.hex_f6.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_RadialModuleFormOfXiExists
import Theorems.hex_3a.hex_16.Thm_GlobalTheory_RadialModule_radialBetaPos_of_xiExists
import Theorems.hex_b1.hex_cc.Thm_Formalism_FourierDecayAlt_P_bessel_function_finite_class
import Theorems.hex_8a.hex_46.Thm_Formalism_FourierDecayAlt_P_bessel_module
import Theorems.hex_60.hex_8d.Thm_Formalism_FourierDecayAlt_P_module_regularity
import Theorems.hex_d1.hex_fb.Thm_Formalism_FourierDecayAlt_P_radial_module_action
import Theorems.hex_e1.hex_cf.Thm_Formalism_FourierDecayAlt_P_radial_module_form_of_parts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
open GlobalTheory GlobalTheory.RadialModule
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.JCx2
namespace GlobalTheory.RadialModule
theorem _root_.solution (hXi : B.XiExists) : JC.RadialModuleForm :=
  radial_module_form_of_parts (radialBetaPos_of_xiExists hXi) radial_module_action bessel_function_finite_class
    bessel_module module_regularity
end GlobalTheory.RadialModule
