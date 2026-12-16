-- Prove2me | Definitions.hex_63.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevJCosetsOfFurther
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevJCosetsOfFurther
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:05:56.036427+00:00
-- url     : https://prove2.me/theorems/637f6aa3-787c-5cf8-9ce8-f46d77038372
-- title:
--   Exists Lev JCosets Of Further
-- statement:
--   Definitions and structural lemmas for Exists Lev JCosets Of Further, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLevJCosetsOfFurther.lean

import Mathlib
import Definitions.hex_a9.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartWiden
import Definitions.hex_1d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReGLMemLevelVL
import Definitions.hex_53.hex_10.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtRec
import Definitions.hex_19.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistPlacesPrimeToLevelAndTypePrimes
import Definitions.hex_b4.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StepBeforeClNonempty
import Definitions.hex_4b.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartLevOffType
import Definitions.hex_67.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RedMLevJ
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open scoped TensorProduct
namespace GlobalTheory.Mem.Col2.TwistLevel
end GlobalTheory.Mem.Col2.TwistLevel
end


