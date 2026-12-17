-- Prove2me | Definitions.hex_89.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedDescentIntegralFormsTowerCover
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedDescentIntegralFormsTowerCover
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:24:35.855585+00:00
-- url     : https://prove2.me/theorems/89b6356e-3f5f-5ed0-b59b-58cba27ca70d
-- title:
--   Unramified Descent Integral Forms Tower Cover
-- statement:
--   Definitions and structural lemmas for Unramified Descent Integral Forms Tower Cover, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/UnramifiedDescentIntegralFormsTowerCover.lean

import Mathlib
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistSeries
import Definitions.hex_3c.hex_30.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RationalRayLevels
import Definitions.hex_75.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoverFormRationalDescentToBaseStatement
import Definitions.hex_03.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedDescentIntegralFormsOnePlaceStatement
import Definitions.hex_be.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GlueIntegralDecompositionsOverRationalPrimeStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.DescIntRoad
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
  Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.CoverRead
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.DescIntRoad


