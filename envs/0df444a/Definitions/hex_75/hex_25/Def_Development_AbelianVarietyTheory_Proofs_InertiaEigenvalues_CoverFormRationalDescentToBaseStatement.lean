-- Prove2me | Definitions.hex_75.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoverFormRationalDescentToBaseStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoverFormRationalDescentToBaseStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:37:36.365753+00:00
-- url     : https://prove2.me/theorems/7525ceb4-d93c-5544-97d3-83312d03f123
-- title:
--   Cover Form Rational Descent To Base Statement
-- statement:
--   Definitions and structural lemmas for Cover Form Rational Descent To Base Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CoverFormRationalDescentToBaseStatement.lean

import Mathlib
import Definitions.hex_21.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoverFormRationalDescentToBase
import Mathlib
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistSeries
import Definitions.hex_3c.hex_30.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RationalRayLevels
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
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj GlobalTheory.CoverRead
attribute [local instance] Formalism.BasicNotions.Host.cmStar


