-- Prove2me | Definitions.hex_f2.hex_06.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyExistsDoubleCosetAntiInvolutionUnitaryStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyExistsDoubleCosetAntiInvolutionUnitaryStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T16:34:50.588277+00:00
-- url     : https://prove2.me/theorems/f20615ec-06ad-5175-83d9-af0228f9b764
-- title:
--   Eventually Exists Double Coset Anti Involution Unitary Statement
-- statement:
--   Definitions and structural lemmas for Eventually Exists Double Coset Anti Involution Unitary Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EventuallyExistsDoubleCosetAntiInvolutionUnitaryStatement.lean

import Mathlib
import Definitions.hex_e0.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyExistsDoubleCosetAntiInvolutionUnitary
import Definitions.hex_9a.hex_ab.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsFactorisationCuspidal
import Definitions.hex_fa.hex_40.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_FlathTensorProduct
import Definitions.hex_96.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_UnitaryIrreducibleAdmissible
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField Filter GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AdelicU GlobalTheory.AutMult
open GlobalTheory.PRep (IsAdmissible fixed)


