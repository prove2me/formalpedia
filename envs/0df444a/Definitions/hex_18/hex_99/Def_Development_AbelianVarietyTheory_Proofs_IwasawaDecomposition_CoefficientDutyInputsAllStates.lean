-- Prove2me | Definitions.hex_18.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefficientDutyInputsAllStates
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefficientDutyInputsAllStates
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T07:39:24.537062+00:00
-- url     : https://prove2.me/theorems/1899aac9-f043-5a71-bc40-5b3e0acfe9d8
-- title:
--   Coefficient Duty Inputs All States
-- statement:
--   Definitions and structural lemmas for Coefficient Duty Inputs All States, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CoefficientDutyInputsAllStates.lean

import Mathlib
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_cb.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HypothesesX
import Definitions.hex_3e.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EventuallyConjunctionMono
import Definitions.hex_79.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TypeNonzeroOfHoweUnramifiedStatement
import Definitions.hex_1a.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefficientDutyTiedAllStatesStatement
import Definitions.hex_ba.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JointCondThird
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeDefiniteUnitaryStatement
import Definitions.hex_8d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SeriesLocalOfHypothesisStatement
import Definitions.hex_71.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleAndLamUsedAllStatesStatement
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.IndefR.NX ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.PtInputsX
end GlobalTheory.PtInputsX


