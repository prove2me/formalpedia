-- Prove2me | Definitions.hex_af.hex_43.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumDependsOnlyAtBadPlacesMatrixStep
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumDependsOnlyAtBadPlacesMatrixStep
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T09:15:24.318333+00:00
-- url     : https://prove2.me/theorems/af43a9c3-bb59-5b27-9172-a85d6403aea9
-- title:
--   Finite Datum Depends Only At Bad Places Matrix Step
-- statement:
--   Definitions and structural lemmas for Finite Datum Depends Only At Bad Places Matrix Step, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FiniteDatumDependsOnlyAtBadPlacesMatrixStep.lean

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_79.hex_be.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMoveRight
import Definitions.hex_b2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalizedLatticeEqOfAdelicMatricesAgreeAtPlaceStatement
import Definitions.hex_50.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartFunctionalEqOfAgreeUnderLevelPrimeStatement
import Definitions.hex_f3.hex_74.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChainChartFramesBadPrimeCongruentOneOfAdelicAgreStatement
import Definitions.hex_5e.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CongruentOneMemStepLevelLevelCharEqOneStatement
import Definitions.hex_17.hex_81.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalCharDetEqOneOfCongrOneModPowStatement
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
open Formalism.UG (bc prV)
noncomputable section
namespace GlobalTheory.AwayMat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.AwayMat


