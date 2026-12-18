-- Prove2me | Definitions.hex_c1.hex_43.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SatakeLifts_LiftSatUPf
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SatakeLifts_LiftSatUPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T11:37:19.482271+00:00
-- url     : https://prove2.me/theorems/c143d009-4d97-5277-94ce-c09a08a4ac4f
-- title:
--   Lift Sat UPf
-- statement:
--   Definitions and structural lemmas for Lift Sat UPf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/SatakeLifts/LiftSatUPf.lean

import Mathlib
import Definitions.hex_32.hex_d1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_SatakeLifts_CompUnit
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_cd.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUniqueSplitPlaceComponentDefiniteUnitaryStatement
import Definitions.hex_04.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeCharUnrAtUnderOfCompNormUnramified
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ValuativeRel Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.CuspRep UpperTheory.Gal.TP.Loc
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


