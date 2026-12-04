-- Prove2me | Definitions.hex_d8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MeanLogCovolumeConjugateLatticesEqStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MeanLogCovolumeConjugateLatticesEqStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:03:40.52509+00:00
-- url     : https://prove2.me/theorems/d8e4c0bf-1499-5320-8d83-9245a44085f8
-- title:
--   Mean Log Covolume Conjugate Lattices Eq Statement
-- statement:
--   Definitions and structural lemmas for Mean Log Covolume Conjugate Lattices Eq Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MeanLogCovolumeConjugateLatticesEqStatement.lean

import Mathlib
import Definitions.hex_62.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MeanLogCovolumeConjugateLatticesEq
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_19.hex_65.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LatticeIntegralCoordinates
import Definitions.hex_b9.hex_5d.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_SignedLogMeans
import Definitions.hex_a0.hex_99.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ClassMeanPeriods
import Definitions.hex_43.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_EquidistributedConjugates
import Definitions.hex_7f.hex_f5.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_JacobiThetaHalfCharacteristic
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_ThetaConstantWeber
import Definitions.hex_cf.hex_fc.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PeriodLatticeAgreement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric GlobalTheory.Glob.IntegralWittCoefficients GlobalTheory.IndefiniteRowSideFullHecke


