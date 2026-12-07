-- Prove2me | Definitions.hex_d5.hex_73.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalComponentOfIdelicCharacterAgreementStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalComponentOfIdelicCharacterAgreementStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T22:02:44.970278+00:00
-- url     : https://prove2.me/theorems/d5737689-6925-5ed8-b05e-7008e535c53f
-- title:
--   Local Component Of Idelic Character Agreement Statement
-- statement:
--   Definitions and structural lemmas for Local Component Of Idelic Character Agreement Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalComponentOfIdelicCharacterAgreementStatement.lean

import Mathlib
import Definitions.hex_52.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalComponentOfIdelicCharacterAgreement
import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsUniqueVec
import Definitions.hex_2f.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ExistsUnitarySupportedAtPlaceOfMulEqIdem
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


