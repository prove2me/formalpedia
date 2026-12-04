-- Prove2me | Definitions.hex_29.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjugateSplitPlaceUnitaryLocEqTransposeInvStatement
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjugateSplitPlaceUnitaryLocEqTransposeInvStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T00:48:04.439806+00:00
-- url     : https://prove2.me/theorems/2934ce65-d16b-5329-8791-27f99e8b75ae
-- title:
--   Conjugate Split Place Unitary Loc Eq Transpose Inv Statement
-- statement:
--   Definitions and structural lemmas for Conjugate Split Place Unitary Loc Eq Transpose Inv Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConjugateSplitPlaceUnitaryLocEqTransposeInvStatement.lean

import Mathlib
import Definitions.hex_e7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjugateSplitPlaceUnitaryLocEqTransposeInv
import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValLeOneOfMemKO
import Definitions.hex_21.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConjSPV
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin GlobalTheory.BlockType GlobalTheory.SplitWeil
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


