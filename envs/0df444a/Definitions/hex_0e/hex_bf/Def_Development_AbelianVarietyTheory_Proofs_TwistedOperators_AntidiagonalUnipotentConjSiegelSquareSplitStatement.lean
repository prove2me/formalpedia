-- Prove2me | Definitions.hex_0e.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AntidiagonalUnipotentConjSiegelSquareSplitStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_AntidiagonalUnipotentConjSiegelSquareSplitStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:19:34.70456+00:00
-- url     : https://prove2.me/theorems/0ebf897b-25ed-5cc3-9a83-1fade6aa391a
-- title:
--   Antidiagonal Unipotent Conj Siegel Square Split Statement
-- statement:
--   Definitions and structural lemmas for Antidiagonal Unipotent Conj Siegel Square Split Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/AntidiagonalUnipotentConjSiegelSquareSplitStatement.lean

import Mathlib
import Definitions.hex_18.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AntidiagonalUnipotentConjSiegelSquareSplit
import Mathlib
import Definitions.hex_3b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRtensOp
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_9c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBlocksMem
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzRestFunction
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix


