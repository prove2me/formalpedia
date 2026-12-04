-- Prove2me | Definitions.hex_21.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceSymplecticFormUnitaryGroupActionInvariantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceSymplecticFormUnitaryGroupActionInvariantStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T18:23:23.238073+00:00
-- url     : https://prove2.me/theorems/21ee3678-234a-5317-aab9-e6e7d7e6165e
-- title:
--   Trace Symplectic Form Unitary Group Action Invariant Statement
-- statement:
--   Definitions and structural lemmas for Trace Symplectic Form Unitary Group Action Invariant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceSymplecticFormUnitaryGroupActionInvariantStatement.lean

import Mathlib
import Definitions.hex_17.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceSymplecticFormUnitaryGroupActionInvariant
import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_e0.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromColsMemLatDbl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc GlobalTheory.DblVacEigen
open scoped TensorProduct Matrix


