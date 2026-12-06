-- Prove2me | Definitions.hex_3f.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorNormalisesSchroedingerOperatorStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorNormalisesSchroedingerOperatorStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T23:06:17.91365+00:00
-- url     : https://prove2.me/theorems/3f38c623-d6e0-5d3a-af0d-337a1a26e1af
-- title:
--   Local Weil Operator Normalises Schroedinger Operator Statement
-- statement:
--   Definitions and structural lemmas for Local Weil Operator Normalises Schroedinger Operator Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalWeilOperatorNormalisesSchroedingerOperatorStatement.lean

import Mathlib
import Definitions.hex_4f.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorNormalisesSchroedingerOperator
import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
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


