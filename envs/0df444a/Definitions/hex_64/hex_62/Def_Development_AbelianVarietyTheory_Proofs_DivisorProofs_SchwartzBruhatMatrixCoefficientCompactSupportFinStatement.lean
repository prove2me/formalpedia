-- Prove2me | Definitions.hex_64.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatMatrixCoefficientCompactSupportFinStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatMatrixCoefficientCompactSupportFinStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T17:46:38.253319+00:00
-- url     : https://prove2.me/theorems/64621625-5cf2-5d85-a080-5b8ab36db22a
-- title:
--   Schwartz Bruhat Matrix Coefficient Compact Support Fin Statement
-- statement:
--   Definitions and structural lemmas for Schwartz Bruhat Matrix Coefficient Compact Support Fin Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzBruhatMatrixCoefficientCompactSupportFinStatement.lean

import Mathlib
import Definitions.hex_b4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatMatrixCoefficientCompactSupportFin
import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_34.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLagrAt
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix GlobalTheory.VacAny
open MeasureTheory


