-- Prove2me | Definitions.hex_5d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalEvaluationSchwartzBruhatImageStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalEvaluationSchwartzBruhatImageStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:55:38.619488+00:00
-- url     : https://prove2.me/theorems/5d6b0437-4c27-52d7-989d-89a177e140fe
-- title:
--   Local Evaluation Schwartz Bruhat Image Statement
-- statement:
--   Definitions and structural lemmas for Local Evaluation Schwartz Bruhat Image Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalEvaluationSchwartzBruhatImageStatement.lean

import Mathlib
import Definitions.hex_b9.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalEvaluationSchwartzBruhatImage
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_07.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneZeroInsertionLinearApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneEv


