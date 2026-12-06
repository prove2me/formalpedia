-- Prove2me | Definitions.hex_bb.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergMatrixPreservesFormStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergMatrixPreservesFormStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:41:15.703373+00:00
-- url     : https://prove2.me/theorems/bb2d783f-1558-5338-97cd-f7e590c0dcc7
-- title:
--   Heisenberg Matrix Preserves Form Statement
-- statement:
--   Definitions and structural lemmas for Heisenberg Matrix Preserves Form Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergMatrixPreservesFormStatement.lean

import Mathlib
import Definitions.hex_88.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergMatrixPreservesForm
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmatMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnipMass


