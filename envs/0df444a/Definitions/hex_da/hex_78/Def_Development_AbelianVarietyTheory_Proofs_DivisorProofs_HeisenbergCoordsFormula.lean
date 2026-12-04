-- Prove2me | Definitions.hex_da.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCoordsFormula
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCoordsFormula
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T02:08:24.610984+00:00
-- url     : https://prove2.me/theorems/da78f3b2-a6ac-5b46-a732-c412f21faafd
-- title:
--   Heisenberg Coords Formula
-- statement:
--   Definitions and structural lemmas for Heisenberg Coords Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergCoordsFormula.lean

import Mathlib
import Definitions.hex_cf.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisZero
import Definitions.hex_76.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsPreserveGramMatrixStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.QhtUnip
namespace GlobalTheory.QhtUnip
end GlobalTheory.QhtUnip


