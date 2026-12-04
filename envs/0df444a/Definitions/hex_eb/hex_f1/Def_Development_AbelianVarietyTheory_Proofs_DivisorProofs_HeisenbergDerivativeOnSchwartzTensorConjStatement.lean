-- Prove2me | Definitions.hex_eb.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergDerivativeOnSchwartzTensorConjStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergDerivativeOnSchwartzTensorConjStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T17:16:55.645114+00:00
-- url     : https://prove2.me/theorems/ebf141a9-105d-51fc-b0a8-e212311d5cb7
-- title:
--   Heisenberg Derivative On Schwartz Tensor Conj Statement
-- statement:
--   Definitions and structural lemmas for Heisenberg Derivative On Schwartz Tensor Conj Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergDerivativeOnSchwartzTensorConjStatement.lean

import Mathlib
import Definitions.hex_3c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergDerivativeOnSchwartzTensorConj
import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_17.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DblCol
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Matrix Classical
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift GlobalTheory.RealLift.Dbl


