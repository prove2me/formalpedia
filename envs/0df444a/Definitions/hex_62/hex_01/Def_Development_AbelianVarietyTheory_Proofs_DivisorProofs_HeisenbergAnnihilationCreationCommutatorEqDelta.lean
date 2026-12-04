-- Prove2me | Definitions.hex_62.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergAnnihilationCreationCommutatorEqDelta
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergAnnihilationCreationCommutatorEqDelta
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T16:32:01.000355+00:00
-- url     : https://prove2.me/theorems/6201e6d8-c0cf-5356-a1a0-71be323efd54
-- title:
--   Heisenberg Annihilation Creation Commutator Eq Delta
-- statement:
--   Definitions and structural lemmas for Heisenberg Annihilation Creation Commutator Eq Delta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeisenbergAnnihilationCreationCommutatorEqDelta.lean

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_e2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Classical GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
namespace GlobalTheory.CCRFock.CommDM
open GlobalTheory.CCRFock
end GlobalTheory.CCRFock.CommDM


