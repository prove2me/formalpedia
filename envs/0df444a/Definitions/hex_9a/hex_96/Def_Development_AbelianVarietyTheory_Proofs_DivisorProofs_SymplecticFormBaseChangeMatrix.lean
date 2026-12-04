-- Prove2me | Definitions.hex_9a.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormBaseChangeMatrix
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormBaseChangeMatrix
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T15:44:42.153374+00:00
-- url     : https://prove2.me/theorems/9a96c5e4-86fa-552c-a328-5ee9a736495b
-- title:
--   Symplectic Form Base Change Matrix
-- statement:
--   Definitions and structural lemmas for Symplectic Form Base Change Matrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymplecticFormBaseChangeMatrix.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
namespace GlobalTheory
end GlobalTheory


