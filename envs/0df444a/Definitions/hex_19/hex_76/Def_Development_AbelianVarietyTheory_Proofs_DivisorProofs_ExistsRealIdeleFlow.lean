-- Prove2me | Definitions.hex_19.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealIdeleFlow
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealIdeleFlow
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T03:14:50.987845+00:00
-- url     : https://prove2.me/theorems/197633c2-302d-597e-86e2-b7421b8b45e9
-- title:
--   Exists Real Idele Flow
-- statement:
--   Definitions and structural lemmas for Exists Real Idele Flow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRealIdeleFlow.lean

import Mathlib
import Definitions.hex_a9.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactSpaceAxis
import Definitions.hex_86.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EisensteinResidueLine_af037336095268b2
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.StdPar GlobalTheory.ResLine
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.ResLine
end GlobalTheory.ResLine


