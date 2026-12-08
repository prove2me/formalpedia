-- Prove2me | Definitions.hex_3f.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalEigenIntertwiners
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalEigenIntertwiners
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T02:09:18.37049+00:00
-- url     : https://prove2.me/theorems/3f5cff0c-d41c-5da6-a252-d0051bfb7db9
-- title:
--   Finite Dimensional Eigen Intertwiners
-- statement:
--   Definitions and structural lemmas for Finite Dimensional Eigen Intertwiners, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteDimensionalEigenIntertwiners.lean

import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCoeffOfSeparating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology
noncomputable section
namespace GlobalTheory.AutGrowth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end GlobalTheory.AutGrowth
end


