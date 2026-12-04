-- Prove2me | Definitions.hex_8c.hex_77.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_InfiniteFiniteFactorization
-- name    : Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_InfiniteFiniteFactorization
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T10:19:45.459917+00:00
-- url     : https://prove2.me/theorems/8c77e50d-26fb-56a9-88e5-80cad7299a1f
-- title:
--   Infinite Finite Factorization
-- statement:
--   Definitions and structural lemmas for Infinite Finite Factorization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/SmoothVectorEstimates/InfiniteFiniteFactorization.lean

import Definitions.hex_67.hex_f9.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_WhittakerVanishingImpliesZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter BoundedContinuousFunction
open GlobalTheory.CuspGeneric GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.LFun Formalism.UG Formalism.L2.Host
namespace PositivityTheory.jumpWindows
namespace InfiniteFiniteFactorization
open Classical
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
end InfiniteFiniteFactorization
end PositivityTheory.jumpWindows
end


