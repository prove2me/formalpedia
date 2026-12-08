-- Prove2me | Definitions.hex_1c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDirac
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDirac
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T02:08:39.100014+00:00
-- url     : https://prove2.me/theorems/1c31a8c9-7a8c-574a-8766-3985173c6c2d
-- title:
--   Exists Is Dirac
-- statement:
--   Definitions and structural lemmas for Exists Is Dirac, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsDirac.lean

import Mathlib
import Definitions.hex_19.hex_80.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemL2OfSmoothVector
import Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjInvariantApproxIdentityRealLieSmoothin
import Definitions.hex_1d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsIsOpenIsCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Topology
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.UnitaryBC GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CuspQuot GlobalTheory.AutGrowth.ApproxId GlobalTheory.GLFin
open scoped ContDiff
namespace GlobalTheory.GLFin.Inhab
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
end
end GlobalTheory.GLFin.Inhab
end


