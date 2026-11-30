-- Prove2me | Definitions.hex_db.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeStdSublatticeNonpos
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeStdSublatticeNonpos
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:33:34.132604+00:00
-- url     : https://prove2.me/theorems/dbd728d6-1d20-533a-8fe3-bbc79c2e15bb
-- title:
--   Degree Std Sublattice Nonpos
-- statement:
--   Definitions and structural lemmas for Degree Std Sublattice Nonpos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DegreeStdSublatticeNonpos.lean

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_80.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeLeKernelAddImageStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder
namespace GlobalTheory.StdLatDeg
variable {K : Type} [Field K] [NumberField K]
def coord (K : Type) [Field K] {n : ℕ} (i : Fin n) : (Fin n → K) →ₗ[K] (Fin 1 → K) :=
  LinearMap.pi fun _ => LinearMap.proj i
end GlobalTheory.StdLatDeg


