-- Prove2me | Definitions.hex_3b.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBdPullbackBoundary
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBdPullbackBoundary
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:09:21.208264+00:00
-- url     : https://prove2.me/theorems/3ba182ba-6fe9-5ec5-b6c0-2efc56effbf4
-- title:
--   Is Bd Pullback Boundary
-- statement:
--   Definitions and structural lemmas for Is Bd Pullback Boundary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsBdPullbackBoundary.lean

import Mathlib
import Definitions.hex_a9.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BoundaryPolynomialFunctions
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_30.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtLogNorm
import Definitions.hex_86.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionPullbackHolomorphic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions
open scoped ContDiff
noncomputable section
namespace GlobalTheory.ProdSecPot
variable {n : ℕ} {Y : Type} [TopologicalSpace Y]
def sumPot {m : ℕ} (Q : Fin m → LocPot Y) : LocPot Y where
  U y := ⋂ i, (Q i).U y
  isOpen_U y := isOpen_iInter_of_finite fun i => (Q i).isOpen_U y
  mem_U y := Set.mem_iInter.2 fun i => (Q i).mem_U y
  φ y z := ∑ i, (Q i).φ y z
end GlobalTheory.ProdSecPot
namespace GlobalTheory
open GlobalTheory.ProdSecPot
end GlobalTheory


