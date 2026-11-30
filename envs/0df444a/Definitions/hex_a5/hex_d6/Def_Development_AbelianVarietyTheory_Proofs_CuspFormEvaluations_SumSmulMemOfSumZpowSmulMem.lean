-- Prove2me | Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
-- name    : Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T19:30:45.389807+00:00
-- url     : https://prove2.me/theorems/a5d67d3d-a2fe-43b9-af02-8278e398ccec
-- title:
--   Sum Smul Mem Of Sum Zpow Smul Mem
-- statement:
--   Definitions and structural lemmas for Sum Smul Mem Of Sum Zpow Smul Mem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/SumSmulMemOfSumZpowSmulMem.lean

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
namespace GlobalTheory.Harm
section General
variable {K V ι : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
end General
variable {R : Type*} [CommRing R] {T : Type*} {p q : ℕ} {κ : Type*}
variable (R p q) in

noncomputable def colDer (t : T) (k l : κ) : Derivation R (Poly R T p q κ) (Poly R T p q κ) :=
  ∑ a : Fin p, (X (xVar t a k) : Poly R T p q κ) • pderiv (xVar t a l) -
    ∑ b : Fin q, (X (yVar t b l) : Poly R T p q κ) • pderiv (yVar t b k)
variable (R p q) in

noncomputable def colLie (t : T) (k l : κ) : Module.End R (Poly R T p q κ) :=
  (colDer R p q t k l).toLinearMap
def colWeight (m : Var T p q κ →₀ ℕ) (t : T) (k : κ) : ℤ :=
  ∑ a, (m (xVar t a k) : ℤ) - ∑ b, (m (yVar t b k) : ℤ)
section Stable
variable [Fintype κ] [DecidableEq κ] [DecidableEq T]
end Stable
end GlobalTheory.Harm


