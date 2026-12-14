-- Prove2me | Definitions.hex_e5.hex_1a.Def_CongruencyTU_M03ValueSpec
-- name    : CongruencyTU_M03ValueSpec
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-12-14T21:15:37.999237+00:00
-- url     : https://prove2.me/theorems/e51ae105-f5a3-59b8-8022-58ef9aaf4131
-- title:
--   Specification boundaries for the M03 RowSolver RAM reduction
-- statement:
--   Defines standard-form LP RAM input encoding stdInput and the two modular complexity interfaces SmallCertSpec (weakly-polynomial small-data LP certificates) and BoundedValueSpec (cost-bit-independent optimal values of bounded TU standard-form LPs).
-- source:
--   Auxiliary definitions for the Lean formalization of Lemma 25 in Nägele, Santiago and Zenklusen, Congruency-Constrained TU Problems Beyond the Bimodular Case, https://arxiv.org/abs/2109.03148v3. The definitions and formalization are original to this work.

import Mathlib
import Definitions.hex_3b.hex_0b.Def_CongruencyTU_Machine
import Definitions.hex_c8.hex_6a.Def_CongruencyTU_Instance
import Definitions.hex_ab.hex_1d.Def_CongruencyTU_M03RowMath

/-! Specification boundaries for the Lemma 25 RowSolver RAM reduction:
`stdInput` encoding, `SmallCertSpec` (Layer 1 weakly-polynomial kernel), and
`BoundedValueSpec` (Layer 2 cost-bit-independent value oracle). -/

open Matrix CongruencyTU
set_option autoImplicit false

namespace CongruencyTU.M03

/-- Row-major encoding of a standard-form problem. -/
def stdInput {r N : ℕ} (A : Matrix (Fin r) (Fin N) ℤ) (h : Fin r → ℤ) (w : Fin N → ℤ) :
    List ℤ :=
  [(r : ℤ), (N : ℤ)] ++ encMat A ++ encVec h ++ encVec w

/-- Exact small-data LP kernel spec (Layer 1): one fixed integer-RAM program returning
integral primal/dual certificates, with budget polynomial in `bitSize J`. -/
def SmallCertSpec : Prop :=
  ∃ (P : Program) (p q : Polynomial ℕ), ∀ (r N : ℕ)
      (A : Matrix (Fin r) (Fin N) ℤ) (h : Fin r → ℤ) (w : Fin N → ℤ),
      A.IsTotallyUnimodular → HasRowBasis A →
      (∃ z, StdFeasible A h z) → StdBounded A h →
      let J := stdInput A h w
      let budget := p.eval (bitSize J)
      RunBounded P noOracle noCoins J budget q 0 ∧
      ∃ (z : Fin N → ℤ) (lam : Fin r → ℤ),
        StdFeasible A h z ∧ Aᵀ *ᵥ lam ≤ w ∧ w ⬝ᵥ z = h ⬝ᵥ lam ∧
        outputAfter P noOracle noCoins J budget = 2 :: (encVec z ++ encVec lam)

/-- Bounded standard-form value spec (Layer 2): one fixed program returning the optimal
value of a feasible bounded TU standard-form problem, with time polynomial in input length
plus RHS bit size (independent of objective bit size), and register bits polynomial in
input bit size. -/
def BoundedValueSpec : Prop :=
  ∃ (P : Program) (p q : Polynomial ℕ), ∀ (r N : ℕ)
      (A : Matrix (Fin r) (Fin N) ℤ) (h : Fin r → ℤ) (w : Fin N → ℤ),
      A.IsTotallyUnimodular → (∃ z, StdFeasible A h z) → StdBounded A h →
      let J := stdInput A h w
      let budget := p.eval (J.length + bitSize (encVec h))
      RunBounded P noOracle noCoins J budget q 0 ∧
      ∃ z, StdMin A h w z ∧ outputAfter P noOracle noCoins J budget = [w ⬝ᵥ z]

end CongruencyTU.M03


