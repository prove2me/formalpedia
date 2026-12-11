-- Prove2me | Definitions.hex_77.hex_ad.Def_PolynomialPSM_Ingredients
-- name    : PolynomialPSM_Ingredients
-- status  : Definition
-- author  : @Henry Yuen
-- created : 2026-12-10T20:09:37.405437+00:00
-- url     : https://prove2.me/theorems/77adaf18-da42-5315-b770-01f3aa0507b0
-- title:
--   Quadratic PIR, entropy, and approximate PSM predicates
-- statement:
--   A quadratic table has one coordinate for each subset of at most two input positions. The shift is the corresponding monomial of the input, with value one for the empty subset. The XOR reconstruction property allows one block to be shifted per answer. The distance entropies sum over odd and even Hamming distances with point mass proportional to distance. The protocol predicates measure error by counting fair seeds and privacy by total variation of the full transcript distributions.
-- source:
--   Ragavan, §7.3 and Theorem 7.17, https://hexagonmath.org/pdf/2612.01006v2#page=76 . Polynomial PSM draft, pp. 2–6, https://chatgpt.com/c/6b1ab08b-9b68-83ea-9904-55c107b85b97

import Definitions.hex_7c.hex_e0.Def_PolynomialPSM_Model
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Interval.Finset.Nat

namespace PolynomialPSM

abbrev QuadraticTable (n : ℕ) := {S : Finset (Fin n) // S.card ≤ 2} → ZMod 2

def monomialShift {n : ℕ} (x : Bits n) : QuadraticTable n :=
  fun S => ∏ i ∈ S.val, if x i then 1 else 0

/-- The common tape with the monomial shift added to just one block. -/
def shiftBlock {n r : ℕ} (x : Bits n) (j : Fin r) (tape : Fin r → QuadraticTable n) :
    Fin r → QuadraticTable n :=
  fun i => if i = j then tape i + monomialShift x else tape i

/-- The specialization of Ragavan's Theorem 7.17 to Boolean truth tables. -/
def HasQuadraticXorPIR : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ) (_ : 0 < n) (f : Bits n → Bool),
    ∃ (r : ℕ) (answer : Fin r → (Fin r → QuadraticTable n) → ZMod 2)
      (last : (Fin r → QuadraticTable n) → ZMod 2),
      0 < r ∧ r ≤ C * (Nat.log2 n + 1) ∧
        ∀ x tape, (∑ j, answer j (shiftBlock x j tape)) + last tape =
          (if f x then 1 else 0)

/-- Entropy in bits of the odd-parity samples. The odd-distance case is the even-parity
answer vector. Each of the binomial number of strings at distance d has mass p. -/
noncomputable def distanceEntropy (k : ℕ) (oddDistance : Bool) : ℝ :=
  ∑ d ∈ Finset.Icc 1 k,
    if (d % 2 = 1 ↔ oddDistance = true) then
      let p : ℝ := (d : ℝ) / ((k : ℝ) * 2 ^ (k - 2))
      (k.choose d : ℝ) * (-(p * Real.log p) / Real.log 2)
    else 0

def EntropyGap : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    1 / ((2 : ℝ) ^ (k - 2) * k * (k - 1 : ℕ) * Real.log 2) ≤
      distanceEntropy k true - distanceEntropy k false

/-- Uniform polynomial resources for error 2 to the negative precision.
Only the zero-input class needs privacy. -/
def HasOneSidedPSM : Prop :=
  ∃ C degree : ℕ, ∀ (n precision : ℕ) (f : Bits n → Bool),
    ∃ p : Protocol (Fin n),
      (∀ x, 2 ^ precision * p.errorCount f x ≤ 2 ^ p.seedBits) ∧
      (∀ x y, f x = false → f y = false →
        2 ^ precision * p.distanceCount x y ≤ 2 ^ p.seedBits) ∧
      p.communication ≤ C * (n + precision + 1) ^ degree ∧ p.seedBits ≤ C * (n + precision + 1) ^ degree

/-- The resource bound allows the group tables needed for a private switch for every block. -/
def HasPerfectCompiler : Prop :=
  ∀ (n : ℕ) (f : Bits n → Bool) (p : Protocol (Fin n)),
    (∀ x, 2 ^ (4 * n + 6) * p.errorCount f x ≤ 2 ^ p.seedBits) →
    (∀ x y, f x = f y → 2 ^ (4 * n + 6) * p.distanceCount x y ≤ 2 ^ p.seedBits) →
    ∃ q : Protocol (Fin n), q.Correct f ∧ q.Private f ∧
      q.communication ≤ 4 * (n + 1) ^ 4 * (p.communication + p.seedBits + 1) ∧
      q.seedBits ≤ 4 * (n + 1) ^ 4 * (p.communication + p.seedBits + 1)

end PolynomialPSM


