-- Prove2me | Definitions.hex_0e.hex_d0.Def_CalibMechDesign_PrefixOccupation
-- name    : CalibMechDesign_PrefixOccupation
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T22:48:00.551764+00:00
-- url     : https://prove2.me/theorems/0ed03676-14c0-5bb9-ae70-cbe264d51ea4
-- title:
--   Occupation measures marked by a finite observation history
-- statement:
--   Let $P^T(s,x)$ be the probability of state $s$ and a truthful type-and-allocation word $x$ through horizon $T$. For a prefix $h$, the marked occupation mass of $(s,t,a)$ is the expected empirical frequency of $(t,a)$ restricted to the event that $x$ extends $h$ and the state is $s$. Its pairing with a payoff $g$ is the corresponding event-restricted expected average payoff. For an undetectable reporting rule the reverse conditional utility at report $j$ is $$\frac{\sum_t f(t)\sigma(j\mid t)u(a,t,s)}{f(j)}$$ on reports with positive mass.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix C.2.1, (C.24)–(C.26), (C.31)–(C.32), pp. 49–53. Finite history events and their occupation tests.

import Definitions.hex_f1.hex_3b.Def_CalibMechDesign_FinitePlayTable
open Finset Classical
namespace CalibMechDesign.PrefixOccupation

abbrev Word (Θ A : Type*) (n : ℕ) := Fin n → Θ × A

/-- Prefix projection for a horizon at least k, with its length proof explicit. -/
def take {X : Type*} {k n : ℕ} (h : k ≤ n) (x : Fin n → X) : Fin k → X := fun i => x (i.castLE h)

/-- The finite history extends the specified type-and-allocation prefix. -/
def Hit {X : Type*} {k n : ℕ} (h : Fin k → X) (x : Fin n → X) : Prop := ∃ e : k ≤ n, take e x = h

/-- The truthful history likelihood, including the initial state mass. -/
noncomputable def mass {Ω Θ A : Type*} (p : Ω → ℝ) (f : Θ → ℝ) (Q : PlayTable.Chance Ω Θ A)
    (n : ℕ) (s : Ω) (x : Word Θ A n) : ℝ :=
  p s * ∏ i, (f (x i).1 * Q i.val s (fun l => Sum.inl (x (l.castLE i.isLt.le)).1)
    (fun l => (x (l.castLE i.isLt.le)).2) (Sum.inl (x i).1) (x i).2)

/-- Empirical frequency of a record in a word. -/
noncomputable def freq {X : Type*} {n : ℕ} (x : Fin n → X) (v : X) : ℝ :=
  (1/(n:ℝ))*∑ i, if x i = v then (1:ℝ) else 0

/-- The mass of an occupation cell, marked by a history prefix. -/
noncomputable def marked {Ω Θ A : Type*} [Fintype Θ] [Fintype A]
    (P : (n : ℕ) → Ω → Word Θ A n → ℝ) {k : ℕ} (h : Word Θ A k)
    (T : ℕ) (s : Ω) (t : Θ) (a : A) : ℝ :=
  ∑ x, if Hit h x then P T s x * freq x (t,a) else 0

/-- The payoff of a prefix-marked occupation vector for a test payoff. -/
noncomputable def test {Ω Θ A : Type*} [Fintype Ω] [Fintype Θ] [Fintype A]
    (P : (n : ℕ) → Ω → Word Θ A n → ℝ) {k : ℕ} (h : Word Θ A k)
    (T : ℕ) (g : A → Θ → Ω → ℝ) : ℝ :=
  ∑ s, ∑ t, ∑ a, marked P h T s t a * g a t s

/-- Expected deviation utility conditional on the report in a type-distribution-preserving
deviation. At reports of zero frequency the product with occupation mass is zero. -/
noncomputable def reversePay {Ω Θ A : Type*} [Fintype Θ] (f : Θ → ℝ) (u : A → Θ → Ω → ℝ)
    (σ : Θ → Θ → ℝ) (a : A) (j : Θ) (s : Ω) : ℝ := (∑ t, f t * σ t j * u a t s) / f j
end CalibMechDesign.PrefixOccupation


