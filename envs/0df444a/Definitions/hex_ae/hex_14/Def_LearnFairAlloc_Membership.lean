-- Prove2me | Definitions.hex_ae.hex_14.Def_LearnFairAlloc_Membership
-- name    : LearnFairAlloc_Membership
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:53:41.208839+00:00
-- url     : https://prove2.me/theorems/ae140a11-36f9-5755-8b26-a8c1b4717d67
-- title:
--   Identical binary additive valuations, the distribution Γ, and adaptive algorithms in the Membership EF1 Model
-- statement:
--   An identical binary additive profile is given by item values $b:\{0,\dots,m-1\}\to\{0,1\}$; every agent values a bundle by its number of value-1 items. $\Gamma$ is the uniform distribution on $\{0,1\}^m$, i.e. the item values are i.i.d. Bernoulli$(1/2)$.
--
--   A deterministic algorithm in the Membership EF1 Model (Definition 5) maps the list of feedback bits received so far either to its next proposed allocation or to "stop". Each proposal $A$ returns the bit $[A$ is EF1$]$. Under $b$ it generates the proposals $A^0,A^1,\dots$ until it stops. It *finds an EF1 allocation* under $b$ if some proposal is EF1 under $b$. It *makes fewer than $T$ proposals* under $b$ if it has stopped before proposal number $t$ for some natural number $t<T$. A randomized algorithm is a family $(\mathrm{alg}_\omega)_{\omega\in\Omega}$ of deterministic ones indexed by a probability space $(\Omega,\mu)$ independent of the valuation. Finally, $T=\frac{1}{\lfloor m/n\rfloor+1}\left(\frac43\right)^{\min(m-n,n)}$.
-- source:
--   Liu, Kempe and Micha, arXiv:2606.31457v3, Definition 5, p. 8 (PDF 9); Section 6.1 and Theorem 5, pp. 22–23 (PDF 23–24)

import Mathlib
import Definitions.hex_67.hex_53.Def_LearnFairAlloc_Model

/-!
# Membership-model algorithms, identical binary additive valuations and the distribution Γ

Liu, Kempe and Micha, arXiv:2606.31457v3: Definition 5 (Membership EF1 Model) and interaction
complexity, p. 8 (PDF 9); Section 6.1, pp. 22–23 (PDF 23–24).

* Identical binary additive valuations: a 0/1 value `b x` per item, shared by all agents;
  `v(S) = Σ_{x ∈ S} v(x)` is the number of value-1 items of `S` (`binVal`).
* Γ: the item values are i.i.d. Bernoulli(1/2), i.e. `b` is uniform on `Fin m → Bool`
  (`gammaMeasure`).
* A deterministic membership algorithm maps the history of feedback bits received so far to its
  next proposal (an allocation), or to `none` when it stops. After each proposal it receives the
  single bit `[A is EF1]`. A randomized algorithm is a family `alg ω` of deterministic ones
  indexed by an arbitrary probability space `(Ω, μ)`, independent of the valuation.
* It *finds an EF1 allocation* under `b` if one of its proposals is EF1 under `b`; it *makes
  fewer than `T` proposals* under `b` if it has stopped before its `t`-th proposal for some
  natural `t < T` (proposals are numbered from `0`).
-/

open MeasureTheory

namespace LearnFairAlloc

/-- Allocations of the items `Fin m` to the agents `Fin n` (p. 6, PDF 7). -/
def Allocation (n m : ℕ) : Type := {A : Fin n → Finset (Fin m) // IsAllocation A}

/-- The identical binary additive valuation profile with item values `b : Fin m → Bool`
(Section 6.1, p. 22, PDF 23): every agent values a bundle by its number of value-1 items. -/
def binVal (n m : ℕ) (b : Fin m → Bool) : Fin n → Finset (Fin m) → ℝ :=
  fun _ S => ((S.filter fun x => b x = true).card : ℝ)

/-- The distribution Γ (Theorem 5, p. 23, PDF 24): each item independently has value `1` with
probability `1/2`, i.e. the uniform distribution on `Fin m → Bool`. -/
noncomputable def gammaMeasure (m : ℕ) : Measure (Fin m → Bool) :=
  (PMF.uniformOfFintype (Fin m → Bool)).toMeasure

/-- A deterministic algorithm in the Membership EF1 Model (Definition 5): from the list of
feedback bits received so far it chooses the next proposed allocation, or stops (`none`). -/
def MembershipAlg (n m : ℕ) : Type := List Bool → Option (Allocation n m)

open Classical in
/-- The feedback history of `alg` under the valuation `b` before its `t`-th proposal
(`none` once the algorithm has stopped). Each proposal `A` appends the bit `[A is EF1 under b]`. -/
noncomputable def history {n m : ℕ} (alg : MembershipAlg n m) (b : Fin m → Bool) :
    ℕ → Option (List Bool)
  | 0 => some []
  | t + 1 => (history alg b t).bind fun h =>
      (alg h).map fun A => h ++ [decide (IsEF1 (binVal n m b) A.1)]

/-- The `t`-th proposal (`t = 0, 1, …`) of `alg` under `b`, or `none` if it stopped earlier. -/
noncomputable def proposal {n m : ℕ} (alg : MembershipAlg n m) (b : Fin m → Bool) (t : ℕ) :
    Option (Allocation n m) :=
  (history alg b t).bind alg

/-- `alg` finds an EF1 allocation under `b`: one of its proposals is EF1 under `b`. -/
def Succeeds {n m : ℕ} (alg : MembershipAlg n m) (b : Fin m → Bool) : Prop :=
  ∃ t : ℕ, ∃ A : Allocation n m, proposal alg b t = some A ∧ IsEF1 (binVal n m b) A.1

/-- `alg` makes fewer than `T` proposals under `b`: it has stopped before proposal number `t`
for some natural number `t < T`, so it made at most `t` proposals. -/
def MakesFewerThan {n m : ℕ} (alg : MembershipAlg n m) (b : Fin m → Bool) (T : ℝ) : Prop :=
  ∃ t : ℕ, (t : ℝ) < T ∧ proposal alg b t = none

/-- The threshold of Theorem 5 (p. 23, PDF 24):
`T = (1 / (⌊m/n⌋ + 1)) · (4/3)^{min(m − n, n)}` (natural-number division `m / n`). -/
noncomputable def thresholdT (n m : ℕ) : ℝ :=
  (1 / (((m / n : ℕ) : ℝ) + 1)) * (4 / 3 : ℝ) ^ (min (m - n) n)

end LearnFairAlloc


