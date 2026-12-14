-- Prove2me | Definitions.hex_3d.hex_0e.Def_ABCEffective
-- name    : ABCEffective
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-14T15:00:02.039307+00:00
-- url     : https://prove2.me/theorems/3d0e4b22-25ed-53aa-8bcf-0809d03e97fd
-- title:
--   The explicit cutoff, the search space and the optimal multiplier for the effective abc inequality (OpenAI's EffectiveABC challenge)
-- statement:
--   The definitions of OpenAI's comparator challenge `lean/ComparatorChallenges/EffectiveABC.lean` (openai/math, result family 383), copied unchanged except that `import Mathlib` is narrowed to one Mathlib module and the bundle [`Def_ABCRadical`](https://prove2.me/theorems/bfe62790-60bb-5c6e-aebd-a73f95f40706), which declares `radical` (the challenge declares it identically). The paper's own text that this bundle encodes is on pp. 1 and 59–60. On p. 1: “Put $\mathrm{tow}_0(t) = t$ and $\mathrm{tow}_{j+1}(t) = 2^{\mathrm{tow}_j(t)}$ for $j \ge 0$.” On p. 60, for the least multiplier: “For each such $c$ take every $1 \le a < c$ with $\gcd(a, c) = 1$ and put $b = c - a$. This includes all primitive positive sums in the range.” On p. 1 the paper sets $N$ and the printed multiplier: “Let $\varepsilon > 0$ be real and put $N = 1 + \lceil 1/\varepsilon \rceil$” and “$c \le K_\varepsilon\, \mathrm{rad}(abc)^{1+\varepsilon}$ with $K_\varepsilon = \mathrm{tow}_6(10^{15}N)$”. On p. 60 it sets the search cutoff: “Put $B_\varepsilon = \max\{\mathrm{tow}_6(10^{15}(1+\lceil 2/\varepsilon\rceil)),\ 2^{\lceil 2+\varepsilon\rceil}\}$”, and defines the least multiplier: “For $\varepsilon = u/v$ with $u, v$ positive integers, $B_\varepsilon$ is computable by integer arithmetic. Factor each product $abc$ and compare the rational numbers $c^v/\mathrm{rad}(abc)^{u+v}$ by cross multiplication. The positive $v$th root of their maximum is the least $K_\varepsilon$.” The radical is the paper's “$\mathrm{rad}(m) = \prod_{p \mid m} p$ for the product of the distinct prime divisors of a positive integer $m$” (p. 1), declared in [`Def_ABCRadical`](https://prove2.me/theorems/bfe62790-60bb-5c6e-aebd-a73f95f40706). The bundle has no $\mathrm{tow}_j$, $N$, $K_\varepsilon$ or $B_\varepsilon$: `cutoff` stands in for the cutoff. The paper does not define the constants `eta`, `wittLength`, `digitCount`, `heightThreshold` and `cutoff`; they are OpenAI's Lean's explicit threshold, as given in the Lean below.
--
--   **Constants.** For a real increment $\delta$ and a real $\eta$ (all natural-number outputs are `ℕ`):
--   - `eta δ` $= \delta / (1 + 2\delta)$;
--   - `wittLength η` $= 2^{\lceil 64000/\eta \rceil}$ (natural-number ceiling);
--   - `digitCount η` $= 2^{\,\mathrm{wittLength}(\eta)^{50}}$;
--   - `heightThreshold η` $= 2^{\,\mathrm{digitCount}(\eta)^{3}}$;
--   - `cutoff δ` $= 3^{\,\mathrm{heightThreshold}(\mathrm{eta}\,\delta)}$.
--
--   **Triples.** `RawTriple` is `ℕ × ℕ × ℕ`, read as $(a, b, c)$. `Admissible t` says $a > 0$, $b > 0$, $a + b = c$ and `Nat.Coprime a b`; the paper's “primitive positive sums” with no ordering condition on $a$ and $b$. `cut δ` is the set of admissible triples with $c < \mathrm{cutoff}\,\delta$.
--
--   **Ratios and multipliers.** `ratio δ t` is the real number $c / \mathrm{rad}(abc)^{1+\delta}$ (with `radical` from [`Def_ABCRadical`](https://prove2.me/theorems/bfe62790-60bb-5c6e-aebd-a73f95f40706), and real power). `optimum δ` is the supremum in `ℝ` of the ratios over `cut δ` (`sSup`; the junk value `0` if the set were unbounded or empty). `multipliers δ` is the set of real $C$ such that $c \le C \cdot \mathrm{rad}(abc)^{1+\delta}$ for every admissible triple $(a, b, c)$.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release preprint, December 11, 2026, https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf, p. 60, §13.2 (the cutoff and the least multiplier); Lean statement: OpenAI comparator challenge https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/ComparatorChallenges/EffectiveABC.lean (result family 383), Apache License 2.0

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Definitions.hex_bf.hex_e6.Def_ABCRadical

@[expose] public section

namespace OAI.NumberTheory.ABC

namespace Effective

/-! ## Constants -/

/-- The radical saving parameter for exponent increment δ. -/
noncomputable def eta (δ : ℝ) : ℝ := δ / (1 + 2 * δ)

/-- The Witt length parameter for the explicit bound. -/
noncomputable def wittLength (η : ℝ) : ℕ := 2 ^ ⌈64000 / η⌉₊

/-- The digit count for the explicit bound. -/
noncomputable def digitCount (η : ℝ) : ℕ := 2 ^ ((wittLength η) ^ 50)

/-- The height threshold. -/
noncomputable def heightThreshold (η : ℝ) : ℕ := 2 ^ ((digitCount η) ^ 3)

/-- The cutoff and a valid multiplier for exponent increment `δ`. -/
noncomputable def cutoff (δ : ℝ) : ℕ := 3 ^ heightThreshold (eta δ)

/-! ## The optimum -/

/-- Ordered triples (a, b, c). -/
abbrev RawTriple := ℕ × ℕ × ℕ

/-- Primitive positive triples, with no ordering condition on the two summands. -/
abbrev Admissible (t : RawTriple) : Prop :=
  0 < t.1 ∧ 0 < t.2.1 ∧ t.1 + t.2.1 = t.2.2 ∧ Nat.Coprime t.1 t.2.1

/-- The finite search space with c strictly below the cutoff. -/
def cut (δ : ℝ) : Set RawTriple := {t | Admissible t ∧ t.2.2 < cutoff δ}

/-- Ratio used to compare triples. -/
noncomputable def ratio (δ : ℝ) (t : RawTriple) : ℝ :=
  (t.2.2 : ℝ) / (radical (t.1 * t.2.1 * t.2.2) : ℝ) ^ (1 + δ)

/-- The supremum of the ratios below the cutoff. -/
noncomputable def optimum (δ : ℝ) : ℝ := sSup (ratio δ '' cut δ)

/-- Multipliers that work for all triples. -/
def multipliers (δ : ℝ) : Set ℝ :=
  {C | ∀ a b c : ℕ, Admissible (a, b, c) →
    (c : ℝ) ≤ C * (radical (a * b * c) : ℝ) ^ (1 + δ)}

end Effective

end OAI.NumberTheory.ABC


