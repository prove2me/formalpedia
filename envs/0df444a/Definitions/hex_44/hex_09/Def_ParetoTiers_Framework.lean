-- Prove2me | Definitions.hex_44.hex_09.Def_ParetoTiers_Framework
-- name    : ParetoTiers_Framework
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:34:45.692827+00:00
-- url     : https://prove2.me/theorems/440994f7-2b61-5f93-a657-c0feb1402819
-- title:
--   Types, quality distributions, the implementing mechanism and (strict) Pareto improvements
-- statement:
--   The framework of Sections 2.1–2.3 and Definition 1.
--
--   1. **Distributions of expected quality.** $\Delta([0,1])$ is the set of Borel probability measures $F$ on $\mathbb R$ with $F(\mathbb R\setminus[0,1])=0$; $F(x)=F((-\infty,x])$, $E_F[Q]=\int x\,dF(x)$, and the quantile $F^{-1}(u)=\inf\{x: F(x)\ge u\}$ (computed as $\inf(\{x\in[0,1]: u\le F(x)\}\cup\{1\})$, which equals the paper's quantile for $u\in(0,1]$ and is nondecreasing on $\mathbb R$).
--   2. **Types.** $G$ has a density $g$, continuous and positive on $[\underline r,\bar r]$, $0\le\underline r<\bar r$, $\int_{\underline r}^{\bar r}g=1$; $G(r)=\int_{\underline r}^{r}g$ (with $r$ clamped to $[\underline r,\bar r]$), $G^{-1}(u)=\inf\{r\in[\underline r,\bar r]: u\le G(r)\}$, and $dG$ the law of types.
--   3. **Implementing mechanism** (p. 7). $Q(r)=F^{-1}(G(r))$; utility $rQ(r)-p(r)=U+\int_{\underline r}^{r}Q(s)\,ds$ with $U=\int_{\underline r}^{\bar r}\big(rQ(r)-\int_{\underline r}^{r}Q\big)g(r)\,dr$, the unique constant giving budget balance $\int p\,dG=0$; $p(r)=rQ(r)-(\text{utility})$. $dQ$ is the Lebesgue–Stieltjes measure of the nondecreasing $Q$.
--   4. **Equity benchmark** (p. 8). $Q_0=\sup_{F\in\mathcal F}E_F[Q]$. A feasible set satisfies the standing assumptions if $\mathcal F\subseteq\Delta([0,1])$ and $\delta_{Q_0}\in\mathcal F$.
--   5. **Pareto improvement** (p. 8). $F\in\mathcal F$ with $rQ(r)-p(r)\ge rQ_0$ for every $r\in[\underline r,\bar r]$ and strict inequality on a set of types of positive $G$-mass; **strict** if the inequality is strict for every $r\in[\underline r,\bar r]$. The same notions over an explicitly given benchmark $\delta_{Q_0}$ are used in Section 4.
--   6. **Tiers** (Definition 1). $F$ offers $n$ tiers iff $|\mathrm{supp}(F)|=n$ (support of the measure, extended cardinality).
--   7. **Quality map** (p. 6). $v:\mathbb R_+\to[0,1]$ continuously differentiable, (strictly) increasing, concave, $v(0)=0$.
--
--   **Formalization Note** The quantile convention is chosen so that $Q$ is monotone without hypotheses (needed for $dQ$); it agrees with the published `RiskFunctionals.AVaR.quantileFunction` on $[0,1]$ for $F\in\Delta([0,1])$, which is therefore not reused. All statements use the utility, which is continuous in $r$, so the $G$-null freedom in $Q$ does not matter. With the standing assumptions the set of means is nonempty and bounded by $1$, so `sSup` is the true supremum.
-- source:
--   Kang and Dworczak, Pareto-Improving Pricing: Why 3 Is Better Than 2, arXiv:2609.22652v1, Sections 2.1–2.3 and Definition 1, pp. 6–8, 11

import Mathlib

namespace ParetoTiers

/-!
# Framework: types, quality distributions, the implementing mechanism and Pareto improvements

Kang and Dworczak, *Pareto-Improving Pricing: Why 3 Is Better Than 2*, arXiv:2609.22652v1,
Section 2.1 (setup, p. 6, PDF 7), Section 2.2 (outcomes and the implementing mechanism, p. 7,
PDF 8), Section 2.3 (equity benchmark and Pareto improvements, p. 8, PDF 9) and Definition 1
(tiers, p. 11, PDF 12).

**Formalization Note.**
* A distribution of expected qualities `F ∈ Δ([0,1])` is a Borel measure `F` on `ℝ` that is a
  probability measure giving no mass outside `[0,1]` (`IsDist01`). A feasible set `𝓕 ⊆ Δ([0,1])`
  is a `Set (Measure ℝ)`; the standing assumptions of Sections 2.2–2.3 on it (every member lies in
  `Δ([0,1])`, and `δ_{Q0} ∈ 𝓕`) are bundled in `IsFeasibleSet`.
* `cdf F x = F((-∞, x])` and the quantile `F⁻¹(u) = inf {x : F(x) ≥ u}` (left-continuous inverse,
  pp. 7, 9). It is computed as the infimum of `{x ∈ [0,1] : u ≤ F(x)} ∪ {1}`: for `F ∈ Δ([0,1])`
  and `u ∈ (0,1]` the point `1` already lies in the set (`F(1) = 1`) and every `x` with
  `F(x) ≥ u > 0` is `≥ 0`, so this is the paper's `F⁻¹(u)`; at `u = 0` it is `0`. Adding `1` makes the
  quantile monotone on all of `ℝ` without hypotheses (`quantile_mono`), which the Stieltjes measure
  `dQ` needs. It agrees on `[0,1]` with the published
  `RiskFunctionals.AVaR.quantileFunction`, which is not reused because that function is monotone
  only under hypotheses on `F` (it returns `0` above `1`). Point values never matter: the quantile
  enters only through integrals in `u` and through the utility, an integral of `Q`.
* The type distribution `G` (`TypeDist`) is given by its support `[r_, r̄] ⊂ ℝ₊` (`0 ≤ r_ < r̄`) and a
  density `g` that is continuous and positive on `[r_, r̄]` with `∫_{r_}^{r̄} g = 1`. `T.G r` is
  `∫_{r_}^{r} g`, with `r` clamped to `[r_, r̄]` (so `G = 0` below `r_`, `G = 1` above `r̄`), and
  `T.Ginv u = inf {r ∈ [r_, r̄] : u ≤ G(r)}`, the genuine inverse of the continuous, strictly increasing
  `G` on `[0,1]` (`G⁻¹(0) = r_`, `G⁻¹(1) = r̄`). `T.measure` is the law `dG` of types.
* The implementing mechanism of `F` (p. 7): `Q(r) = F⁻¹(G(r))`; utility
  `rQ(r) − p(r) = U + ∫_{r_}^{r} Q(s) ds` (envelope formula), with the constant `U` fixed by budget
  balance `∫ p dG = 0`, which (as `∫ g = 1`) gives `U = ∫ (rQ(r) − ∫_{r_}^{r} Q) g(r) dr`. Every
  theorem is stated through `utility`, which is continuous in `r` and insensitive to the `G`-null
  freedom in `Q`. `payment` is recorded for completeness.
* `sortingMeasure T F` is `dQ`, the Lebesgue–Stieltjes measure of the nondecreasing allocation
  rule (equation (1), p. 13): the Stieltjes measure of the right-continuous modification of
  `s ↦ F⁻¹(G(s))`, which is constant outside `[r_, r̄]`.
* The equity benchmark quality `Q0 = sup_{F ∈ 𝓕} E_F[Q]` (`equityQ`, real `sSup`): under
  `IsFeasibleSet` the set of means is nonempty (`δ_{Q0} ∈ 𝓕`) and bounded above by `1`, so this is
  the true supremum.
* (PI) "with strict inequality for a positive mass of agents" is `0 < dG({r : rQ0 < utility r})`;
  a strict Pareto improvement has strict inequality at every `r ∈ [r_, r̄]`, endpoints included.
  `IsPIOver T Q0 F` / `IsStrictPIOver T Q0 F` compare with the benchmark `δ_{Q0}` for a given `Q0`
  (the applications of Section 4 name their benchmark explicitly); `IsParetoImprovement` and
  `IsStrictParetoImprovement` are Section 2.3's notions for `F ∈ 𝓕` with `Q0 = equityQ 𝓕`.
* Definition 1: `F` offers `n` tiers iff `|supp F| = n`, with `supp` Mathlib's
  `MeasureTheory.Measure.support` and `|·|` the extended cardinality `Set.encard` (so an infinite
  support is never `n` tiers for finite `n`).
* `IsQualityMap v` is the standing assumption of Section 2.1 on `v : ℝ₊ → [0,1]` (continuously
  differentiable, increasing = strictly increasing by footnote 5, concave, `v(0) = 0`), used by the
  lane and waiting-line applications.
-/

open MeasureTheory Set

/-- `F ∈ Δ([0,1])`: a probability measure on `ℝ` with no mass outside `[0,1]` (p. 7). -/
def IsDist01 (F : Measure ℝ) : Prop :=
  IsProbabilityMeasure F ∧ F (Icc (0 : ℝ) 1)ᶜ = 0

/-- The distribution function `F(x) = F((-∞, x])`. -/
noncomputable def cdf (F : Measure ℝ) (x : ℝ) : ℝ :=
  F.real (Iic x)

/-- The quantile function `F⁻¹(u) = inf {x : F(x) ≥ u}` of `F ∈ Δ([0,1])` (pp. 7, 9), computed as
`inf ({x ∈ [0,1] : u ≤ F(x)} ∪ {1})`; see the Formalization Note. -/
noncomputable def quantile (F : Measure ℝ) (u : ℝ) : ℝ :=
  sInf (insert 1 {x ∈ Icc (0 : ℝ) 1 | u ≤ cdf F x})

/-- The quantile is nondecreasing on all of `ℝ`. -/
theorem quantile_mono (F : Measure ℝ) : Monotone (quantile F) := by
  intro u u' h
  apply csInf_le_csInf
  · refine ⟨0, ?_⟩
    rintro x (rfl | ⟨hx, _⟩)
    · norm_num
    · exact hx.1
  · exact Set.insert_nonempty _ _
  · exact Set.insert_subset_insert (fun x hx => ⟨hx.1, h.trans hx.2⟩)

/-- The mean `E_F[Q] = ∫ x dF(x)`. -/
noncomputable def mean (F : Measure ℝ) : ℝ :=
  ∫ x, x ∂F

/-- Definition 1 (p. 11): the number of tiers `|supp F|` (extended cardinality of the support). -/
noncomputable def numTiers (F : Measure ℝ) : ℕ∞ :=
  F.support.encard

/-- The type distribution `G` of Section 2.1 (p. 6): support `[r_, r̄] ⊂ ℝ₊` with `r_ < r̄` and a
positive continuous density `g` on it. -/
structure TypeDist where
  /-- the lowest type `r_` -/
  lo : ℝ
  /-- the highest type `r̄` -/
  hi : ℝ
  /-- the density `g` -/
  g : ℝ → ℝ
  lo_nonneg : 0 ≤ lo
  lo_lt_hi : lo < hi
  g_cont : ContinuousOn g (Icc lo hi)
  g_pos : ∀ r ∈ Icc lo hi, 0 < g r
  g_integral : ∫ r in lo..hi, g r = 1

namespace TypeDist

/-- The type CDF `G(r) = ∫_{r_}^{r} g`, with `r` clamped to `[r_, r̄]`. -/
noncomputable def G (T : TypeDist) (r : ℝ) : ℝ :=
  ∫ s in T.lo..(max T.lo (min r T.hi)), T.g s

/-- `G⁻¹(u) = inf {r ∈ [r_, r̄] : u ≤ G(r)}`: the inverse of `G` on `[0,1]`. -/
noncomputable def Ginv (T : TypeDist) (u : ℝ) : ℝ :=
  sInf {r ∈ Icc T.lo T.hi | u ≤ T.G r}

/-- The law `dG` of types: density `g` on `[r_, r̄]`. -/
noncomputable def measure (T : TypeDist) : Measure ℝ :=
  (volume.restrict (Icc T.lo T.hi)).withDensity (fun r => ENNReal.ofReal (T.g r))

/-- `G` is nondecreasing. -/
theorem G_mono (T : TypeDist) : Monotone T.G := by
  intro r r' h
  unfold G
  have ha : max T.lo (min r T.hi) ∈ Icc T.lo T.hi :=
    ⟨le_max_left _ _, max_le T.lo_lt_hi.le (min_le_right _ _)⟩
  have hb : max T.lo (min r' T.hi) ∈ Icc T.lo T.hi :=
    ⟨le_max_left _ _, max_le T.lo_lt_hi.le (min_le_right _ _)⟩
  have hab : max T.lo (min r T.hi) ≤ max T.lo (min r' T.hi) :=
    max_le_max le_rfl (min_le_min h le_rfl)
  have hsub : ∀ a ∈ Icc T.lo T.hi, ∀ b ∈ Icc T.lo T.hi, uIcc a b ⊆ Icc T.lo T.hi :=
    fun a ha b hb => uIcc_subset_Icc ha hb
  have hi1 : IntervalIntegrable T.g volume T.lo (max T.lo (min r T.hi)) :=
    (T.g_cont.mono (hsub _ ⟨le_rfl, T.lo_lt_hi.le⟩ _ ha)).intervalIntegrable
  have hi2 : IntervalIntegrable T.g volume (max T.lo (min r T.hi)) (max T.lo (min r' T.hi)) :=
    (T.g_cont.mono (hsub _ ha _ hb)).intervalIntegrable
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have : 0 ≤ ∫ x in (max T.lo (min r T.hi))..(max T.lo (min r' T.hi)), T.g x :=
    intervalIntegral.integral_nonneg hab (fun x hx =>
      (T.g_pos x ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩).le)
  linarith

end TypeDist

/-- The implementing allocation rule `Q(r) = F⁻¹(G(r))` (p. 7). -/
noncomputable def alloc (T : TypeDist) (F : Measure ℝ) (r : ℝ) : ℝ :=
  quantile F (T.G r)

/-- The allocation rule is nondecreasing (and constant outside `[r_, r̄]`). -/
theorem alloc_mono (T : TypeDist) (F : Measure ℝ) : Monotone (alloc T F) :=
  (quantile_mono F).comp T.G_mono

/-- `dQ`: the Lebesgue–Stieltjes measure of the nondecreasing allocation rule (equation (1)),
i.e. of its right-continuous modification. -/
noncomputable def sortingMeasure (T : TypeDist) (F : Measure ℝ) : Measure ℝ :=
  (alloc_mono T F).stieltjesFunction.measure

/-- The budget-balancing constant `U = ∫ (rQ(r) − ∫_{r_}^{r} Q) dG(r)` (p. 7). -/
noncomputable def utilityConst (T : TypeDist) (F : Measure ℝ) : ℝ :=
  ∫ r in T.lo..T.hi, (r * alloc T F r - ∫ s in T.lo..r, alloc T F s) * T.g r

/-- The utility `rQ(r) − p(r) = U + ∫_{r_}^{r} Q(s) ds` of type `r` in the mechanism implementing
`F` (envelope formula with budget balance, p. 7). -/
noncomputable def utility (T : TypeDist) (F : Measure ℝ) (r : ℝ) : ℝ :=
  utilityConst T F + ∫ s in T.lo..r, alloc T F s

/-- The payment `p(r) = rQ(r) − U − ∫_{r_}^{r} Q(s) ds` (p. 7). -/
noncomputable def payment (T : TypeDist) (F : Measure ℝ) (r : ℝ) : ℝ :=
  r * alloc T F r - utility T F r

/-- The equity benchmark quality `Q0 = sup_{F ∈ 𝓕} E_F[Q]` (p. 8). -/
noncomputable def equityQ (𝓕 : Set (Measure ℝ)) : ℝ :=
  sSup (mean '' 𝓕)

/-- The standing assumptions on a feasible set (pp. 7–8): `𝓕 ⊆ Δ([0,1])` and `δ_{Q0} ∈ 𝓕`. -/
def IsFeasibleSet (𝓕 : Set (Measure ℝ)) : Prop :=
  (∀ F ∈ 𝓕, IsDist01 F) ∧ Measure.dirac (equityQ 𝓕) ∈ 𝓕

/-- (PI) over the benchmark `δ_{Q0}` (p. 8): `rQ(r) − p(r) ≥ rQ0` for every `r ∈ [r_, r̄]`, with
strict inequality for a positive `G`-mass of types. -/
def IsPIOver (T : TypeDist) (Q0 : ℝ) (F : Measure ℝ) : Prop :=
  (∀ r ∈ Icc T.lo T.hi, r * Q0 ≤ utility T F r) ∧
    0 < T.measure {r | r * Q0 < utility T F r}

/-- Strict (PI) over the benchmark `δ_{Q0}` (p. 8): `rQ(r) − p(r) > rQ0` for every `r ∈ [r_, r̄]`. -/
def IsStrictPIOver (T : TypeDist) (Q0 : ℝ) (F : Measure ℝ) : Prop :=
  ∀ r ∈ Icc T.lo T.hi, r * Q0 < utility T F r

/-- `F ∈ 𝓕` is a Pareto improvement over the equity benchmark (Section 2.3, p. 8). -/
def IsParetoImprovement (T : TypeDist) (𝓕 : Set (Measure ℝ)) (F : Measure ℝ) : Prop :=
  F ∈ 𝓕 ∧ IsPIOver T (equityQ 𝓕) F

/-- `F ∈ 𝓕` is a strict Pareto improvement over the equity benchmark (Section 2.3, p. 8). -/
def IsStrictParetoImprovement (T : TypeDist) (𝓕 : Set (Measure ℝ)) (F : Measure ℝ) : Prop :=
  F ∈ 𝓕 ∧ IsStrictPIOver T (equityQ 𝓕) F

/-- The standing assumption on `v : ℝ₊ → [0,1]` (Section 2.1, p. 6): continuously differentiable,
(strictly) increasing, concave, `v(0) = 0`. -/
structure IsQualityMap (v : ℝ → ℝ) : Prop where
  maps_to : ∀ q, 0 ≤ q → v q ∈ Icc (0 : ℝ) 1
  contDiff : ContDiffOn ℝ 1 v (Ici 0)
  strictMono : StrictMonoOn v (Ici 0)
  concave : ConcaveOn ℝ (Ici 0) v
  map_zero : v 0 = 0

end ParetoTiers


