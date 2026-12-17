-- Prove2me | Definitions.hex_e1.hex_9f.Def_WaterFillingMinimax_Regret
-- name    : WaterFillingMinimax_Regret
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:19:16.817509+00:00
-- url     : https://prove2.me/theorems/e19f8272-e78e-5574-b789-fc8e842a7b31
-- title:
--   $\alpha$-regret, $\mathrm{Reg}_{(n,:,:)}$, competitive ratios, and the Appendix C objectives (NSW, Maximin, Minimax, $\mathrm{FM}_c$, $H_k$, $M_k$, separable concave)
-- statement:
--   1. $c^{\max}_{\alpha,f}(\mathcal A,E)=\alpha\cdot\max_{\ell\in\Delta(E)}f(\ell)-\mathbb E[f(\mathcal A(E))]$ and $c^{\min}_{\alpha,g}(\mathcal A,E)=\mathbb E[g(\mathcal A(E))]-\alpha\cdot\min_{\ell\in\Delta(E)}g(\ell)$. The max and min are a supremum and an infimum in the extended reals.
--   2. $\mathrm{Reg}^{\max}_{(n,m,q),\alpha,f}(\mathcal A)=\sup_{E\in\mathcal E_{n,m,q}}c^{\max}_{\alpha,f}(\mathcal A,E)$, and likewise $\mathrm{Reg}^{\min}$. $\mathrm{Reg}_{(n,:,:)}$ also takes the supremum over $m$ and $q>0$. A deterministic policy is evaluated on a one-point probability space.
--   3. $\mathrm{CR}^{\max}_{n,f}(\mathcal A)$ is the supremum of the $\alpha>0$ with $\mathrm{Reg}^{\max}_{(n,:,:),\alpha,f}(\mathcal A)\le0$. $\mathrm{CR}^{\min}_{n,g}(\mathcal A)$ is the infimum of the $\alpha>0$ with $\mathrm{Reg}^{\min}_{(n,:,:),\alpha,g}(\mathcal A)\le0$. Both are extended reals.
--   4. The objectives are $\mathrm{NSW}(\ell)=(\prod_i\ell(i))^{1/n}$, $\mathrm{Maximin}(\ell)=\min_i\ell(i)$, $\mathrm{Minimax}(\ell)=\max_i\ell(i)$ and $\mathrm{FM}_c(x)=\sum_i\min(c,x(i))$. Also $H_k=\sum_{i\le k}1/i$ ($H_0=0$) and $M_k=\frac1k\sum_{i=0}^k\min(1,H_k-H_i)$ (Definition 8). A separable concave objective is $f(x)=\sum_i\varphi(x(i))$ with $\varphi:\mathbb R_{\ge0}\to\mathbb R_{\ge0}$ concave and non-decreasing.
--
--   **Formalization Note** The competitive ratio is defined as the paper's largest/smallest $\alpha$ (p. 6, p. 35), not as $\inf f(\mathcal A(E))/f(\mathrm{OPT}(E))$, which is undefined when $f(\mathrm{OPT}(E))=0$. In the extended reals an empty set gives $\bot$ for $\mathrm{CR}^{\max}$ and $\top$ for $\mathrm{CR}^{\min}$. Minimax is $\max_i$ (Lemma 7 prints $\min_i$; see that item).
-- source:
--   Banerjee, Deo-Campo Vuong and Kleinberg, Water-Filling is Universally Minimax Optimal, arXiv:2603.26893v1, pp. 5-6 (Section 2.1.2), p. 35 (Appendix C), pp. 35-39 (C.1-C.5, Definition 8)

import Mathlib
import Definitions.hex_33.hex_7b.Def_WaterFillingMinimax_Policy

/-!
# α-regret, competitive ratios and the Appendix C objectives

Banerjee, Deo-Campo Vuong and Kleinberg, *Water-Filling is Universally Minimax Optimal*,
arXiv:2603.26893v1: Section 2.1.2 (pp. 5-6, `c^max_{α,f}`, `c^min_{α,g}`, `Reg^max`, `Reg^min`,
the `:` convention of p. 5), Appendix C (p. 35, competitive ratios `CR^max_{n,f}`, `CR^min_{n,g}`,
harmonic numbers), C.1-C.5 (pp. 35-39, NSW, Maximin, Minimax, `FM_c`, Definition 8 `M_k`,
separable concave objectives).

* All costs, regrets and ratios are extended reals (`EReal`): `max_{ℓ ∈ Δ(E)} f(ℓ)` is the supremum
  `optMax f E` (attained at `OPT(E)` for Schur-concave `f` by Fact 2) and
  `min_{ℓ ∈ Δ(E)} g(ℓ)` the infimum `optMin g E`; the regret is a supremum over `E_{n,m,q}`
  (`⊥` if the class is empty).
* `E[f(A(E))]` is the Bochner integral of `ω ↦ f(A_ω(E))` over the policy's probability space.
* A deterministic policy `P` is the randomized policy on the one-point space (`detRegMax`, …).
* `Reg_{(n,:,:)}` (p. 5 convention, Appendix C) takes the supremum also over `m ∈ ℕ` and `q > 0`.
* `CR^max_{n,f}(A)` is the supremum of the `α > 0` with `Reg^max_{(n,:,:),α,f}(A) ≤ 0` (the paper's
  "largest α"), `CR^min_{n,g}(A)` the infimum of the `α > 0` with `Reg^min_{(n,:,:),α,g}(A) ≤ 0`
  ("smallest α"); in `EReal`, so an empty set gives `⊥` resp. `⊤`.
-/

namespace WaterFillingMinimax

open Finset MeasureTheory

/-- `max_{ℓ ∈ Δ(E)} f(ℓ)`, as a supremum in `EReal`. -/
noncomputable def optMax {n m : ℕ} (f : (Fin n → ℝ) → ℝ) (E : Fin m → Request n) : EReal :=
  ⨆ ℓ ∈ loadSet E, (f ℓ : EReal)

/-- `min_{ℓ ∈ Δ(E)} g(ℓ)`, as an infimum in `EReal`. -/
noncomputable def optMin {n m : ℕ} (g : (Fin n → ℝ) → ℝ) (E : Fin m → Request n) : EReal :=
  ⨅ ℓ ∈ loadSet E, (g ℓ : EReal)

/-- `c^max_{α,f}(A, E) = α · max_{ℓ ∈ Δ(E)} f(ℓ) - E[f(A(E))]` (p. 5). -/
noncomputable def costMax {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (α : ℝ)
    (f : (Fin n → ℝ) → ℝ) (μ : Measure Ω) (A : Ω → PolicyFn n) (E : Fin m → Request n) :
    EReal :=
  (α : EReal) * optMax f E - ((∫ ω, f (load (A ω) E) ∂μ : ℝ) : EReal)

/-- `c^min_{α,g}(A, E) = E[g(A(E))] - α · min_{ℓ ∈ Δ(E)} g(ℓ)` (p. 5). -/
noncomputable def costMin {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (α : ℝ)
    (g : (Fin n → ℝ) → ℝ) (μ : Measure Ω) (A : Ω → PolicyFn n) (E : Fin m → Request n) :
    EReal :=
  ((∫ ω, g (load (A ω) E) ∂μ : ℝ) : EReal) - (α : EReal) * optMin g E

/-- `Reg^max_{(n,m,q),α,f}(A) = sup_{E ∈ E_{n,m,q}} c^max_{α,f}(A, E)` (p. 6, oblivious adversary). -/
noncomputable def regMax {Ω : Type*} [MeasurableSpace Ω] (n m : ℕ) (q α : ℝ)
    (f : (Fin n → ℝ) → ℝ) (μ : Measure Ω) (A : Ω → PolicyFn n) : EReal :=
  ⨆ E ∈ seqClass n m q, costMax α f μ A E

/-- `Reg^min_{(n,m,q),α,g}(A) = sup_{E ∈ E_{n,m,q}} c^min_{α,g}(A, E)` (p. 6, oblivious adversary). -/
noncomputable def regMin {Ω : Type*} [MeasurableSpace Ω] (n m : ℕ) (q α : ℝ)
    (g : (Fin n → ℝ) → ℝ) (μ : Measure Ω) (A : Ω → PolicyFn n) : EReal :=
  ⨆ E ∈ seqClass n m q, costMin α g μ A E

/-- `Reg^max` of a deterministic policy `P` (the one-point probability space). -/
noncomputable def detRegMax (n m : ℕ) (q α : ℝ) (f : (Fin n → ℝ) → ℝ) (P : PolicyFn n) : EReal :=
  regMax n m q α f (Measure.dirac ()) (fun _ : Unit => P)

/-- `Reg^min` of a deterministic policy `P` (the one-point probability space). -/
noncomputable def detRegMin (n m : ℕ) (q α : ℝ) (g : (Fin n → ℝ) → ℝ) (P : PolicyFn n) : EReal :=
  regMin n m q α g (Measure.dirac ()) (fun _ : Unit => P)

/-- `Reg^max_{(n,:,:),α,f}(A)`: the supremum of `Reg^max_{(n,m,q),α,f}(A)` over `m ∈ ℕ`, `q > 0`. -/
noncomputable def regMaxAll {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) (α : ℝ)
    (f : (Fin n → ℝ) → ℝ) (μ : Measure Ω) (A : Ω → PolicyFn n) : EReal :=
  ⨆ (m : ℕ) (q : ℝ) (_ : 0 < q), regMax n m q α f μ A

/-- `Reg^min_{(n,:,:),α,g}(A)`: the supremum of `Reg^min_{(n,m,q),α,g}(A)` over `m ∈ ℕ`, `q > 0`. -/
noncomputable def regMinAll {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) (α : ℝ)
    (g : (Fin n → ℝ) → ℝ) (μ : Measure Ω) (A : Ω → PolicyFn n) : EReal :=
  ⨆ (m : ℕ) (q : ℝ) (_ : 0 < q), regMin n m q α g μ A

/-- `Reg^max_{(n,:,:),α,f}` of a deterministic policy. -/
noncomputable def detRegMaxAll (n : ℕ) (α : ℝ) (f : (Fin n → ℝ) → ℝ) (P : PolicyFn n) : EReal :=
  regMaxAll n α f (Measure.dirac ()) (fun _ : Unit => P)

/-- `CR^max_{n,f}(A)` (p. 6 and Appendix C, p. 35): the supremum (the paper's "largest") of the
comparison factors `α > 0` with `Reg^max_{(n,:,:),α,f}(A) ≤ 0`. -/
noncomputable def crMax {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) (f : (Fin n → ℝ) → ℝ)
    (μ : Measure Ω) (A : Ω → PolicyFn n) : EReal :=
  sSup {a : EReal | ∃ α : ℝ, 0 < α ∧ a = (α : EReal) ∧ regMaxAll n α f μ A ≤ 0}

/-- `CR^min_{n,g}(A)` (p. 6 and Appendix C, p. 35): the infimum (the paper's "smallest") of the
comparison factors `α > 0` with `Reg^min_{(n,:,:),α,g}(A) ≤ 0`. -/
noncomputable def crMin {Ω : Type*} [MeasurableSpace Ω] (n : ℕ) (g : (Fin n → ℝ) → ℝ)
    (μ : Measure Ω) (A : Ω → PolicyFn n) : EReal :=
  sInf {a : EReal | ∃ α : ℝ, 0 < α ∧ a = (α : EReal) ∧ regMinAll n α g μ A ≤ 0}

/-- `CR^max_{n,f}` of a deterministic policy. -/
noncomputable def detCrMax (n : ℕ) (f : (Fin n → ℝ) → ℝ) (P : PolicyFn n) : EReal :=
  crMax n f (Measure.dirac ()) (fun _ : Unit => P)

/-- `CR^min_{n,g}` of a deterministic policy. -/
noncomputable def detCrMin (n : ℕ) (g : (Fin n → ℝ) → ℝ) (P : PolicyFn n) : EReal :=
  crMin n g (Measure.dirac ()) (fun _ : Unit => P)

/-- Nash social welfare `NSW(ℓ) = (Π_i ℓ(i))^{1/n}` (Lemma 5, p. 35). -/
noncomputable def nsw (n : ℕ) (ℓ : Fin n → ℝ) : ℝ :=
  (∏ i, ℓ i) ^ (1 / (n : ℝ))

/-- The Maximin objective `min_{i ∈ [n]} ℓ(i)` (Lemma 6, p. 37). -/
noncomputable def maximinObj (n : ℕ) (ℓ : Fin n → ℝ) : ℝ :=
  ⨅ i, ℓ i

/-- The Minimax (makespan) objective `max_{i ∈ [n]} ℓ(i)` (Lemma 7, p. 37, printed `min`; see the
Lemma 7 item for the typo repair). -/
noncomputable def minimaxObj (n : ℕ) (ℓ : Fin n → ℝ) : ℝ :=
  ⨆ i, ℓ i

/-- Fractional matching with capacity `c`: `FM_c(x) = Σ_i min(c, x(i))` (Lemma 8, p. 38). -/
noncomputable def fracMatch (n : ℕ) (c : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, min c (x i)

/-- The harmonic number `H_k = Σ_{i ≤ k} 1/i`, `H_0 = 0` (p. 35), as a real number. -/
noncomputable def harm (k : ℕ) : ℝ := (harmonic k : ℝ)

/-- Definition 8 (p. 38): `M_k = (1/k) Σ_{i=0}^{k} min(1, H_k - H_i)`. -/
noncomputable def fmSeq (k : ℕ) : ℝ :=
  (1 / (k : ℝ)) * ∑ i ∈ range (k + 1), min 1 (harm k - harm i)

/-- A separable concave profile (Appendix C.5, p. 39): `φ : ℝ_{≥0} → ℝ_{≥0}` concave and
non-decreasing. -/
def IsSepConcaveProfile (φ : ℝ → ℝ) : Prop :=
  ConcaveOn ℝ (Set.Ici 0) φ ∧ MonotoneOn φ (Set.Ici 0) ∧ ∀ x, 0 ≤ x → 0 ≤ φ x

/-- The separable objective `f(x) = Σ_i φ(x(i))` (Appendix C.5, p. 39). -/
def sepObj (n : ℕ) (φ : ℝ → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, φ (x i)

end WaterFillingMinimax


