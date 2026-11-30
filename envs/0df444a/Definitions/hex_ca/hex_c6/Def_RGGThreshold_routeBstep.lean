-- Prove2me | Definitions.hex_ca.hex_c6.Def_RGGThreshold_routeBstep
-- name    : RGGThreshold_routeBstep
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T07:01:13.335574+00:00
-- url     : https://prove2.me/theorems/cac6ce55-ef6e-5b11-815f-695c38f7c9dd
-- title:
--   One-step objects for the induction of Lemma 5.1 on the $t$-array: column update, column law, Setup $(\star)$, $f(H_s)$, one-step $\lambda$-sum
-- statement:
--   Objects used to state the one-step bound of the induction of Lemma 5.1 (Hunter–Milojević–Sudakov) on the coordinate array $t$ (0-based columns).
--
--   1. $t[v\leftarrow u]$: the array $t$ with column $v$ replaced by $u$; the **column law** makes $u_i\sim\sigma_{d-v}$ independent for $i>v$ (and $u_i=0$ otherwise).
--   2. The **residual length** $r_i(v)=\prod_{l<v}\sqrt{1-t_{il}^2}$, so that after revealing column $v$ one has $\langle W_i,W_v\rangle=\langle\pi_v(W_i),\pi_v(W_v)\rangle+u_i\,r_i(v)\,r_v(v)$.
--   3. The **agreement set** of $x=t_{iv}$: the edge $vi$ of the geometric graph (threshold $\tau$) agrees with $H$; and **Setup** $(\star)$: the entries $t_{iv}$, $i>v$, independent with law $\sigma_{d-v}$ conditioned on their agreement sets (Lemma 5.2(b)).
--   4. $\prod_{lo\le i<j}\Phi_{sij}$, the exponent $f(H_s)=\kappa_\triangle N_\triangle(H_s)/\sqrt d+\kappa_\square N_\square(H_s)/d+\kappa_\diamond N_\diamond(H_s)/d$ of the induced subgraph on $\{s,\dots,n-1\}$, and the one-step sum
--   $$L_v=\frac1{\sqrt d}\sum_{v<i<j}\lambda_{vi}\lambda_{vj}\lambda_{ij}+\frac1d\sum_{v<r}\sum_{v<i<j}\lambda_{vi}\lambda_{vj}\lambda_{ri}\lambda_{rj}\big(1+\lambda_{ij}(z_p-\lambda_{ij})+\lambda_{vr}(z_p-\lambda_{vr})\big)$$
--   appearing on the right of Lemma 5.4.
-- source:
--   Hunter–Milojević–Sudakov, arXiv:2607.22480 (STOC 2027 #822), Lemma 5.1, Lemma 5.2, Setup (⋆), Lemma 5.4, pp.14–20

import Mathlib
import Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB
import Definitions.hex_cc.hex_1d.Def_RGGThreshold_PhiS

open MeasureTheory

namespace RGGThreshold

/-- Replace column `v` of the array `t` by `u`. -/
def colUpd {n : ℕ} (t : Fin n → Fin n → ℝ) (v : Fin n) (u : Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i k => if k = v then u i else t i k

/-- The law of column `v` of the `t`-array: `t i v ∼ sphMarg (d - v)` for `v < i`, `δ₀` otherwise. -/
noncomputable def colLaw (n d : ℕ) (v : Fin n) : Measure (Fin n → ℝ) :=
  Measure.pi fun i : Fin n => tComp n d i v

/-- Residual length `r_i(v) = ∏_{l<v} √(1 - t i l²)` of row `i` after the first `v` columns. -/
noncomputable def rres {n : ℕ} (t : Fin n → Fin n → ℝ) (i : Fin n) (v : ℕ) : ℝ :=
  ∏ l : Fin n, (if l.val < v then Real.sqrt (1 - t i l ^ 2) else 1)

/-- The set of values `x` of `t i v` for which the edge `{v, i}` of `tGraph τ` agrees with `H`,
given the columns `< v` of `t`: `⟨W_i, W_v⟩ = ipUpTo v W i v + x r_i(v) r_v(v)`. -/
def agreeI {n : ℕ} (τ : ℝ) (H : SimpleGraph (Fin n)) (v : Fin n) (t : Fin n → Fin n → ℝ)
    (i : Fin n) : Set ℝ :=
  {x | (τ ≤ ipUpTo v.val (tW t) i v + x * rres t i v.val * rres t v v.val) ↔ H.Adj v i}

/-- Setup (⋆) on the `t`-array: the entries `t i v`, `v < i`, are independent with law
`sphMarg (d - v)` conditioned on `agreeI τ H v t i`. -/
noncomputable def starLaw (n d : ℕ) (τ : ℝ) (H : SimpleGraph (Fin n)) (v : Fin n)
    (t : Fin n → Fin n → ℝ) : Measure (Fin n → ℝ) :=
  Measure.pi fun i : Fin n =>
    if v < i then ProbabilityTheory.cond (sphMarg (d - v.val)) (agreeI τ H v t i)
    else Measure.dirac 0

instance starLaw.instIsFiniteMeasure (n d : ℕ) (τ : ℝ) (H : SimpleGraph (Fin n)) (v : Fin n)
    (t : Fin n → Fin n → ℝ) : IsFiniteMeasure (starLaw n d τ H v t) := by
  unfold starLaw
  have : ∀ i : Fin n, IsFiniteMeasure (if v < i then ProbabilityTheory.cond (sphMarg (d - v.val))
      (agreeI τ H v t i) else Measure.dirac (0 : ℝ)) := by
    intro i
    split_ifs <;> infer_instance
  infer_instance

/-- `∏_{lo ≤ i < j} Φ_{s i j}`. -/
noncomputable def phiProd {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (lo s : ℕ)
    (W : Fin n → Fin n → ℝ) : ℝ :=
  ∏ i : Fin n, ∏ j : Fin n, if lo ≤ i.val ∧ i < j then PhiS p d H s W i j else 1

/-- The exponent `f(H_s)` of Lemma 5.1 for the induced subgraph on `tailSet n s`. -/
noncomputable def fHs {n : ℕ} (d : ℕ) (p : ℝ) (H : SimpleGraph (Fin n)) (s : ℕ) : ℝ :=
  kappaTri p * signedTri p H (tailSet n s) / Real.sqrt d +
    kappaC4 p * signedC4 p H (tailSet n s) / d + kappaDia p * signedDia p H (tailSet n s) / d

/-- The right-hand side of Lemma 5.4 without the nonpositive term:
`d^{-1/2} ∑_{v<i<j} λ_{vi}λ_{vj}λ_{ij} + d^{-1} ∑_{v<r} ∑_{v<i<j} λ_{vi}λ_{vj}λ_{ri}λ_{rj}
(1 + λ_{ij}(z_p - λ_{ij}) + λ_{vr}(z_p - λ_{vr}))`. -/
noncomputable def lsumStep {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : Fin n) : ℝ :=
  (∑ i : Fin n, ∑ j : Fin n,
      if v < i ∧ i < j then lam p H v i * lam p H v j * lam p H i j else 0) / Real.sqrt d +
  (∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n,
      if v < r ∧ v < i ∧ i < j then
        lam p H v i * lam p H v j * lam p H r i * lam p H r j *
          (1 + lam p H i j * (zp p - lam p H i j) + lam p H v r * (zp p - lam p H v r))
      else 0) / d

end RGGThreshold


