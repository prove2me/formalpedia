-- Prove2me | Definitions.hex_9d.hex_6b.Def_RGGThreshold_rbtf
-- name    : RGGThreshold_rbtf
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:13:09.683108+00:00
-- url     : https://prove2.me/theorems/9d6bcc20-0332-5394-b82f-b1ae67b1fe36
-- title:
--   Hypothesis bundles for the final calculation of Lemma 7.4
-- statement:
--   Hypothesis bundles and auxiliary quantities for the final calculation of Lemma 7.4 (spectral-free form) in Hunter–Milojević–Sudakov.
--
--   1. $\mathrm{RbtRange}(C,B,n,p,d)$ is the parameter range $n^{-1/5}(\log n)^B\le p\le 1/3$, $d\ge C n^2p(\log n)^B$, $d\ge n^{12/5}$, $d\ge n^3p^3$.
--   2. $\mathrm{RbtHyp}(K,C_1,B_1,p,d,H,v,W,m,e,f)$ says that $H$ is weakly pseudorandom ($\mathcal E_w$ with constant $K$), $v+1<n$, the projection event $\Pi_v$ holds for the coordinate matrix $W$, the vectors $m,e,f$ vanish at indices $\le v$, and for $i>v$ they approximate the moments of the revealed coordinates as in Proposition 6.1: $m_i\approx \lambda_{vi}/\sqrt d+\lambda_{vi}(z_p-\lambda_{vi})\langle\pi_v(w_i),\pi_v(w_v)\rangle$, $e_i\approx(1+z_p\lambda_{vi})/d$, $0\le f_i\le C_1(\log n)^{B_1}/d^2$.
--   3. The sums $T_1=\sum_{v<i<j}\lambda_{vi}\lambda_{vj}\lambda_{ij}$, $T_2=\sum_{v<r}\sum_{v<i<j}\lambda_{vi}\lambda_{vj}\lambda_{ri}\lambda_{rj}\lambda_{ij}(z_p-\lambda_{ij})$ and $T_3=\sum_{v<r}\sum_{v<i<j}\lambda_{vi}\lambda_{vj}\lambda_{ri}\lambda_{rj}(1+\lambda_{vr}(z_p-\lambda_{vr}))$, so that the one-step sum of Lemma 5.4 is $T_1/\sqrt d+(T_2+T_3)/d$.
--   4. The scales $R_0=\sqrt d\,n\,(p+\sqrt{n/d})$ and $A_0=p\sqrt n+n\sqrt n/\sqrt d$ for the row sums of $M$ and the entries of $Mm$.
-- source:
--   Hunter–Milojević–Sudakov, Distinguishability Threshold for Random Geometric Graphs, arXiv:2607.22480, Section 8.3 (pp. 30–33), Proposition 6.1, Lemmas 8.6–8.7

import Mathlib
import Definitions.hex_2c.hex_44.Def_RGGThreshold_rbt

namespace RGGThreshold

/-- The parameter range of Lemma 7.4 (spectral-free form) with constants `C`, `B`:
`p ≥ n^{-1/5} (log n)^B`, `p ≤ 1/3`, `d ≥ C n² p (log n)^B`, `d ≥ n^{12/5}`, `d ≥ n³ p³`. -/
def RbtRange (C : ℝ) (B : ℕ) (n : ℕ) (p : ℝ) (d : ℕ) : Prop :=
  (n : ℝ) ^ (-(1 / 5 : ℝ)) * Real.log n ^ B ≤ p ∧ p ≤ 1 / 3 ∧
    C * (n : ℝ) ^ 2 * p * Real.log n ^ B ≤ d ∧ (n : ℝ) ^ (12 / 5 : ℝ) ≤ d ∧
    (n : ℝ) ^ 3 * p ^ 3 ≤ d

/-- The hypotheses of the final calculation of Lemma 7.4: `H` is weakly pseudorandom, `v + 1 < n`,
the projection event `Π_v` holds for `W`, the vectors `m, e, f` vanish at indices `≤ v`, and for
`i > v` they approximate the first, second and fourth moments of the revealed coordinates as in
Proposition 6.1 (with constants `C₁`, `B₁`). -/
def RbtHyp (K C₁ : ℝ) (B₁ : ℕ) {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : Fin n)
    (W : Fin n → Fin n → ℝ) (m e f : Fin n → ℝ) : Prop :=
  InEw K n p H ∧ v.val + 1 < n ∧ projWn d v.val W ∧
    (∀ i, ¬ v < i → m i = 0 ∧ e i = 0 ∧ f i = 0) ∧
    (∀ i, v < i → |m i - (lam p H v i / Real.sqrt d +
        lam p H v i * (zp p - lam p H v i) * ipUpTo v.val W i v)| ≤
      C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * n / (d * Real.sqrt d)) ∧
    (∀ i, v < i → |e i - (1 + zp p * lam p H v i) / d| ≤
      C₁ * Real.log n ^ B₁ * Real.log d ^ B₁ * Real.sqrt n / (d * Real.sqrt d)) ∧
    (∀ i, v < i → 0 ≤ f i ∧ f i ≤ C₁ * Real.log n ^ B₁ / (d : ℝ) ^ 2)

/-- `T₁ = ∑_{v<i<j} λ_{vi} λ_{vj} λ_{ij}`. -/
noncomputable def rbtT1 {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) (v : Fin n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if v < i ∧ i < j then lam p H v i * lam p H v j * lam p H i j else 0

/-- `T₂ = ∑_{v<r} ∑_{v<i<j} λ_{vi} λ_{vj} λ_{ri} λ_{rj} λ_{ij}(z_p - λ_{ij})`. -/
noncomputable def rbtT2 {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) (v : Fin n) : ℝ :=
  ∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n,
    if v < r ∧ v < i ∧ i < j then
      lam p H v i * lam p H v j * lam p H r i * lam p H r j *
        (lam p H i j * (zp p - lam p H i j))
    else 0

/-- `T₃ = ∑_{v<r} ∑_{v<i<j} λ_{vi} λ_{vj} λ_{ri} λ_{rj} (1 + λ_{vr}(z_p - λ_{vr}))`. -/
noncomputable def rbtT3 {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) (v : Fin n) : ℝ :=
  ∑ r : Fin n, ∑ i : Fin n, ∑ j : Fin n,
    if v < r ∧ v < i ∧ i < j then
      lam p H v i * lam p H v j * lam p H r i * lam p H r j *
        (1 + lam p H v r * (zp p - lam p H v r))
    else 0

/-- The row-sum scale `√d · n · (p + √(n/d))` of the matrix `M`. -/
noncomputable def rbtR0 (n : ℕ) (p : ℝ) (d : ℕ) : ℝ :=
  Real.sqrt d * n * (p + Real.sqrt (n / d))

/-- The scale `p √n + n √n / √d` of the vector `M m`. -/
noncomputable def rbtA0 (n : ℕ) (p : ℝ) (d : ℕ) : ℝ :=
  p * Real.sqrt n + n * Real.sqrt n / Real.sqrt d

end RGGThreshold


