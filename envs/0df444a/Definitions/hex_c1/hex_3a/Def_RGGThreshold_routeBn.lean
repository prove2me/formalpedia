-- Prove2me | Definitions.hex_c1.hex_3a.Def_RGGThreshold_routeBn
-- name    : RGGThreshold_routeBn
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T07:35:52.710076+00:00
-- url     : https://prove2.me/theorems/c13a1109-2248-595c-aff4-48ed2a4f4105
-- title:
--   Log-$n$ projection event and the exponent $S^\prime$ of Lemma 7.4
-- statement:
--   Two groups of objects for the route-B proof of Theorem 1.2 of Hunter–Milojević–Sudakov.
--
--   1. **Projection event with threshold** $10\sqrt{n\log n}/d$: $\Pi_s$ holds for a coordinate matrix $W$ when $|\langle\pi_s(w_i),\pi_s(w_i)\rangle-s/d|\le10\sqrt{n\log n}/d$ and $|\langle\pi_s(w_i),\pi_s(w_j)\rangle|\le10\sqrt{n\log n}/d$ for all $s\le i<j$ (0-based). The event $F$ is $\bigwedge_{s=1}^n(T_s\wedge\Pi_s)$ with the truncation events $T_s$ of Definition 2.4 (threshold $10\sqrt{\log d/d}$). Replacing $\log d$ by $\log n$ in $\Pi_s$ keeps every error term of the induction polylogarithmic in $n$ even for astronomically large $d$, while $F$ still holds with high probability.
--
--   2. **The exponent of Lemma 7.4.** With the revealed coordinates $x_i=t_{iv}r_i(v)$, their truncations $u_i=x_i\mathbf 1\{|x_i|\le10\sqrt{\log d/d}\}$, $\beta_{ij}=\sqrt d\,u_iu_j$, $\alpha_{sij}=\mp z_p\pm\sqrt d\langle\pi_v(w_i),\pi_v(w_j)\rangle$ (upper signs on edges), $\lambda_{sij}=\pm\lambda(\alpha_{sij})$, $q_{sij}=\lambda_{ij}(z_p-\lambda_{ij})\sum_{r>v}\lambda_{ir}\lambda_{jr}/\sqrt d$, the boundary sum $A_v$ of Claim 7.3 and
--   $$S^\prime=\sum_{v<i<j}(\lambda_{sij}+q_{sij})\beta_{ij}-\sum_{v<i<j}\lambda(\alpha_{sij})\big(\lambda(\alpha_{sij})+\alpha_{sij}\big)\frac{\beta_{ij}^2}{2}.$$
-- source:
--   Hunter–Milojević–Sudakov, arXiv:2607.22480 (STOC 2027 #822), Definition 2.4, Claims 7.1, 7.3, Lemma 7.4, pp.9, 24–25

import Mathlib
import Definitions.hex_ca.hex_c6.Def_RGGThreshold_routeBstep

open MeasureTheory

namespace RGGThreshold

/-- The projection event `Π_s` of Definition 2.4 with threshold `10 √(n log n)/d`
(the paper's `10 √(n log d)/d` with `log d` replaced by `log n`), on a coordinate matrix `W`. -/
def projWn {n : ℕ} (d s : ℕ) (W : Fin n → Fin n → ℝ) : Prop :=
  (∀ i : Fin n, s < i.val + 1 →
    |ipUpTo s W i i - (s : ℝ) / d| ≤ 10 * Real.sqrt (n * Real.log n) / d) ∧
  (∀ i j : Fin n, s < i.val + 1 → i < j →
    |ipUpTo s W i j| ≤ 10 * Real.sqrt (n * Real.log n) / d)

/-- The vector event `F = ⋀_{s=1}^n (T_s ∧ Π_s)` on the coordinate matrix `tW t`, with truncation
threshold `10 √(log d / d)` and projection threshold `10 √(n log n)/d`. -/
def eventFn (n d : ℕ) : Set (Fin n → Fin n → ℝ) :=
  {t | ∀ s : ℕ, 1 ≤ s → s ≤ n → truncW d s (tW t) ∧ projWn d s (tW t)}

/-- The coordinate `x_i = W'_{iv} = u_i r_i(v)` revealed in column `v`. -/
noncomputable def xco {n : ℕ} (t : Fin n → Fin n → ℝ) (v : Fin n) (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  u i * rres t i v.val

/-- The truncated coordinate `x_i 1{|x_i| ≤ 10 √(log d / d)}` (the paper's `u_i(s)`). -/
noncomputable def xtr {n : ℕ} (d : ℕ) (t : Fin n → Fin n → ℝ) (v : Fin n) (u : Fin n → ℝ)
    (i : Fin n) : ℝ :=
  if |xco t v u i| ≤ 10 * Real.sqrt (Real.log d / d) then xco t v u i else 0

open Classical in
/-- `α_{sij} = ∓ z_p ± √d ⟨π_v(w_i), π_v(w_j)⟩`, so that `Φ_{v,ij} = Φ(α_{sij})`. -/
noncomputable def alphaS {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : ℕ)
    (W : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  if H.Adj i j then -zp p + Real.sqrt d * ipUpTo v W i j else zp p - Real.sqrt d * ipUpTo v W i j

open Classical in
/-- `λ_{sij} = ± λ(α_{sij})` (sign `+` on edges of `H`). -/
noncomputable def lamS {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : ℕ)
    (W : Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  if H.Adj i j then millsLam (alphaS p d H v W i j) else -millsLam (alphaS p d H v W i j)

/-- `q_{sij} = λ_{ij}(z_p - λ_{ij}) ∑_{r>v} λ_{ir}λ_{jr} / √d` (Claim 7.3). -/
noncomputable def qS {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : Fin n) (i j : Fin n) :
    ℝ :=
  lam p H i j * (zp p - lam p H i j) *
    (∑ r : Fin n, if v < r then lam p H i r * lam p H j r else 0) / Real.sqrt d

/-- The boundary part `A_v` of `Z_v` (terms with `i = v` or `r = v`), Claim 7.3. -/
noncomputable def Avert {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) (v : Fin n)
    (W : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin n,
    if v ≤ i ∧ i < j ∧ v ≤ r ∧ (i = v ∨ r = v) then
      lam p H i j * lam p H i r * lam p H j r * (zp p - lam p H i j) * ipUpTo v.val W i j
    else 0

/-- The exponent `S' = ∑_{v<i<j} (λ_{sij} + q_{sij}) β_{ij} - Y'` with `β_{ij} = √d x_i x_j` and
`Y' = ∑_{v<i<j} λ(α_{sij})(λ(α_{sij}) + α_{sij}) β_{ij}²/2 ≥ 0` (Claim 7.1 combined with
Lemma 4.1 (6) and Claim 7.3). -/
noncomputable def Sstar {n : ℕ} (p : ℝ) (d : ℕ) (H : SimpleGraph (Fin n)) (v : Fin n)
    (W : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if v < i ∧ i < j then
      (lamS p d H v.val W i j + qS p d H v i j) * (Real.sqrt d * (x i * x j)) -
        millsLam (alphaS p d H v.val W i j) *
          (millsLam (alphaS p d H v.val W i j) + alphaS p d H v.val W i j) *
          (Real.sqrt d * (x i * x j)) ^ 2 / 2
    else 0

end RGGThreshold


