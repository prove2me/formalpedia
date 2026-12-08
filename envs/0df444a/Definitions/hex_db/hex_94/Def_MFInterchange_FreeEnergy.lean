-- Prove2me | Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy
-- name    : MFInterchange_FreeEnergy
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:58.54434+00:00
-- url     : https://prove2.me/theorems/db9402eb-3256-54ee-9c6d-ada8f9dfc24d
-- title:
--   Free energy $F_\beta$, spinodal and critical inverse temperatures, rounding map
-- statement:
--   Vectors $x\in\mathbb R^d$ are functions on $[d]$. $\Delta_d=\{x\ge0,\sum x_i=1\}$ (C.41), $\Delta^\downarrow_d=\{x_1\ge\dots\ge x_d\ge0,\sum x_i=1\}$ (1.2); entropy $H(x)=-\sum x_i\log x_i$ with $0\log0=0$; $F_\beta(x)=\frac\beta2\sum x_i^2+H(x)$ (1.2), (3.22); $F_0=\max_{\Delta^\downarrow_d}F_\beta$ (Lemma C.5); $\beta_d(r)=\frac{r+d-1}{r-1}\log r$, $\beta_{\min}(d)=\inf_{r>1}\beta_d(r)$ (1.5), (3.23); $\beta_c(d)=\frac{2(d-1)}{d-2}\log(d-1)$ (1.3); $u=(1/d,\dots,1/d)$; $x_r=(r,1,\dots,1)/(r+d-1)$ (C.50); $x_c=x_{(d-1)^2}$ (3.28); the sets of global and of local maximizers of $F_\beta$ on $\Delta^\downarrow_d$; the rational factor $p_1(\lambda;d)/p_2(\lambda;d)=\prod_{i<j}(\lambda_i-\lambda_j+j-i)^2/[\prod_{i<j}(j-i)\prod_i\prod_{r=1}^{d-i}(\lambda_i+r)]$ (C.4); the integer composition $\hat R_n(x)$ (D.26) and the predicate $\lambda=R_n(x)$ (D.28) (the rows of $\lambda$ are the decreasing rearrangement of $\hat R_n(x)$); legal paths ($\eta_j\sim\eta_{j+1}$).
--
--   **Formalization Note.** $\beta_{\min}(d)$ is printed as a minimum over the open set $r>1$; it is defined as the infimum (attained for $d\ge3$, Section C.2). $F_0$ is `sSup` of $F_\beta$ over the non-empty compact $\Delta^\downarrow_d$, where $F_\beta$ is continuous, so it is the maximum.
-- source:
--   Escobar, Lin, Ragone, Stubbs, arXiv:2610.01987v2: (1.2)–(1.5) p. 4; (3.22)–(3.24) p. 16; (3.27)–(3.29) pp. 16–17; (C.4)–(C.6) p. 25; (C.41), (C.43), (C.50) pp. 28–29; (D.26)–(D.28) p. 35

import Mathlib
import Definitions.hex_e3.hex_30.Def_MFInterchange_Model

open Matrix

/-!
# Free energy, spinodal and critical inverse temperatures, rounding map

Escobar, Lin, Ragone, Stubbs, arXiv:2610.01987v2: (1.2)–(1.5) p. 4; (3.22)–(3.24) p. 16;
(3.27)–(3.29) pp. 16–17; Lemma C.1 (C.4)–(C.6) p. 25; (C.41), (C.43), (C.50) pp. 28–29;
(D.26)–(D.28) p. 35.

**Formalization Note.** Vectors `x ∈ ℝ^d` are functions `Fin d → ℝ` (index `i` is coordinate
`i+1`). The entropy uses `Real.negMulLog`, so `0 log 0 = 0`. `β_min(d)` is printed as a minimum
over the open set `r > 1`; it is defined here as the infimum `sInf {β_d(r) : r > 1}` (the set is
nonempty and bounded below by `0`, so this is a genuine infimum; it is attained for `d ≥ 3`).
`F_0 = max_{Δ↓_d} F_β` is `sSup (F_β '' Δ↓_d)`, the supremum of a continuous function over a
nonempty compact set for `d ≥ 1`. The rounding map `R_n(x) = (R̂_n(x))↓` is encoded by the predicate
`IsRounding n x λ`: the multiset of row lengths of `λ ∈ Ω_{n,d}` is the multiset of the entries of
`R̂_n(x)`; since a diagram is determined by its sorted rows, this says exactly `λ = R_n(x)`.
-/

namespace MFInterchange

/-- The simplex `Δ_d = {x ∈ ℝ^d_{≥0} : ∑ x_i = 1}`, Eq. (C.41). -/
def simplex (d : ℕ) : Set (Fin d → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- The ordered simplex `Δ↓_d = {x : x_1 ≥ ⋯ ≥ x_d ≥ 0, ∑ x_i = 1}`, Eq. (1.2), (3.22). -/
def orderedSimplex (d : ℕ) : Set (Fin d → ℝ) :=
  {x | Antitone x ∧ (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1}

/-- The entropy `H(x) = −∑ x_i log x_i` (`0 log 0 = 0`), Lemma C.1. -/
noncomputable def entropy {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i, Real.negMulLog (x i)

/-- The free energy `F_β(x) = (β/2) ∑ x_i² − ∑ x_i log x_i`, Eq. (1.2), (3.22), (C.23). -/
noncomputable def Fβ {d : ℕ} (β : ℝ) (x : Fin d → ℝ) : ℝ :=
  β / 2 * ∑ i, x i ^ 2 + entropy x

/-- `F_0 = max_{x ∈ Δ↓_d} F_β(x)`, Lemma C.5. -/
noncomputable def F0 (d : ℕ) (β : ℝ) : ℝ := sSup (Fβ β '' orderedSimplex d)

/-- `β_d(r) = ((r + d − 1)/(r − 1)) log r`, Eq. (3.23). -/
noncomputable def βd (d : ℕ) (r : ℝ) : ℝ := (r + d - 1) / (r - 1) * Real.log r

/-- The lower spinodal inverse temperature `β_min(d) = min_{r > 1} β_d(r)`, Eq. (1.5), (3.23). -/
noncomputable def βmin (d : ℕ) : ℝ := sInf (βd d '' Set.Ioi 1)

/-- The critical inverse temperature `β_c(d) = (2(d − 1)/(d − 2)) log(d − 1)`, Eq. (1.3), (3.24). -/
noncomputable def βc (d : ℕ) : ℝ := 2 * ((d : ℝ) - 1) / ((d : ℝ) - 2) * Real.log ((d : ℝ) - 1)

/-- The uniform distribution `u = (1/d, …, 1/d)`. -/
noncomputable def unif (d : ℕ) : Fin d → ℝ := fun _ => 1 / (d : ℝ)

/-- `x_r = (r, 1, …, 1)/(r + d − 1)`, Eq. (C.50). -/
noncomputable def xr (d : ℕ) (r : ℝ) : Fin d → ℝ :=
  fun i => if (i : ℕ) = 0 then r / (r + d - 1) else 1 / (r + d - 1)

/-- `x_c = x_{(d−1)²} = ((d−1)/d, 1/(d(d−1)), …, 1/(d(d−1)))`, Eq. (3.28). -/
noncomputable def xc (d : ℕ) : Fin d → ℝ := xr d (((d : ℝ) - 1) ^ 2)

/-- The set of global maximizers of `F_β` on `Δ↓_d`. -/
def globalMaxSet (d : ℕ) (β : ℝ) : Set (Fin d → ℝ) :=
  {x | x ∈ orderedSimplex d ∧ ∀ y ∈ orderedSimplex d, Fβ β y ≤ Fβ β x}

/-- The set of local maximizers of `F_β` on `Δ↓_d`. -/
def localMaxSet (d : ℕ) (β : ℝ) : Set (Fin d → ℝ) :=
  {x | x ∈ orderedSimplex d ∧ IsLocalMaxOn (Fβ β) (orderedSimplex d) x}

/-- The rational factor `p_1(λ; d)/p_2(λ; d)` of Eq. (C.4)–(C.5):
`∏_{i<j} (λ_i − λ_j + j − i)² / ((∏_{i<j} (j − i)) (∏_{i=1}^d ∏_{r=1}^{d−i} (λ_i + r)))`. -/
noncomputable def p1p2 {d n : ℕ} (lam : Omega d n) : ℝ :=
  (∏ i : Fin d, ∏ j : Fin d,
      if i < j then (((rows lam i : ℝ) - rows lam j + ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) ^ 2) else 1) /
    ((∏ i : Fin d, ∏ j : Fin d, if i < j then (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) else 1) *
      ∏ i : Fin d, ∏ r ∈ Finset.Icc 1 (d - 1 - (i : ℕ)), ((rows lam i : ℝ) + r))

/-- The integer composition `R̂_n(x)`, Eq. (D.26): `⌊n x_i⌋` for `i < d`, and
`n − ∑_{i<d} ⌊n x_i⌋` for the last coordinate. -/
noncomputable def Rhat {d : ℕ} (n : ℕ) (x : Fin d → ℝ) : Fin d → ℤ := fun i =>
  if (i : ℕ) + 1 < d then ⌊(n : ℝ) * x i⌋
  else (n : ℤ) - ∑ k : Fin d, if (k : ℕ) + 1 < d then ⌊(n : ℝ) * x k⌋ else 0

/-- `λ = R_n(x)`, Eq. (D.28): the decreasing rearrangement of `R̂_n(x)` is the row vector of `λ`. -/
def IsRounding {d : ℕ} (n : ℕ) (x : Fin d → ℝ) (lam : Omega d n) : Prop :=
  Multiset.map (fun i => (rows lam i : ℤ)) Finset.univ.val = Multiset.map (Rhat n x) Finset.univ.val

/-- A legal path `η_0, …, η_ℓ` in the one-box-move graph on `Ω_{n,d}`: consecutive diagrams are
related by `∼`. -/
def IsLegalPath {d n : ℕ} (η : ℕ → Omega d n) (ℓ : ℕ) : Prop :=
  ∀ j < ℓ, Adj (η j) (η (j + 1))

end MFInterchange


