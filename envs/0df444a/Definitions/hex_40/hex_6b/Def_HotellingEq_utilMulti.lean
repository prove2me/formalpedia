-- Prove2me | Definitions.hex_40.hex_6b.Def_HotellingEq_utilMulti
-- name    : HotellingEq_utilMulti
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:34.629532+00:00
-- url     : https://prove2.me/theorems/406bb683-f465-5cf1-9a0a-d718c55ef2e0
-- title:
--   Profiles with several candidates per location (App. D.1, D.3)
-- statement:
--   Profiles Ψ = (S, λ) as finitely supported multiplicities c : ℝ →₀ ℕ; Ψ + s, Ψ − s; the utility u(i, Ψ) with the λ-weighted split of the midpoint atoms; u_new; equilibrium and ϵ-equilibrium of D.1; moving a whole location; the value set of Proposition 6; and the D.3 quantities v_L, v_R, u_L, u_R. arXiv:2412.12523v2, PDF pp. 30-31, 34-35.
-- source:
--   arXiv:2412.12523v2, Appendix D.1

import Definitions.hex_de.hex_34.Def_HotellingEq_utilTriple

set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory

/-!
# Appendix D.1: several candidates per location (PDF pp. 30-31, 34-35)

A profile `Ψ = (S, λ)` (distinct sorted locations `s₁ < ⋯ < s_k` with multiplicities `λᵢ > 0`,
`∑ λᵢ = m`) is encoded as a finitely supported multiplicity function `c : ℝ →₀ ℕ`: its support is
`S` and `c sᵢ = λᵢ`.  `Ψ + s` and `Ψ − s` are `c + single s 1` and `c − single s 1`, exactly the
two cases of the paper's definitions.  The dummies `s₀ = −∞`, `s_{k+1} = +∞` have `λ₀ = λ_{k+1} = 0`.
-/

/-- `Ψ = (S, λ)` is a profile of `m` candidates on `Pc`: locations in `Pc`, `∑ λᵢ = m`. -/
def IsMProfile (Pc : Set ℝ) (m : ℕ) (c : ℝ →₀ ℕ) : Prop :=
  (↑c.support : Set ℝ) ⊆ Pc ∧ (c.sum fun _ n => n) = m

/-- `λ` of a possibly-dummy left neighbour (`0` at `−∞`). -/
def multBot (c : ℝ →₀ ℕ) (x : WithBot ℝ) : ℝ := botElim x 0 (fun y => (c y : ℝ))

/-- `λ` of a possibly-dummy right neighbour (`0` at `+∞`). -/
def multTop (c : ℝ →₀ ℕ) (x : WithTop ℝ) : ℝ := topElim x 0 (fun y => (c y : ℝ))

/-- `u(i, Ψ)` (PDF p. 31) for the candidates at location `x = sᵢ`:
`(1/λᵢ)·(F(μ(s_{i−1}, sᵢ), μ(sᵢ, s_{i+1})) − λ_{i−1}F(a, a)/(λ_{i−1} + λᵢ) − λ_{i+1}F(b, b)/(λᵢ + λ_{i+1}))`,
`a = μ(s_{i−1}, sᵢ)`, `b = μ(sᵢ, s_{i+1})`.  Only used for `x` in the support (`λᵢ > 0`). -/
def utilMulti (μ : Measure ℝ) (c : ℝ →₀ ℕ) (x : ℝ) : ℝ :=
  let l := leftNbr c.support x
  let r := rightNbr c.support x
  let a := lowerBd l x
  let b := upperBd x r
  (1 / (c x : ℝ)) *
    (massOf μ (region a b) - multBot c l * atomBot μ a / (multBot c l + c x)
      - multTop c r * atomTop μ b / ((c x : ℝ) + multTop c r))

/-- `Ψ + s`. -/
def addCand (c : ℝ →₀ ℕ) (s : ℝ) : ℝ →₀ ℕ := c + Finsupp.single s 1

/-- `Ψ − s`. -/
def remCand (c : ℝ →₀ ℕ) (s : ℝ) : ℝ →₀ ℕ := c - Finsupp.single s 1

/-- `u_new(s, Ψ) = u(s, Ψ + s)`. -/
def unewM (μ : Measure ℝ) (c : ℝ →₀ ℕ) (s : ℝ) : ℝ := utilMulti μ (addCand c s) s

/-- Equilibrium (D.1): for all `i ∈ [k]` and all `s ∈ Pc`, `u(i, Ψ) ≥ u_new(s, Ψ − sᵢ)`. -/
def IsMPNE (μ : Measure ℝ) (Pc : Set ℝ) (c : ℝ →₀ ℕ) : Prop :=
  ∀ x ∈ c.support, ∀ s ∈ Pc, unewM μ (remCand c x) s ≤ utilMulti μ c x

/-- `ϵ`-equilibrium (D.1): for all `i ∈ [k]` and all `s ∈ Pc`, `u(i, Ψ) ≥ u_new(s, Ψ − sᵢ) − ϵ`. -/
def IsMEpsEq (μ : Measure ℝ) (Pc : Set ℝ) (ε : ℝ) (c : ℝ →₀ ℕ) : Prop :=
  ∀ x ∈ c.support, ∀ s ∈ Pc, unewM μ (remCand c x) s - ε ≤ utilMulti μ c x

/-- Move all candidates at location `x` to `x'` (multiplicities unchanged): `Ψ′ = (S′, λ)`. -/
def shiftLoc (c : ℝ →₀ ℕ) (x x' : ℝ) : ℝ →₀ ℕ := c.erase x + Finsupp.single x' (c x)

/-- The profile with locations `s₁, …, s_k` and multiplicities `λ₁, …, λ_k`. -/
def ofLocs (k : ℕ) (s : ℕ → ℝ) (lam : ℕ → ℕ) : ℝ →₀ ℕ :=
  ∑ j ∈ Finset.Icc 1 k, Finsupp.single (s j) (lam j)

/-- `V` of Proposition 6: the utilities `u(i, Ψ)` over all profiles `Ψ` of `m` candidates on `Pc`. -/
def VsetMulti (μ : Measure ℝ) (Pc : Set ℝ) (m : ℕ) : Set ℝ :=
  {v | ∃ c : ℝ →₀ ℕ, IsMProfile Pc m c ∧ ∃ x ∈ c.support, v = utilMulti μ c x}

/-! ## Appendix D.3 -/

/-- `v_L(i) = max {p ∈ Pv : p < sᵢ}` (`⊥` if no voter location lies left of `sᵢ`). -/
def vL (Pv : Finset ℕ) (x : ℝ) : WithBot ℝ :=
  ((Pv.image (fun n : ℕ => (n : ℝ))).filter (· < x)).max

/-- `v_R(i) = min {p ∈ Pv : p > sᵢ}` (`⊤` if none). -/
def vR (Pv : Finset ℕ) (x : ℝ) : WithTop ℝ :=
  ((Pv.image (fun n : ℕ => (n : ℝ))).filter (x < ·)).min

/-- `u_L(i, Ψ) = F(μ(s_{i−1}, sᵢ), v_L(i)) − λ_{i−1}F(μ(s_{i−1}, sᵢ), μ(s_{i−1}, sᵢ))/(λ_{i−1} + λᵢ)`
(PDF p. 35; `F(a, b) = 0` if `a > b` or if `v_L(i)` does not exist). -/
def uL (μ : Measure ℝ) (Pv : Finset ℕ) (c : ℝ →₀ ℕ) (x : ℝ) : ℝ :=
  let l := leftNbr c.support x
  let a := lowerBd l x
  botElim (vL Pv x) 0 (fun v => massOf μ (region a (v : WithTop ℝ)))
    - multBot c l * atomBot μ a / (multBot c l + c x)

/-- `u_R(i, Ψ) = F(v_R(i), μ(sᵢ, s_{i+1})) − λ_{i+1}F(μ(sᵢ, s_{i+1}), μ(sᵢ, s_{i+1}))/(λ_{i+1} + λᵢ)`. -/
def uR (μ : Measure ℝ) (Pv : Finset ℕ) (c : ℝ →₀ ℕ) (x : ℝ) : ℝ :=
  let r := rightNbr c.support x
  let b := upperBd x r
  topElim (vR Pv x) 0 (fun v => massOf μ (region (v : WithBot ℝ) b))
    - multTop c r * atomTop μ b / (multTop c r + c x)

end HotellingEq


