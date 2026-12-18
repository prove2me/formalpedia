-- Prove2me | Definitions.hex_33.hex_68.Def_HotellingEq_approxSec4
-- name    : HotellingEq_approxSec4
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:58.848378+00:00
-- url     : https://prove2.me/theorems/3368b24c-a171-5c6e-8358-865a104c873e
-- title:
--   Section 4: density instances, α-grid, rounding, and the algorithm of Theorem 7
-- statement:
--   Section 4 instances (measurable density f ≥ 0, f ≤ M on [0, R], total mass 1), the voter measure, the oracle F(z), the specification of Cut(z, v); α = ϵ/(4M), α-intervals, the α-grid, the rounding of a profile to α-positions; and the algorithm of Theorem 7: the quantile profile if ϵ ≥ 1/(4m), otherwise the α-grid with α = R/N ≤ ϵ/(4M), the ϵ-modified Algorithm 5 with slack 2ϵ on the grid, and the profile read off the table. arXiv:2412.12523v2, PDF pp. 14-16.
-- source:
--   arXiv:2412.12523v2, §4 algorithm

import Definitions.hex_fb.hex_cf.Def_HotellingEq_algorithm5

set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory Counted Classical

/-!
# Section 4: continuous voters and candidates (PDF pp. 14-16, 30)
-/

/-- A Section 4 instance (PDF p. 14): `Pc = Pv = [0, R]`, a measurable voter density `f ≥ 0`
with `f ≤ M` on `[0, R]` and `∫₀^R f = 1`. -/
structure DensityInstance where
  R : ℝ
  R_pos : 0 < R
  M : ℝ
  M_pos : 0 < M
  f : ℝ → ℝ
  measurable : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  le_M : ∀ x ∈ Set.Icc 0 R, f x ≤ M
  mass_one : ∫⁻ x in Set.Icc 0 R, ENNReal.ofReal (f x) = 1

namespace DensityInstance

/-- The voter measure `f(x) dx` on `[0, R]` (a probability measure). -/
def μ (I : DensityInstance) : Measure ℝ :=
  (volume.restrict (Set.Icc 0 I.R)).withDensity (fun x => ENNReal.ofReal (I.f x))

/-- The oracle `F(z)`: the voters in `[0, z]` (PDF p. 15). -/
def cdf (I : DensityInstance) (z : ℝ) : ℝ := massOf I.μ (Set.Icc 0 z)

/-- The specification of the oracle `Cut(z, v)` (PDF p. 15): for `z ∈ [0, R]` and a mass
`v ∈ [0, 1]`, it returns some `y ≥ z` with `F(y) − F(z) = v` if one exists, and `1` otherwise
(any consistent choice is allowed: the theorems quantify over every such function). -/
def CutSpec (I : DensityInstance) (Cut : ℝ → ℝ → ℝ) : Prop :=
  ∀ z ∈ Set.Icc 0 I.R, ∀ v ∈ Set.Icc (0 : ℝ) 1,
    ((∃ y, z ≤ y ∧ I.cdf y - I.cdf z = v) → z ≤ Cut z v ∧ I.cdf (Cut z v) - I.cdf z = v) ∧
    ((¬ ∃ y, z ≤ y ∧ I.cdf y - I.cdf z = v) → Cut z v = 1)

end DensityInstance

/-- `α = ϵ/(4M)` (PDF p. 15). -/
def alphaOf (M ε : ℝ) : ℝ := ε / (4 * M)

/-- The `α`-interval `(kα, (k+1)α]`. -/
def alphaInt (α : ℝ) (k : ℕ) : Set ℝ := Set.Ioc ((k : ℝ) * α) (((k : ℝ) + 1) * α)

/-- The `α`-positions `P_α = {0, α, 2α, …, R}`. -/
def alphaGrid (R α : ℝ) : Set ℝ := {y | ∃ j : ℕ, y = (j : ℝ) * α ∧ y ≤ R}

/-- The index `k` of the `α`-interval containing `x > 0`. -/
def alphaIdx (α x : ℝ) : ℕ := ⌈x / α⌉₊ - 1

/-- The rounding of Section 4 (PDF p. 15): a candidate alone in its `α`-interval `(kα, (k+1)α]`
moves to `(k+1)α`; of two candidates in one interval the left one moves to `kα` and the right one
to `(k+1)α`; a candidate at `0` (in no interval) stays. -/
def roundPt (α : ℝ) (S : Finset ℝ) (x : ℝ) : ℝ :=
  if x ≤ 0 then x else
    if 2 ≤ (S.filter (· ∈ alphaInt α (alphaIdx α x))).card ∧
        (S.filter (· ∈ alphaInt α (alphaIdx α x))).min = (x : WithTop ℝ) then
      (alphaIdx α x : ℝ) * α
    else ((alphaIdx α x : ℝ) + 1) * α

/-- The rounded profile `S′`. -/
def roundSec4 (α : ℝ) (S : Finset ℝ) : Finset ℝ := S.image (roundPt α S)

/-- Count `n = n₀, n₀ + 1, …` until the test succeeds (at most `fuel` tests). -/
def countUp (test : ℕ → Counted Bool) : ℕ → ℕ → Counted ℕ
  | 0, n => pure n
  | fuel + 1, n => do
      let b ← test n
      if b then pure n else countUp test fuel (n + 1)

/-- The grid used by the algorithm: the least `N ≥ 1` with `N·ϵ ≥ 4MR` is found by counting
(no floor operation is assumed), `α = R/N ≤ ϵ/(4M)`, and the grid is `{0, α, …, Nα = R}`. -/
def gridC (R M ε : ℝ) : Counted (List ℝ) := do
  let t ← mul 4 M
  let t ← mul t R
  let N ← countUp (fun n => do
    let a ← mul (n : ℝ) ε
    le t a) (⌈4 * M * R / ε⌉₊ + 1) 1
  let α ← div R (N : ℝ)
  mapL (List.range (N + 1)) (fun j => mul (j : ℝ) α)

/-- The oracle `F(a, b) = F(b) − F(a)` from the cumulative oracle (two queries). -/
def queryCdf (cdf : ℝ → ℝ) (a b : ℝ) : Counted ℝ := do
  let x ← query cdf b
  let y ← query cdf a
  sub x y

/-- The quantile profile `(q_{1,m+1}, …, q_{m,m+1})`, `q_i = Cut(0, i/(m+1))`. -/
def quantilesC (m : ℕ) (Cut : ℝ → ℝ → ℝ) : Counted (List ℝ) := do
  let d ← add (m : ℝ) 1
  mapL (List.range' 1 m) (fun i => do
    let v ← div (i : ℝ) d
    query (fun p : ℝ × ℝ => Cut p.1 p.2) (0, v))

/-- **The algorithm of Theorem 7** (PDF pp. 15-16): if `ϵ ≥ 1/(4m)` output the quantile profile;
otherwise build the `α`-grid (`α ≤ ϵ/(4M)`), run the `ϵ`-modified Algorithm 5 (C1′, C2′ with
slack `2ϵ`) on candidate set `P_α` with the cumulative oracle, and output the profile it finds
(the quantile profile if it finds none). -/
def approxSec4 (R M ε : ℝ) (m : ℕ) (cdf : ℝ → ℝ) (Cut : ℝ → ℝ → ℝ) : Counted (List ℝ) := do
  let a ← mul 4 (m : ℝ)
  let b ← div 1 a
  let big ← le b ε
  if big then quantilesC m Cut else do
    let P ← gridC R M ε
    let e2 ← mul 2 ε
    let util := utilC (queryCdf cdf) R
    let V ← valsC P util
    let o ← solveDP
      { pos := P
        vals := V
        cell := cellC1' e2 util (bestUC P util)
        link := linkC2' e2 } m
    match o with
    | some L => pure L
    | none => quantilesC m Cut

end HotellingEq


