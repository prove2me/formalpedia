-- Prove2me | Definitions.hex_cd.hex_58.Def_GeneralQPA_GYD
-- name    : GeneralQPA_GYD
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:29:48.424651+00:00
-- url     : https://prove2.me/theorems/cd586555-40cc-58ae-9759-1f01316f6eab
-- title:
--   Generalized Young diagrams with constraints and generalized Schur polynomials
-- statement:
--   A **generalized Young diagram** (gYD) is a finite set $[\lambda]_g\subset\mathbb Z^2$ of boxes $(i,j)$ (row $i$, column $j$). A **generalized Weyl tableau** (gWT) is a filling with symbols $1,\dots,d$ that weakly increases from a box to the box directly to its right and strictly increases from a box to the box directly below it. A **constraint** assigns to each box bounds $x_l\le x_u$ on its entry. The module defines:
--
--   1. the weights $\#_{k,\ell}$ (entries $k$ in row $\ell$) and $\#_k$, and $p^{\#(\{w\}_g)}=\prod_kp_k^{\#_k}$;
--   2. the generalized Schur polynomial $s^{[\lambda]_g|x}_F(p)=\sum_{\{w\}_g\vdash_d[\lambda]_g|x}F(\{w\}_g)p^{\#(\{w\}_g)}$ and the Weyl average $\langle F\rangle_{W(p,[\lambda]_g|x)}=s_F/s$ ($0$ when $s=0$);
--   3. restrictions of fillings and the constraint $x(\{w''\}_g)$ induced on $[\nu]_g$ by a filling of $[\mu]_g=[\lambda]_g\setminus[\nu]_g$ (Eq. (S320));
--   4. lowest and highest weight gWTs, monotone functions of fillings, and skew Schur polynomials $s_{[\lambda]\setminus[\nu]}$.
--
--   **Formalization Note** Symbols are 0-based (`Fin d`), so constraint bounds lie in $\{0,\dots,d-1\}$.
-- source:
--   Li, Theil, Harrow, Chuang, Quantum Purity Amplification for Arbitrary Eigenstates and Multiple Outputs, arXiv:2605.21570v2, Definitions S5.1, S5.5, S5.8, S5.9, S5.15, S5.20 (PDF 57–67)

import Mathlib
import Definitions.hex_e6.hex_4f.Def_GeneralQPA_Diagrams

/-!
# Generalized Young diagrams with constraints

Li, Theil, Harrow, Chuang, arXiv:2605.21570v2, Section S5 A (PDF 57–70): Definitions S5.1, S5.5,
S5.8, S5.9, S5.15, S5.20, Eqs. (S268)–(S282), (S320), (S354).

A gYD `[λ]_g` is a finite set of boxes `(i, j) ∈ ℤ²` (`i` the row, `j` the column). A gWT is a
filling of the boxes nondecreasing to the right and strictly increasing downwards, **between
horizontally / vertically adjacent boxes only** (Eq. (S268)). Symbols are `Fin d`, **0-based**:
the paper's symbol `s ∈ {1, …, d}` is Lean `s − 1`; accordingly the constraint bounds
`x_l, x_u ∈ {1, …, d}` of Definition S5.5 are Lean values in `{0, …, d − 1}` (a constraint is
`ℤ`-valued here so that the restrictions of Definition S5.15, which may leave that range, are
defined; theorems quantifying over constraints require the range explicitly).
-/

noncomputable section

namespace GeneralQPA

open scoped BigOperators
open Finset

attribute [local instance] Classical.propDecidable

/-- A box `(i, j)` (row, column) of `ℤ²`. -/
abbrev Box := ℤ × ℤ

/-- Definition S5.1, Eq. (S268): `w` is a gWT of the gYD `Λ` (`{w}_g ⊢_d [λ]_g`): entries weakly
increase from a box to the box directly right of it and strictly increase from a box to the box
directly below it. -/
def IsGWT {d : ℕ} (Λ : Finset Box) (w : Λ → Fin d) : Prop :=
  (∀ a b : Λ, a.1.1 = b.1.1 → b.1.2 = a.1.2 + 1 → w a ≤ w b) ∧
  (∀ a b : Λ, a.1.2 = b.1.2 → b.1.1 = a.1.1 + 1 → w a < w b)

/-- Definition S5.5, Eq. (S273): `w` satisfies the constraint `x = (x_l, x_u)`. -/
def SatisfiesConstraint {d : ℕ} {Λ : Finset Box} (x : Λ → ℤ × ℤ) (w : Λ → Fin d) : Prop :=
  ∀ b, (x b).1 ≤ ((w b : ℕ) : ℤ) ∧ ((w b : ℕ) : ℤ) ≤ (x b).2

/-- Definition S5.5: `x` is a constraint of `Λ` (bounds in the alphabet, Lean `{0, …, d−1}`). -/
def IsConstraint (d : ℕ) {Λ : Finset Box} (x : Λ → ℤ × ℤ) : Prop :=
  ∀ b, 0 ≤ (x b).1 ∧ (x b).1 ≤ (d : ℤ) - 1 ∧ 0 ≤ (x b).2 ∧ (x b).2 ≤ (d : ℤ) - 1

/-- Remark S5.7: the trivial constraint `x(i,j) = (1, d)` (Lean `(0, d − 1)`). -/
def trivialConstraint (d : ℕ) (Λ : Finset Box) : Λ → ℤ × ℤ := fun _ => (0, (d : ℤ) - 1)

/-- Entrywise order of constraints (Eq. (S284)): `x_l ≤ x'_l` and `x_u ≤ x'_u`. -/
def ConstraintLE {Λ : Finset Box} (x x' : Λ → ℤ × ℤ) : Prop :=
  ∀ b, (x b).1 ≤ (x' b).1 ∧ (x b).2 ≤ (x' b).2

/-- Definition S5.8, Eq. (S276): `#_{k,ℓ}`, the number of entries `k` in row `ℓ`. -/
def rowCountG {d : ℕ} {Λ : Finset Box} (w : Λ → Fin d) (k : Fin d) (ℓ : ℤ) : ℕ :=
  (Finset.univ.filter fun b : Λ => b.1.1 = ℓ ∧ w b = k).card

/-- Definition S5.8, Eq. (S277): `#_k`, the number of entries `k`. -/
def countG {d : ℕ} {Λ : Finset Box} (w : Λ → Fin d) (k : Fin d) : ℕ :=
  (Finset.univ.filter fun b : Λ => w b = k).card

/-- Eq. (S279): `p^{#({w}_g)} = Π_i p_i^{#_i({w}_g)}`. -/
def monomialG {d : ℕ} {Λ : Finset Box} (p : Fin d → ℝ) (w : Λ → Fin d) : ℝ :=
  ∏ k, p k ^ countG w k

/-- Definition S5.9, Eq. (S280): `s^{[λ]_g|x}_F(p) = Σ_{{w}_g ⊢_d [λ]_g|x} F({w}_g) p^{#({w}_g)}`. -/
def genSchurF {d : ℕ} (Λ : Finset Box) (x : Λ → ℤ × ℤ) (F : (Λ → Fin d) → ℝ)
    (p : Fin d → ℝ) : ℝ :=
  ∑ w : Λ → Fin d, if IsGWT Λ w ∧ SatisfiesConstraint x w then F w * monomialG p w else 0

/-- Eq. (S281): the generalized Schur polynomial with constraints `s^{[λ]_g|x}(p)`. -/
def genSchur {d : ℕ} (Λ : Finset Box) (x : Λ → ℤ × ℤ) (p : Fin d → ℝ) : ℝ :=
  genSchurF Λ x (fun _ => 1) p

/-- Eq. (S282): the Weyl average `⟨F⟩_{W(p,[λ]_g|x)} = s_F/s`, and `0` when `s = 0`. -/
def weylAvgG {d : ℕ} (Λ : Finset Box) (x : Λ → ℤ × ℤ) (F : (Λ → Fin d) → ℝ)
    (p : Fin d → ℝ) : ℝ :=
  if genSchur Λ x p = 0 then 0 else genSchurF Λ x F p / genSchur Λ x p

/-- Definition S5.15, Eq. (S318): the restriction `{w|_{[ν]_g}}_g` of a filling to `ν ⊆ Λ`. -/
def restrictG {d : ℕ} {Λ ν : Finset Box} (h : ν ⊆ Λ) (w : Λ → Fin d) : ν → Fin d :=
  fun b => w ⟨b.1, h b.2⟩

/-- The value of a filling `w''` of `µ` at a box, if the box lies in `µ`. -/
def lookupG {d : ℕ} {μ : Finset Box} (w'' : μ → Fin d) (b : Box) : Option ℤ :=
  if h : b ∈ μ then some (((w'' ⟨b, h⟩ : Fin d) : ℕ) : ℤ) else none

/-- Definition S5.15, Eq. (S320): the constraint `x({w''}_g)` induced on the boxes of `ν` by a
filling `w''` of `µ`: the lower bound is the maximum of `w''(i, j−1)` (box to the left in `µ`)
and `w''(i−1, j) + 1` (box above in `µ`), `1` (Lean `0`) if neither exists; the upper bound is the
minimum of `w''(i, j+1)` and `w''(i+1, j) − 1`, `d` (Lean `d − 1`) if neither exists. -/
def inducedConstraint {d : ℕ} (ν : Finset Box) {μ : Finset Box} (w'' : μ → Fin d) :
    ν → ℤ × ℤ := fun b =>
  (max ((lookupG w'' (b.1.1, b.1.2 - 1)).getD 0)
      (((lookupG w'' (b.1.1 - 1, b.1.2)).map (· + 1)).getD 0),
    min ((lookupG w'' (b.1.1, b.1.2 + 1)).getD ((d : ℤ) - 1))
      (((lookupG w'' (b.1.1 + 1, b.1.2)).map (· - 1)).getD ((d : ℤ) - 1)))

/-- Definition S5.20, Eq. (S354): `lw` is the lowest weight gWT of `Λ`. -/
def IsLowestGWT {d : ℕ} (Λ : Finset Box) (lw : Λ → Fin d) : Prop :=
  IsGWT Λ lw ∧ ∀ w : Λ → Fin d, IsGWT Λ w → ∀ b, lw b ≤ w b

/-- Definition S5.20, Eq. (S354): `hw` is the highest weight gWT of `Λ`. -/
def IsHighestGWT {d : ℕ} (Λ : Finset Box) (hw : Λ → Fin d) : Prop :=
  IsGWT Λ hw ∧ ∀ w : Λ → Fin d, IsGWT Λ w → ∀ b, w b ≤ hw b

/-- `F` is nondecreasing in every entry (Eq. (S300)). -/
def MonotoneFilling {d : ℕ} {Λ : Finset Box} (F : (Λ → Fin d) → ℝ) : Prop :=
  ∀ w w' : Λ → Fin d, (∀ b, w b ≤ w' b) → F w ≤ F w'

/-- `F` is nonincreasing in every entry. -/
def AntitoneFilling {d : ℕ} {Λ : Finset Box} (F : (Λ → Fin d) → ℝ) : Prop :=
  ∀ w w' : Λ → Fin d, (∀ b, w b ≤ w' b) → F w' ≤ F w

/-- Remark S5.2: the skew diagram `[λ] ∖ [ν]` (`ν_i ≤ λ_i`) as a gYD: the boxes `(i, j)` with
`ν_i < j ≤ λ_i` (Lean row `i`, the paper's row `i + 1`; translations do not matter, Remark S5.3). -/
def skewCells {d : ℕ} (lam ν : YD d) : Finset Box :=
  (Finset.univ : Finset (Fin d)).biUnion fun i =>
    (Finset.Ioc (ν i) (lam i)).image fun j => (((i : ℕ) : ℤ), j)

/-- The skew Schur polynomial `s_{[λ] ∖ [ν]}(p)` (Theorem S5.18; Remark S5.10). -/
def skewSchur {d : ℕ} (lam ν : YD d) (p : Fin d → ℝ) : ℝ :=
  genSchur (d := d) (skewCells lam ν) (trivialConstraint d _) p

end GeneralQPA


