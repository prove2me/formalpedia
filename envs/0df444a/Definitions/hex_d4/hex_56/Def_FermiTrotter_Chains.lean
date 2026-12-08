-- Prove2me | Definitions.hex_d4.hex_56.Def_FermiTrotter_Chains
-- name    : FermiTrotter_Chains
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:34:39.690478+00:00
-- url     : https://prove2.me/theorems/d45618c2-0531-5c3d-89c1-a753a3c43557
-- title:
--   Fermionic chains (79) and subchains (80): the weighted chain operator, chain and factor shapes, their evaluation, $\tau$/$\nu$ counts and well-formedness
-- statement:
--   A **fermionic chain** of length $q\ge1$ is (Eq. (79))
--   $$X=\sum_{\boldsymbol j,\boldsymbol k}\prod_{x=1}^q\tau_{j_x,k_x}\prod_{x=1}^{q-1}\delta_{k_{x+1},j_x}\cdot A^\dagger_{j_q}\prod_{x=q}^{1}\Big(\prod_yB_{x,y}(j_x)\prod_zC_{x,z}(k_x)\Big)A_{k_1}.$$
--   The product over $x$ is ordered with $x$ decreasing from left to right: $x=q$ stands next to $A^\dagger_{j_q}$ and $x=1$ next to $A_{k_1}$, as in Figure 2. Within row $x$ the $B$'s come before the $C$'s, each in list order. Each factor depends on the summation indices only through $j_x$ (for a $B$) or $k_x$ (for a $C$), as footnote 9 and (80) show. A **subchain** (Eq. (80)) has the same form multiplied by a link coefficient $\beta\in\{\nu_{j'_{x'_0},i},\nu_{i,j'_{x'_0}},\nu_{k'_{x'_0},i},\nu_{i,k'_{x'_0}}\}$, where $i$ is the outer index $j_x$ (or $k_x$ for a $C$, where the paper writes $\chi$).
--
--   * `chainOp τ w rows` is this operator with weight $w(\boldsymbol j,\boldsymbol k)$: $w=1$ for a chain and $w=\beta$ for a subchain. The rows hold arbitrary factor families $\mathrm{Fin}\,n\to$ operators.
--   * `Factor` is a factor shape: $\sum_l\nu_{l,i}N_l$, $\sum_m\nu_{i,m}N_m$, $\nu_{i,i}I$, or a subchain given by its link, its link position $x'_0$ and its own rows of factor shapes. `Chain` is a chain shape.
--   * `eval` maps a shape to its operator. `tauCount` and `nuCount` count the occurrences of $\tau$ and $\nu$ (one $\tau$ per row of every chain or subchain; one $\nu$ per elementary factor or link). `WF` says every chain and subchain has at least one row and a valid link position. `ForallFactors P` says $P$ holds for every factor shape at every depth.
--
--   **Formalization Note** The row index $x$ and the link position $x'_0$ are 0-based in Lean. The δ-constraints form one indicator. `chainOp` with no rows (not a chain) is $0$; shapes are required to be well formed.
-- source:
--   Su, Huang, Campbell, Nearly tight Trotterization of interacting electrons, arXiv:2012.09194v2, p. 22–23 (Proposition 9, Eqs. (79)–(80), footnote 9, Figure 2), p. 24–25 (Proposition 10)

import Mathlib
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic

open scoped Matrix ComplexOrder

noncomputable section

namespace FermiTrotter

/-!
# Fermionic chains and subchains

Su, Huang, Campbell, *Nearly tight Trotterization of interacting electrons*, arXiv:2012.09194v2,
Proposition 9 (p. 22–23: Eqs. (79)–(80), footnote 9, Figure 2) and Proposition 10 (p. 24–25).

A **fermionic chain** of length `q ≥ 1` is (Eq. (79))
`X = Σ_{j,k} Π_{x=1}^q τ_{j_x,k_x} Π_{x=1}^{q−1} δ_{k_{x+1},j_x} · A†_{j_q} Π_{x=1}^q (Π_y B_{x,y} Π_z C_{x,z}) A_{k_1}`,
where each `B_{x,y}` depends on the summation indices only through `j_x` and each `C_{x,z}` only
through `k_x` (footnote 9, as (80) shows). A **subchain** (Eq. (80)) has the same form with one
extra coefficient `β_{x,x′_0} ∈ {ν_{j′_{x′_0},j_x}, ν_{j_x,j′_{x′_0}}, ν_{k′_{x′_0},j_x}, ν_{j_x,k′_{x′_0}}}`
(for a factor `C_{x,z}`: `χ` with `k_x` in place of `j_x`) linking it to the outer index.

* `chainOp τ w rows` is the operator (79), weighted by `w(j, k)` (`w = 1` for a chain, `w = β` for a
  subchain), for rows `x = 1, …, q` (the head of `rows` is `x = 1`) of factor families `B_{x,y}`,
  `C_{x,z} : Fin n → Op n` (functions of the single index `j_x`, resp. `k_x`). The product over `x`
  is ordered with `x` decreasing from left to right: `x = q` is next to `A†_{j_q}` and `x = 1` next
  to `A_{k_1}` (Figure 2: `A†_{j_2} C_{2,1} B_{1,1} A_{k_1}`); within row `x` the `B`'s precede
  the `C`'s, each in list order.
* `Factor` is the shape of a factor: one of `Σ_l ν_{l,i} N_l`, `Σ_m ν_{i,m} N_m`, `ν_{i,i} I`, or a
  subchain with a link coefficient (`Link`), a link position `x′_0` and its own rows of factors.
  `Chain` is the shape of a chain. `eval` gives the operator, `tauCount`/`nuCount` the number of
  occurrences of `τ` and `ν`, `WF` well-formedness (every chain and subchain has `q ≥ 1` rows and
  `x′_0 ≤ q′`).

**Formalization Note.** Modes and the row index `x` are 0-based in Lean (`x = 0` is the paper's
`x = 1`, `x′_0` is stored 0-based). The δ-constraints `k_{x+1} = j_x` are one indicator. The value
of `chainOp` with no rows (`q = 0`, not a chain) is `0`; shapes are required to be `WF`.
-/

variable {n : ℕ}

/-- The ordered product `Π_y F_y(i)` of a list of factor families evaluated at the index `i`. -/
def rowProd (L : List (Fin n → Op n)) (i : Fin n) : Op n := (L.map fun f => f i).prod

/-- The weighted chain operator (79)/(80):
`Σ_{j,k} w(j,k) Π_x τ_{j_x,k_x} Π_{x<q} δ_{k_{x+1},j_x} · A†_{j_q} Π_{x=q}^{1}(Π_y B_{x,y}(j_x) Π_z C_{x,z}(k_x)) A_{k_1}`
with `q = rows.length` and row `x` equal to `(B_{x,·}, C_{x,·})` (head of the list = `x = 1`). -/
def chainOp (τ : Matrix (Fin n) (Fin n) ℂ)
    (w : (q : ℕ) → (Fin q → Fin n) → (Fin q → Fin n) → ℂ)
    (rows : List (List (Fin n → Op n) × List (Fin n → Op n))) : Op n :=
  if hq : 0 < rows.length then
    ∑ j : Fin rows.length → Fin n, ∑ k : Fin rows.length → Fin n,
      (w rows.length j k * (∏ x, τ (j x) (k x)) *
          (if ∀ x y : Fin rows.length, y.val = x.val + 1 → k y = j x then 1 else 0)) •
        (cre (j ⟨rows.length - 1, by omega⟩) *
          (List.ofFn fun x : Fin rows.length =>
            rowProd (rows.get x.rev).1 (j x.rev) * rowProd (rows.get x.rev).2 (k x.rev)).prod *
          ann (k ⟨0, hq⟩))
  else 0

/-- The four link coefficients of a subchain (p. 23): `jL ↦ ν_{j′_{x′_0}, i}`,
`jR ↦ ν_{i, j′_{x′_0}}`, `kL ↦ ν_{k′_{x′_0}, i}`, `kR ↦ ν_{i, k′_{x′_0}}`, where `i` is the outer
index (`j_x` for a `B`, `k_x` for a `C`). -/
inductive Link
  | jL | jR | kL | kR
  deriving DecidableEq

/-- The link coefficient `β(j′, k′)` of a subchain with link `lk` at position `x0` (0-based) and
outer index `i`; `0` if `x0` is out of range (excluded by `WF`). -/
def linkW (ν : Matrix (Fin n) (Fin n) ℂ) (lk : Link) (x0 : ℕ) (i : Fin n) :
    (q : ℕ) → (Fin q → Fin n) → (Fin q → Fin n) → ℂ :=
  fun q j k =>
    if h : x0 < q then
      match lk with
      | .jL => ν (j ⟨x0, h⟩) i
      | .jR => ν i (j ⟨x0, h⟩)
      | .kL => ν (k ⟨x0, h⟩) i
      | .kR => ν i (k ⟨x0, h⟩)
    else 0

/-- The shape of a factor `B_{x,y}` or `C_{x,z}` (Proposition 9, p. 22–23). -/
inductive Factor : Type
  /-- `Σ_l ν_{l,i} N_l`. -/
  | numL
  /-- `Σ_m ν_{i,m} N_m`. -/
  | numR
  /-- `ν_{i,i} I`. -/
  | diag
  /-- A subchain with link `lk` at position `x0` (0-based) and rows `(B′, C′)` (head = `x′ = 1`). -/
  | sub (lk : Link) (x0 : ℕ) (rows : List (List Factor × List Factor))

mutual
/-- The operator of a factor shape as a function of its index `i` (`j_x` or `k_x`). -/
def Factor.eval (τ ν : Matrix (Fin n) (Fin n) ℂ) : Factor → Fin n → Op n
  | .numL => fun i => ∑ l, ν l i • num l
  | .numR => fun i => ∑ m, ν i m • num m
  | .diag => fun i => ν i i • (1 : Op n)
  | .sub lk x0 rows => fun i => chainOp τ (linkW ν lk x0 i) (Factor.evalRows τ ν rows)
/-- Evaluation of a list of factor shapes. -/
def Factor.evalList (τ ν : Matrix (Fin n) (Fin n) ℂ) : List Factor → List (Fin n → Op n)
  | [] => []
  | f :: fs => Factor.eval τ ν f :: Factor.evalList τ ν fs
/-- Evaluation of the rows of a (sub)chain shape. -/
def Factor.evalRows (τ ν : Matrix (Fin n) (Fin n) ℂ) :
    List (List Factor × List Factor) → List (List (Fin n → Op n) × List (Fin n → Op n))
  | [] => []
  | (bs, cs) :: rs => (Factor.evalList τ ν bs, Factor.evalList τ ν cs) :: Factor.evalRows τ ν rs
end

mutual
/-- Number of occurrences of `τ` in a factor shape (one per row of each subchain). -/
def Factor.tauCount : Factor → ℕ
  | .numL => 0
  | .numR => 0
  | .diag => 0
  | .sub _ _ rows => rows.length + Factor.tauCountRows rows
/-- Number of occurrences of `τ` in a list of factor shapes. -/
def Factor.tauCountList : List Factor → ℕ
  | [] => 0
  | f :: fs => Factor.tauCount f + Factor.tauCountList fs
/-- Number of occurrences of `τ` in rows of factor shapes. -/
def Factor.tauCountRows : List (List Factor × List Factor) → ℕ
  | [] => 0
  | (bs, cs) :: rs => Factor.tauCountList bs + Factor.tauCountList cs + Factor.tauCountRows rs
end

mutual
/-- Number of occurrences of `ν` in a factor shape (one for the factor or the link, plus those
inside a subchain). -/
def Factor.nuCount : Factor → ℕ
  | .numL => 1
  | .numR => 1
  | .diag => 1
  | .sub _ _ rows => 1 + Factor.nuCountRows rows
/-- Number of occurrences of `ν` in a list of factor shapes. -/
def Factor.nuCountList : List Factor → ℕ
  | [] => 0
  | f :: fs => Factor.nuCount f + Factor.nuCountList fs
/-- Number of occurrences of `ν` in rows of factor shapes. -/
def Factor.nuCountRows : List (List Factor × List Factor) → ℕ
  | [] => 0
  | (bs, cs) :: rs => Factor.nuCountList bs + Factor.nuCountList cs + Factor.nuCountRows rs
end

mutual
/-- Well-formedness: every subchain has at least one row and its link position `x0` is a row. -/
def Factor.WF : Factor → Prop
  | .numL => True
  | .numR => True
  | .diag => True
  | .sub _ x0 rows => rows ≠ [] ∧ x0 < rows.length ∧ Factor.WFRows rows
/-- Well-formedness of a list of factor shapes. -/
def Factor.WFList : List Factor → Prop
  | [] => True
  | f :: fs => Factor.WF f ∧ Factor.WFList fs
/-- Well-formedness of rows of factor shapes. -/
def Factor.WFRows : List (List Factor × List Factor) → Prop
  | [] => True
  | (bs, cs) :: rs => Factor.WFList bs ∧ Factor.WFList cs ∧ Factor.WFRows rs
end

mutual
/-- `P` holds for a factor shape and for every factor shape nested in it. -/
def Factor.Forall (P : Factor → Prop) : Factor → Prop
  | .numL => P .numL
  | .numR => P .numR
  | .diag => P .diag
  | .sub lk x0 rows => P (.sub lk x0 rows) ∧ Factor.ForallRows P rows
/-- `P` holds for every factor shape in a list and every shape nested in them. -/
def Factor.ForallList (P : Factor → Prop) : List Factor → Prop
  | [] => True
  | f :: fs => Factor.Forall P f ∧ Factor.ForallList P fs
/-- `P` holds for every factor shape in the rows and every shape nested in them. -/
def Factor.ForallRows (P : Factor → Prop) : List (List Factor × List Factor) → Prop
  | [] => True
  | (bs, cs) :: rs => Factor.ForallList P bs ∧ Factor.ForallList P cs ∧ Factor.ForallRows P rs
end

/-- The shape of a fermionic chain (79): its rows `x = 1, …, q` (head = `x = 1`), each a list of
`B`-factor shapes and a list of `C`-factor shapes. -/
structure Chain where
  /-- The rows `(B_{x,·}, C_{x,·})`, `x = 1, …, q`. -/
  rows : List (List Factor × List Factor)

/-- The length `q` of a chain (the number of `τ` coefficients on its main line). -/
def Chain.length (X : Chain) : ℕ := X.rows.length

/-- The operator (79) of a chain shape. -/
def Chain.eval (τ ν : Matrix (Fin n) (Fin n) ℂ) (X : Chain) : Op n :=
  chainOp τ (fun _ _ _ => 1) (Factor.evalRows τ ν X.rows)

/-- Number of occurrences of `τ` in a chain. -/
def Chain.tauCount (X : Chain) : ℕ := X.rows.length + Factor.tauCountRows X.rows

/-- Number of occurrences of `ν` in a chain. -/
def Chain.nuCount (X : Chain) : ℕ := Factor.nuCountRows X.rows

/-- A chain is well formed: `q ≥ 1` and every nested subchain is well formed. -/
def Chain.WF (X : Chain) : Prop := X.rows ≠ [] ∧ Factor.WFRows X.rows

/-- `P` holds for every factor shape `B_{x,y}`, `C_{x,z}` of the chain, at every depth. -/
def Chain.ForallFactors (P : Factor → Prop) (X : Chain) : Prop := Factor.ForallRows P X.rows

end FermiTrotter


