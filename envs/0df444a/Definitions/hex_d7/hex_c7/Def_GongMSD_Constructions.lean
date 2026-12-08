-- Prove2me | Definitions.hex_d7.hex_c7.Def_GongMSD_Constructions
-- name    : GongMSD_Constructions
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:19:09.834298+00:00
-- url     : https://prove2.me/theorems/d7c7c3db-8260-5f7b-bb15-b06263364e47
-- title:
--   The distillation matrices of Constructions 4.1-4.23, 5.8, 5.10 and the concatenated $[[4,1,2]]_4$ code
-- statement:
--   The concrete matrices, each as a function (row, column) with columns in the printed order or labelled by the evaluation points: (45) RS over $\mathbb F_8$, (49), (51), (52) as printed, (53) for every $k$, (54) on the 21 triangle points, the monomial codes of Con. 4.11 (exponent sets (55)-(57) and the general search space), Con. 4.13/4.14 over $\mathbb F_{2^s}$, (76), the self-dual normal basis (46) and the printed binary matrix (48); over $\mathbb F_4$: (68), (70) for every $k$, Con. 4.17 on $\mathbb F_4^2$, (71) as printed (and with a candidate second logical row), (73) (and with a candidate third row), Con. 4.20 on canonical $\mathbb P^2(\mathbb F_4)$, Con. 4.21 on $\mathbb F_4^2$, Con. 4.22 on the 8 affine points of $y^2+y=x^3$; Klein-quartic monomial matrices (Con. 5.8); the 20 binary trace rows of Con. 5.10 on $y^4+y=x^5$ over $\mathbb F_{16}$ with $\beta=(\alpha^3,\alpha^{12},\alpha^7,\alpha^{13})$; the binary RM matrix of Con. 4.1 (15 pairs in lexicographic order, then $1,x_1,\dots,x_6$); App. A.3: the $m$-fold concatenation (logical $x_1\cdots x_m$, stabilizers recursively: outer stabilizers times $x_m$ and block indicators), monomials $x^e$ on $\mathbb F^m$ and the lexicographic order $x_m\succ\dots\succ x_1$.
-- source:
--   Gong, Pattison, Rall, Wills, Magic State Distillation via Codes over Binary Extension Fields, arXiv:2608.09727v1, Sec. 4, pp. 25-36; Sec. 5.4-5.5, pp. 48-50; App. A.3, pp. 60-61

import Mathlib
import Definitions.hex_9d.hex_72.Def_GongMSD_Transversal

set_option autoImplicit false

noncomputable section

open Matrix
open scoped BigOperators

namespace GongMSD

/-!
# The distillation matrices of Constructions 4.1-4.23, 5.8 and 5.10

arXiv:2608.09727v1, Sec. 4 (pp. 25-36), Sec. 5.4-5.5 (pp. 48-50), App. A.3 (pp. 60-61).

Every matrix is `Fin m → ι → F`: row `a` (0-based; the paper's row `a+1`), columns labelled by the
finite type `ι` (a `Fin n` in the printed order, or the point set itself when the paper evaluates on
all points of a set, where the order does not matter). Logical rows come first. Field elements are
written through a root: `α` with `α³ = α + 1` in `F_8`, `ω` with `ω² = ω + 1` in `F_4`, `α` with
`α⁴ = α + 1` in `F_16` (the theorems quantify over every such root).
-/

section F8

variable {F : Type*} [Field F]

/-- `(α, α², …, α⁶, 1)`: the points of `F_8^×` (columns of Eqs. (51), (53), (54)). -/
def points7 (α : F) : Fin 7 → F := ![α, α ^ 2, α ^ 3, α ^ 4, α ^ 5, α ^ 6, 1]

/-- Eq. (45): rows `ev(x²), ev(x), ev(1)` on `(0, α, …, α⁶, 1)`. -/
def mat43 (α : F) : Fin 3 → Fin 8 → F :=
  ![fun i => rsPoints8 α i ^ 2, rsPoints8 α, fun _ => 1]

/-- Eq. (49): `(0 | ev(x²))` (logical), `(1 | ev(x))`, `(0 | ev(1))`. -/
def mat45 (α : F) : Fin 3 → Fin 9 → F :=
  ![Fin.cons 0 (fun i => rsPoints8 α i ^ 2), Fin.cons 1 (rsPoints8 α), Fin.cons 0 (fun _ => 1)]

/-- Eq. (51): `ev(x²), ev(x)` on `F_8^×` in columns `0-6`, the same in columns `7-13`, and the
all-ones row. -/
def mat47 (α : F) : Fin 5 → Fin 14 → F := fun a c =>
  let blk := c.val / 7
  let p := points7 α ⟨c.val % 7, Nat.mod_lt _ (by norm_num)⟩
  match a.val with
  | 0 => if blk = 0 then p ^ 2 else 0
  | 1 => if blk = 0 then p else 0
  | 2 => if blk = 1 then p ^ 2 else 0
  | 3 => if blk = 1 then p else 0
  | _ => 1

/-- Eq. (52), as printed (rows 1-2 logical, rows 3-5 stabilizers). -/
def mat48 (α : F) : Fin 5 → Fin 16 → F :=
  ![![0, α, α ^ 2, α ^ 3, α ^ 4, α ^ 5, α ^ 6, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, α, α ^ 2, α ^ 3, α ^ 4, α ^ 5, α ^ 6, 1, 0],
    ![1, α ^ 2, α ^ 4, α ^ 6, α ^ 8, α ^ 3, α ^ 5, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, α ^ 2, α ^ 4, α ^ 6, α ^ 8, α ^ 3, α ^ 5, 1, 1],
    ![0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0]]

/-- Eq. (53): `2k+1` rows, `6k+2` columns. Block row `j < k` (rows `2j, 2j+1`) is
`(L, S, …, S, M, 0, …, 0)` with `j` copies of `S`; `L = [[0,1],[0,1]]`,
`M = [[α², α⁴, …, α¹²], [α, α², …, α⁶]]`, `S` the `2 × 6` all-ones block; the last row is all ones. -/
def mat49 (α : F) (k : ℕ) : Fin (2 * k + 1) → Fin (6 * k + 2) → F := fun a c =>
  if a.val = 2 * k then 1
  else if c.val < 2 then (if c.val = 0 then 0 else 1)
  else
    let j := a.val / 2
    let r := a.val % 2
    let b := (c.val - 2) / 6
    let t := (c.val - 2) % 6
    if b < j then 1
    else if b = j then (if r = 0 then α ^ (2 * (t + 1)) else α ^ (t + 1))
    else 0

/-- The 21 points `(0:1:γ)`, `(γ:0:1)`, `(1:γ:0)`, `γ ∈ F_8^×` (Construction 4.10), in this order,
`γ` running through `(α, …, α⁶, 1)`. -/
def points410 (α : F) : Fin 21 → Fin 3 → F := fun c =>
  let γ := points7 α ⟨c.val % 7, Nat.mod_lt _ (by norm_num)⟩
  if c.val / 7 = 0 then ![0, 1, γ] else if c.val / 7 = 1 then ![γ, 0, 1] else ![1, γ, 0]

/-- Eq. (54): rows `ev(YZ²), ev(ZX²), ev(XY²)` (logical), `ev(X), ev(Y), ev(Z)`. -/
def mat410 (α : F) : Fin 6 → Fin 21 → F :=
  ![fun c => points410 α c 1 * points410 α c 2 ^ 2, fun c => points410 α c 2 * points410 α c 0 ^ 2,
    fun c => points410 α c 0 * points410 α c 1 ^ 2, fun c => points410 α c 0,
    fun c => points410 α c 1, fun c => points410 α c 2]

/-- Monomial evaluation `ev(x^a y^b)` on the affine plane `F × F`. -/
def evMon2 (e : ℕ × ℕ) : F × F → F := fun p => p.1 ^ e.1 * p.2 ^ e.2

/-- Construction 4.11: rows `ev(x^a y^b)` for the eight exponents `E` (logical), then the
stabilizers `1, x, y, x², y²`, on all of `F_8²`. -/
def mat411 (E : Fin 8 → ℕ × ℕ) : Fin 13 → F × F → F := fun a =>
  if h : a.val < 8 then evMon2 (E ⟨a.val, h⟩)
  else evMon2 (![(0, 0), (1, 0), (0, 1), (2, 0), (0, 2)] ⟨a.val - 8, by omega⟩)

/-- Exponent set (55). -/
def exps55 : Fin 8 → ℕ × ℕ := ![(1, 2), (1, 5), (2, 5), (2, 6), (4, 2), (4, 6), (5, 1), (5, 5)]
/-- Exponent set (56). -/
def exps56 : Fin 8 → ℕ × ℕ := ![(1, 3), (2, 2), (2, 4), (3, 1), (3, 4), (4, 2), (4, 3), (4, 4)]
/-- Exponent set (57). -/
def exps57 : Fin 8 → ℕ × ℕ := ![(1, 5), (2, 1), (2, 4), (5, 1), (5, 2), (5, 5), (6, 2), (6, 4)]

/-- Construction 4.11 search space: `r` logical exponents followed by the five stabilizers. -/
def mat411gen {r : ℕ} (E : Fin r → ℕ × ℕ) : Fin (r + 5) → F × F → F :=
  Fin.append (fun i => evMon2 (E i)) (fun j => evMon2 (![(0, 0), (1, 0), (0, 1), (2, 0), (0, 2)] j))

/-- Eq. (76): `((0, α, …, α⁶, 1); (1, …, 1))`. -/
def mat423 (α : F) : Fin 2 → Fin 8 → F := ![rsPoints8 α, fun _ => 1]

/-- The self-dual normal basis (46) of `F_8`: `(α²+α+1, α+1, α²+1)`. -/
def basis46 (α : F) : Fin 3 → F := ![α ^ 2 + α + 1, α + 1, α ^ 2 + 1]

/-- Eq. (48), as printed: the binarization of (45) in the basis (46) (columns in groups of three,
one group per `F_8` coordinate). -/
def mat48bin : Fin 9 → Fin 24 → ZMod 2 :=
  ![![0,0,0, 1,1,1, 1,1,0, 0,1,1, 0,0,1, 1,0,1, 0,1,0, 1,0,0],
    ![0,0,0, 1,0,0, 1,1,1, 1,1,0, 0,1,1, 0,0,1, 1,0,1, 0,1,0],
    ![0,0,0, 1,0,1, 0,1,0, 1,0,0, 1,1,1, 1,1,0, 0,1,1, 0,0,1],
    ![0,0,0, 0,0,1, 1,1,1, 1,0,1, 1,1,0, 0,1,0, 0,1,1, 1,0,0],
    ![0,0,0, 0,1,1, 1,0,0, 0,0,1, 1,1,1, 1,0,1, 1,1,0, 0,1,0],
    ![0,0,0, 1,1,1, 1,0,1, 1,1,0, 0,1,0, 0,1,1, 1,0,0, 0,0,1],
    ![1,0,0, 1,0,0, 1,0,0, 1,0,0, 1,0,0, 1,0,0, 1,0,0, 1,0,0],
    ![0,1,0, 0,1,0, 0,1,0, 0,1,0, 0,1,0, 0,1,0, 0,1,0, 0,1,0],
    ![0,0,1, 0,0,1, 0,0,1, 0,0,1, 0,0,1, 0,0,1, 0,0,1, 0,0,1]]

/-- Klein quartic points: canonical representatives of `P²(F)` on `Y³Z + X³Y + Z³X = 0`. -/
def IsKleinPoint (v : Fin 3 → F) : Prop :=
  IsCanonProj v ∧ v 1 ^ 3 * v 2 + v 0 ^ 3 * v 1 + v 2 ^ 3 * v 0 = 0

/-- Projective monomial evaluation `X^a Y^b Z^c` at a representative. -/
def evMon3 (e : Fin 3 → ℕ) (v : Fin 3 → F) : F := v 0 ^ e 0 * v 1 ^ e 1 * v 2 ^ e 2

/-- Construction 5.8 search space: `r` logical monomials followed by the stabilizers
`ev(X), ev(Y), ev(Z)`, on the Klein quartic points. -/
def mat58gen {r : ℕ} (E : Fin r → Fin 3 → ℕ) : Fin (r + 3) → {v : Fin 3 → F // IsKleinPoint v} → F :=
  Fin.append (fun i v => evMon3 (E i) v.1) (fun j v => evMon3 (Pi.single j 1) v.1)

/-- The logical exponents `X¹Y²Z⁵, X²Y⁵Z¹, X⁵Y¹Z², X⁵Y⁵Z⁵` of Construction 5.8. -/
def exps58 : Fin 4 → Fin 3 → ℕ := ![![1, 2, 5], ![2, 5, 1], ![5, 1, 2], ![5, 5, 5]]

end F8

section Norm

variable {F : Type*} [Field F] [Fintype F]

/-- Construction 4.13: `ev(x²), ev(x), ev(1)` on all points of `F`. -/
def mat413 : Fin 3 → F → F := ![fun x => x ^ 2, fun x => x, fun _ => 1]

/-- Construction 4.14: the projective padding; the extra coordinate is `none`:
`(0 | ev(x²))` (logical), `(1 | ev(x))`, `(0 | ev(1))`. -/
def mat414 : Fin 3 → Option F → F :=
  ![fun p => p.elim 0 (fun x => x ^ 2), fun p => p.elim 1 (fun x => x), fun p => p.elim 0 (fun _ => 1)]

end Norm

section F4

variable {F : Type*} [Field F]

/-- Eq. (68): `((0, 1, ω, ω²); (1, 1, 1, 1))`. -/
def mat415 (ω : F) : Fin 2 → Fin 4 → F := ![![0, 1, ω, ω ^ 2], ![1, 1, 1, 1]]

/-- Eq. (70): `k + 1` rows, `2k + 2` columns (pairs of columns). Logical row `j` (0-based) is
`(0 1 | 1 1 | ⋯ | 1 1 | ω ω² | 0 0 | ⋯ | 0 0)` with `j` pairs `(1 1)`; the last row is all ones. -/
def mat416 (ω : F) (k : ℕ) : Fin (k + 1) → Fin (2 * k + 2) → F := fun a c =>
  if a.val = k then 1
  else
    let p := c.val / 2
    let e := c.val % 2
    if p = 0 then (if e = 0 then 0 else 1)
    else if p ≤ a.val then 1
    else if p = a.val + 1 then (if e = 0 then ω else ω ^ 2)
    else 0

/-- Construction 4.17: `ev(xy)` (logical), `ev(y³), ev(y²), ev(y), ev(x), ev(1)` on `F_4²`. -/
def mat417 : Fin 6 → F × F → F :=
  ![fun p => p.1 * p.2, fun p => p.2 ^ 3, fun p => p.2 ^ 2, fun p => p.2, fun p => p.1, fun _ => 1]

/-- Eq. (71), as printed: one logical row and three stabilizer rows on 12 columns. -/
def mat418 (ω : F) : Fin 4 → Fin 12 → F :=
  ![![0, 0, 1, 0, 0, 1, 0, ω ^ 2, 1, ω, ω ^ 2, ω],
    ![0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1],
    ![0, 1, 1, 1, ω, ω ^ 2, 0, 0, 0, 1, 1, 1],
    ![1, 1, ω, ω ^ 2, 0, 0, 1, ω, ω ^ 2, 1, ω, ω ^ 2]]

/-- Construction 4.18 maximality: the matrix (71) with a candidate second logical row `v`. -/
def mat418ext (ω : F) (v : Fin 12 → F) : Fin 5 → Fin 12 → F :=
  ![mat418 ω 0, v, mat418 ω 1, mat418 ω 2, mat418 ω 3]

/-- Eq. (73): `ev(y³ + ωx³), ev(xy)` (logical), `ev(x), ev(y), ev(1)` on `F_4²`. -/
def mat419 (ω : F) : Fin 5 → F × F → F :=
  ![fun p => p.2 ^ 3 + ω * p.1 ^ 3, fun p => p.1 * p.2, fun p => p.1, fun p => p.2, fun _ => 1]

/-- Construction 4.19 maximality: (73) with a candidate third logical row `v`. -/
def mat419ext (ω : F) (v : F × F → F) : Fin 6 → F × F → F :=
  ![mat419 ω 0, mat419 ω 1, v, mat419 ω 2, mat419 ω 3, mat419 ω 4]

/-- Construction 4.20: `ev(X(Z³+ωY³)), ev(Y(X³+ωZ³)), ev(Z(Y³+ωX³)), ev(XYZ²)` (logical),
`ev(X), ev(Y), ev(Z)` on the canonical representatives of `P²(F_4)`. -/
def mat420 (ω : F) : Fin 7 → {v : Fin 3 → F // IsCanonProj v} → F :=
  ![fun v => v.1 0 * (v.1 2 ^ 3 + ω * v.1 1 ^ 3), fun v => v.1 1 * (v.1 0 ^ 3 + ω * v.1 2 ^ 3),
    fun v => v.1 2 * (v.1 1 ^ 3 + ω * v.1 0 ^ 3), fun v => v.1 0 * v.1 1 * v.1 2 ^ 2,
    fun v => v.1 0, fun v => v.1 1, fun v => v.1 2]

/-- Construction 4.21: `ev(xy), ev(x²), ev(y²)` (logical), `ev(x), ev(y), ev(1)` on `F_4²`. -/
def mat421 : Fin 6 → F × F → F :=
  ![fun p => p.1 * p.2, fun p => p.1 ^ 2, fun p => p.2 ^ 2, fun p => p.1, fun p => p.2, fun _ => 1]

/-- The affine points of the Hermitian curve `y² + y = x³`. -/
def IsHermitian4 (p : F × F) : Prop := p.2 ^ 2 + p.2 = p.1 ^ 3

/-- Construction 4.22: `ev(y), ev(x²), ev(x)` (logical), `ev(1)` on the 8 affine points of
`y² + y = x³`. -/
def mat422 : Fin 4 → {p : F × F // IsHermitian4 p} → F :=
  ![fun p => p.1.2, fun p => p.1.1 ^ 2, fun p => p.1.1, fun _ => 1]

end F4

section Concat

variable {F : Type*} [Field F]

/-- App. A.3: the X logical of the `m`-fold concatenated `[[4,1,2]]_4` code, on `F^m`
(coordinates `x_1, …, x_m`; the last coordinate is the position inside the innermost block). -/
def concatLogical : (m : ℕ) → (Fin m → F) → F
  | 0 => fun _ => 1
  | m + 1 => fun x => concatLogical m (Fin.init x) * x (Fin.last m)

open Classical in
/-- App. A.3: the X-stabilizer space of the `m`-fold concatenation: the outer stabilizers with every
entry `γ` replaced by `γ·(0, 1, ω, ω²) = γ·ev(x_m)`, and the inner stabilizer `1_4` on every block
(the indicator of a block `x' = (x_1, …, x_{m-1})`). -/
def concatStab : (m : ℕ) → Submodule F ((Fin m → F) → F)
  | 0 => ⊥
  | m + 1 => Submodule.span F
      ({f | ∃ g ∈ concatStab m, f = fun x => g (Fin.init x) * x (Fin.last m)} ∪
        {f | ∃ P : Fin m → F, f = fun x => if Fin.init x = P then 1 else 0})

/-- `ev(x^α)` on `F^m`. -/
def evMonVec {m : ℕ} (e : Fin m → ℕ) : (Fin m → F) → F := fun x => ∏ i, x i ^ e i

/-- The lexicographic order of App. A.3 (`x_m ≻ ⋯ ≻ x_1`): `x^e ≺ x^f` iff the right-most nonzero
entry of `f - e` is positive. -/
def LexLt {m : ℕ} (e f : Fin m → ℕ) : Prop :=
  ∃ i : Fin m, e i < f i ∧ ∀ j : Fin m, i < j → e j = f j

end Concat

section F16

/-- Construction 5.10 point set: the affine points of `y⁴ + y = x⁵`. -/
def IsHermitian16 {F : Type*} [Field F] (p : F × F) : Prop := p.2 ^ 4 + p.2 = p.1 ^ 5

/-- Construction 5.10: the 20 binary rows `tr(β_j c)` (`β = (α³, α¹², α⁷, α¹³)`): rows
`4t + j` for `c = ev(xy), ev(x³)` (`t = 0, 1`, logical) and `ev(1), ev(x), ev(y)` (`t = 2, 3, 4`,
stabilizers). -/
def mat510 {s : ℕ} (α : BinField s) : Fin 20 → {p : BinField s × BinField s // IsHermitian16 p} → ZMod 2 :=
  fun a p =>
    let β := ![α ^ 3, α ^ 12, α ^ 7, α ^ 13]
    let c : Fin 5 → BinField s := ![p.1.1 * p.1.2, p.1.1 ^ 3, 1, p.1.1, p.1.2]
    tr (β ⟨a.val % 4, Nat.mod_lt _ (by norm_num)⟩ * c ⟨a.val / 4, by omega⟩)

end F16

section RM

/-- The 15 pairs `{i < j} ⊆ {1,…,6}` (0-based) in lexicographic order, numbering the logicals
`x_i x_j` of Construction 4.1 as `1, …, 15`. -/
def rmPairs : Fin 15 → Fin 6 × Fin 6 :=
  ![(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5),
    (3, 4), (3, 5), (4, 5)]

/-- Construction 4.1: binary Reed-Muller rows on `F_2⁶`: `x_i x_j` (15 logical, order of
`rmPairs`), then `1, x_1, …, x_6` (stabilizers). -/
def mat41 : Fin 22 → (Fin 6 → ZMod 2) → ZMod 2 := fun a x =>
  if h : a.val < 15 then x (rmPairs ⟨a.val, h⟩).1 * x (rmPairs ⟨a.val, h⟩).2
  else if a.val = 15 then 1
  else x ⟨a.val - 16, by omega⟩

end RM

end GongMSD


