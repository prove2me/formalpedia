-- Prove2me | Definitions.hex_40.hex_30.Def_NLTMGauged_Tanner
-- name    : NLTMGauged_Tanner
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:26:31.985717+00:00
-- url     : https://prove2.me/theorems/40303616-0268-5423-91a1-a2e7d7e5d831
-- title:
--   Ternary quantum Tanner codes on the square Cayley complex, product expansion and Ramanujan Cayley graphs (Appendix C.2, Eqs. (148)-(150); [GK24] §3)
-- statement:
--   The objects of the ternary quantum Tanner family of Appendix C.2, which the paper fixes by reference to [GK24] (Golowich–Kaufman, ITCS 2024, arXiv:2311.09503v1, Section 3), over $\mathbb F_3$. The dual code $C^\perp=\{y:\sum_ix_iy_i=0\ \forall x\in C\}$; the tensor code $C_A\otimes C_B\subseteq\mathbb F_3^{r\times r}$ (columns in $C_A$, rows in $C_B$); $\rho$-product expansion of $(C_1,C_2)$ ([GK24] Definition 8): every $x\in C_1\otimes\mathbb F_3^r+\mathbb F_3^r\otimes C_2$ is $x=c+r'$ with $c\in C_1\otimes\mathbb F_3^r$, $r'\in\mathbb F_3^r\otimes C_2$ and $|x|\ge\rho r(|c|_{\mathrm{col}}+|r'|_{\mathrm{row}})$; an inverse-closed generating set $S$ of $r$ distinct elements of a finite group $G$ whose Cayley graph (edges $(g,sg)$) is Ramanujan ([GK24] Definition 12: every eigenvalue on functions orthogonal to the constants has absolute value $\le2\sqrt{r-1}$). The square Cayley complex with $A=B=S$ has faces $\{(g,00),(S_ig,01),(gS_j,10),(S_igS_j,11)\}$ indexed by $(g,i,j)\in G\times[r]\times[r]$ (the qutrits) with local coordinate $(i,j)$ at each vertex. The $X$ check matrix has, for each vertex of $V_{00}\sqcup V_{11}$, the chosen basis of $C_A\otimes C_B$ placed on its local view; the $Z$ check matrix has, for each vertex of $V_{01}\sqcup V_{10}$, the chosen basis of $C_A^\perp\otimes C_B^\perp$.
--
--   **Formalization Note** The local view of a vertex is the $A\times B$ grid of faces containing it ([GK24] §3.1). A basis is a linearly independent family spanning the subspace; bases may differ from vertex to vertex. The Ramanujan bound is written as $\|Af\|^2\le4(r-1)\|f\|^2$ for $f\perp\mathbf 1$, which is equivalent because $A$ is symmetric.
-- source:
--   Wei, Han, Li, Liu, NLTM Hamiltonians from gauged sheaf quantum locally testable codes, arXiv:2609.40220v1, Appendix C.2, Eqs. (148)-(150), pp. 28-29; Golowich and Kaufman, ITCS 2024 (arXiv:2311.09503v1), Section 3, Definitions 8 and 12

import Mathlib
import Definitions.hex_ea.hex_69.Def_NLTMGauged_TernaryCSS

/-!
# Ternary quantum Tanner codes (Appendix C.2)

arXiv:2609.40220v1, Appendix C.2, pp. 28-29 (PDF 30-31), which fixes the family by reference to
[GK24] = Golowich–Kaufman, *NLTS Hamiltonians and strongly-explicit SoS lower bounds from low-rate
quantum LDPC codes*, ITCS 2024 (arXiv:2311.09503v1), Section 3, specialised to `F₃`.

* **Square Cayley complex** ([GK24] §3.1). For a group `G` and an inverse-closed generating set
  `A = B = S`, the faces are `{(g,00), (ag,01), (gb,10), (agb,11)}` for `g ∈ G, a ∈ A, b ∈ B`. A face
  is determined by `(g, a, b)`, so the qutrits are `G × A × B`. With `S` given as an injective family
  `Fin r → G`, the qutrits are `G × Fin r × Fin r`.
* **Local views** ([GK24] §3.1: "`Q(v)` consists of an `A × B` grid of squares"). Face `(g, i, j)`
  carries local coordinate `(i, j)` at each of its four vertices:
  `V₀₀ ∋ g`, `V₀₁ ∋ S i * g`, `V₁₀ ∋ g * S j`, `V₁₁ ∋ S i * g * S j`.
* **Checks** ([GK24] §3.2 and the paper's (149)). `X`-checks are the codewords of `C_A ⊗ C_B` placed
  on `Q(v)` for `v ∈ V₀₀ ⊔ V₁₁`. `Z`-checks are the codewords of `C_A^⊥ ⊗ C_B^⊥` placed on `Q(v)` for
  `v ∈ V₀₁ ⊔ V₁₀`. One basis is chosen for each local check space (paper, p. 28: "Choosing a basis in
  each local check space").
* **Tensor code**. `C_A ⊗ C_B ⊆ F₃^{A×B}` is the space of matrices whose columns (fixed `b`) lie in
  `C_A` and whose rows (fixed `a`) lie in `C_B`. For subspaces this equals the tensor product.
* **Product expansion** ([GK24] Definition 8). `(C₁, C₂)` is `ρ`-product-expanding if every
  `x ∈ C₁ ⊗ F^r + F^r ⊗ C₂` decomposes as `x = c + r'` with `c ∈ C₁ ⊗ F^r`, `r' ∈ F^r ⊗ C₂` and
  `|x| ≥ ρ r (|c|_col + |r'|_row)`.
* **Ramanujan** ([GK24] Definition 12). `λ(Γ)` is the largest absolute value of a nontrivial
  eigenvalue, i.e. an eigenvalue on the orthogonal complement of the constants, and the bound is
  `λ ≤ 2√(Δ − 1)`. The Cayley graph has edges `(g, a g)`, so `(A f)(g) = Σ_a f(a g)`. Since `S` is
  inverse-closed, `A` is symmetric. So the bound is equivalent to `‖A f‖² ≤ 4(r − 1)‖f‖²` for every
  `f ⊥ 1`.
-/

open Matrix

namespace NLTMGauged

/-- The dual code `C^⊥ = {y : Σ_i x_i y_i = 0 for all x ∈ C}` of `C ⊆ F₃^r`. -/
def orthCode {r : ℕ} (C : Submodule (ZMod 3) (Fin r → ZMod 3)) :
    Submodule (ZMod 3) (Fin r → ZMod 3) where
  carrier := {y | ∀ x ∈ C, ∑ i, x i * y i = 0}
  add_mem' := by
    intro a b ha hb x hx
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha x hx, hb x hx, add_zero]
  zero_mem' := by intro x _; simp
  smul_mem' := by
    intro c y hy x hx
    simp only [Pi.smul_apply, smul_eq_mul]
    calc ∑ i, x i * (c * y i) = c * ∑ i, x i * y i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hy x hx, mul_zero]

/-- `C ⊗ F₃^r`: the `r × r` matrices `c` (rows `i`, columns `j`) whose every column `c(·, j)`
lies in `C`. -/
def colCode {r : ℕ} (C : Submodule (ZMod 3) (Fin r → ZMod 3)) :
    Submodule (ZMod 3) (Fin r → Fin r → ZMod 3) where
  carrier := {c | ∀ j, (fun i => c i j) ∈ C}
  add_mem' := by
    intro a b ha hb j
    exact C.add_mem (ha j) (hb j)
  zero_mem' := by intro j; exact C.zero_mem
  smul_mem' := by
    intro s c hc j
    exact C.smul_mem s (hc j)

/-- `F₃^r ⊗ C`: the `r × r` matrices whose every row `c(i, ·)` lies in `C`. -/
def rowCode {r : ℕ} (C : Submodule (ZMod 3) (Fin r → ZMod 3)) :
    Submodule (ZMod 3) (Fin r → Fin r → ZMod 3) where
  carrier := {c | ∀ i, c i ∈ C}
  add_mem' := by
    intro a b ha hb i
    exact C.add_mem (ha i) (hb i)
  zero_mem' := by intro i; exact C.zero_mem
  smul_mem' := by
    intro s c hc i
    exact C.smul_mem s (hc i)

/-- The tensor code `C_A ⊗ C_B ⊆ F₃^{r×r}`: columns in `C_A` and rows in `C_B`. -/
def tensorCode {r : ℕ} (CA CB : Submodule (ZMod 3) (Fin r → ZMod 3)) :
    Submodule (ZMod 3) (Fin r → Fin r → ZMod 3) :=
  colCode CA ⊓ rowCode CB

/-- Hamming weight of an `r × r` ternary matrix. -/
noncomputable def matWt {r : ℕ} (x : Fin r → Fin r → ZMod 3) : ℕ :=
  hwt (fun p : Fin r × Fin r => x p.1 p.2)

open scoped Classical in
/-- `|c|_col`: the number of nonzero columns of `c`. -/
noncomputable def nonzeroCols {r : ℕ} (c : Fin r → Fin r → ZMod 3) : ℕ :=
  (Finset.univ.filter fun j : Fin r => (fun i => c i j) ≠ 0).card

open scoped Classical in
/-- `|c|_row`: the number of nonzero rows of `c`. -/
noncomputable def nonzeroRows {r : ℕ} (c : Fin r → Fin r → ZMod 3) : ℕ :=
  (Finset.univ.filter fun i : Fin r => c i ≠ 0).card

/-- [GK24] Definition 8: `(C₁, C₂)` is `ρ`-product-expanding. Every `x ∈ C₁ ⊗ F^r + F^r ⊗ C₂` is
`x = c + r'` with `c ∈ C₁ ⊗ F^r`, `r' ∈ F^r ⊗ C₂`, and `|x| ≥ ρ r (|c|_col + |r'|_row)`. -/
def IsProductExpanding {r : ℕ} (ρ : ℝ) (C₁ C₂ : Submodule (ZMod 3) (Fin r → ZMod 3)) : Prop :=
  ∀ x ∈ colCode C₁ ⊔ rowCode C₂, ∃ c ∈ colCode C₁, ∃ r' ∈ rowCode C₂, x = c + r' ∧
    ρ * r * ((nonzeroCols c : ℝ) + nonzeroRows r') ≤ matWt x

/-- `S : Fin r → G` is an inverse-closed generating set of `r` distinct elements whose Cayley graph
`Cay(G, S)` (edges `(g, s g)`) is Ramanujan in the sense of [GK24] Definition 12. Every nontrivial
eigenvalue (on functions orthogonal to the constants) has absolute value `≤ 2√(r − 1)`. For the
symmetric adjacency operator `(A f)(g) = Σ_i f(S i * g)`, this says `‖A f‖² ≤ 4(r − 1)‖f‖²` for
every `f` with `Σ_g f g = 0`. -/
def IsRamanujanCayley {G : Type} [Group G] [Fintype G] {r : ℕ} (S : Fin r → G) : Prop :=
  Function.Injective S ∧ (∀ i, ∃ i', S i' = (S i)⁻¹) ∧ Subgroup.closure (Set.range S) = ⊤ ∧
    ∀ f : G → ℝ, ∑ g, f g = 0 →
      ∑ g, (∑ i, f (S i * g)) ^ 2 ≤ 4 * ((r : ℝ) - 1) * ∑ g, f g ^ 2

/-- A finite group with a distinguished family `S : Fin r → G` (the generators `A = B = S`). -/
structure CayleyData (r : ℕ) where
  /-- The group `G`. -/
  G : Type
  [grp : Group G]
  [fin : Fintype G]
  [deq : DecidableEq G]
  /-- The generating family `S`. -/
  S : Fin r → G

attribute [instance] CayleyData.grp CayleyData.fin CayleyData.deq

/-- `b` is a basis (a linearly independent spanning family) of the subspace `W`. -/
def IsBasisOf {ι M : Type} [AddCommGroup M] [Module (ZMod 3) M] (b : ι → M)
    (W : Submodule (ZMod 3) M) : Prop :=
  LinearIndependent (ZMod 3) b ∧ Submodule.span (ZMod 3) (Set.range b) = W

/-- The qutrits (faces) of the square Cayley complex: `G × Fin r × Fin r`, face `(g, i, j)` =
`{(g,00), (S i g,01), (g S j,10), (S i g S j,11)}`. -/
abbrev TannerSite {r : ℕ} (D : CayleyData r) := D.G × Fin r × Fin r

/-- Row of the `X` check matrix for vertex type `t` (`0 ↦ V₀₀`, `1 ↦ V₁₁`), vertex `h` and local
check `c ∈ C_A ⊗ C_B` written in local coordinates. Face `(g, i, j)` gets `c i j` if it contains the
vertex, else `0`. -/
def tannerXRow {r : ℕ} (D : CayleyData r) (t : Fin 2) (h : D.G) (c : Fin r → Fin r → ZMod 3) :
    TannerSite D → ZMod 3 :=
  fun q =>
    if (if t = 0 then q.1 = h else D.S q.2.1 * q.1 * D.S q.2.2 = h) then c q.2.1 q.2.2 else 0

/-- Row of the `Z` check matrix for vertex type `t` (`0 ↦ V₀₁`, `1 ↦ V₁₀`), vertex `h` and local
check `c ∈ C_A^⊥ ⊗ C_B^⊥`. -/
def tannerZRow {r : ℕ} (D : CayleyData r) (t : Fin 2) (h : D.G) (c : Fin r → Fin r → ZMod 3) :
    TannerSite D → ZMod 3 :=
  fun q =>
    if (if t = 0 then D.S q.2.1 * q.1 = h else q.1 * D.S q.2.2 = h) then c q.2.1 q.2.2 else 0

/-- The `X` check matrix: rows `(t, h, l)` = the `l`-th chosen local check at vertex `h` of
`V₀₀` (`t = 0`) or `V₁₁` (`t = 1`). -/
def tannerHX {r dX : ℕ} (D : CayleyData r) (bX : Fin 2 → D.G → Fin dX → Fin r → Fin r → ZMod 3) :
    Matrix (Fin 2 × D.G × Fin dX) (TannerSite D) (ZMod 3) :=
  fun p => tannerXRow D p.1 p.2.1 (bX p.1 p.2.1 p.2.2)

/-- The `Z` check matrix: rows `(t, h, l)` = the `l`-th chosen local check at vertex `h` of
`V₀₁` (`t = 0`) or `V₁₀` (`t = 1`). -/
def tannerHZ {r dZ : ℕ} (D : CayleyData r) (bZ : Fin 2 → D.G → Fin dZ → Fin r → Fin r → ZMod 3) :
    Matrix (Fin 2 × D.G × Fin dZ) (TannerSite D) (ZMod 3) :=
  fun p => tannerZRow D p.1 p.2.1 (bZ p.1 p.2.1 p.2.2)

/-- The local bases are admissible: at every `X`-vertex a basis of `C_A ⊗ C_B`, at every `Z`-vertex
a basis of `C_A^⊥ ⊗ C_B^⊥`. -/
def AdmissibleBases {r dX dZ : ℕ} (D : CayleyData r) (CA CB : Submodule (ZMod 3) (Fin r → ZMod 3))
    (bX : Fin 2 → D.G → Fin dX → Fin r → Fin r → ZMod 3)
    (bZ : Fin 2 → D.G → Fin dZ → Fin r → Fin r → ZMod 3) : Prop :=
  (∀ t h, IsBasisOf (bX t h) (tensorCode CA CB)) ∧
    ∀ t h, IsBasisOf (bZ t h) (tensorCode (orthCode CA) (orthCode CB))

end NLTMGauged


