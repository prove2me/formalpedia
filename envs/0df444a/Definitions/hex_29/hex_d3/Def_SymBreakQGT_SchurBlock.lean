-- Prove2me | Definitions.hex_29.hex_d3.Def_SymBreakQGT_SchurBlock
-- name    : SymBreakQGT_SchurBlock
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T12:10:23.436062+00:00
-- url     : https://prove2.me/theorems/29d386ff-5fdd-552c-8832-087a1ad0890d
-- title:
--   Typical Schur blocks: H_λ, π_λ, dπ_λ, highest-weight vector, ground component E_λ, filtration F_kH_λ, weights, χ_λ, L_λ, U^lin_λ, C_λ, A_λ, Q_λ, Ξ₁-Ξ₅, D_λ
-- statement:
--   # Typical Schur blocks: `H_λ`, `dπ_λ`, the ground component `E_λ`, the filtration `F_kH_λ`,
--   # weights, and the normalized ladder operators of Appendix J 1-2
--
--   Yamaguchi–Tajima, arXiv:2609.11926v3, Eqs. (I.53)-(I.59) (SM p. 49), (J.1)-(J.12), Definition J.2
--   (SM pp. 56-58), (J.45), Definitions J.14, J.16 and (J.81)-(J.91) (SM pp. 62-66).
--
--   **Model.** `H = ℂ^D` in the fixed ordered eigenbasis of `ρ₀` (I.32): `ρ₀ = diag(μ)` with
--   `μ₁ ≥ ⋯ ≥ μ_D`; blocks `I_a` are the level sets of `μ`. For a partition `λ ⊢ n` (`λ ∈ Par n D`)
--   the tensor power `H^{⊗n}` has its `n` slots labelled by the cells of `λ` (`SlotIdx λ = cells λ → Fin D`;
--   relabelling slots commutes with every `X^{⊗n}`). `hwVec λ = ⊗_{columns j} (e_1 ∧ ⋯ ∧ e_{λ'_j})` (unnormalized
--   antisymmetrizers, written as determinants) is a highest-weight vector of weight `λ`, and
--   `Hlam λ = span{X^{⊗n} hwVec λ : X ∈ L(H)}` is the irreducible `GL(H)`-module of highest weight `λ`
--   (Fact I.7 is quoted by the paper; this is one copy of `H_λ` inside `H^{⊗n}`, with the induced inner
--   product, unique up to unitary equivalence). On it `π_λ(X) = X^{⊗n}` (`cellPow`) and
--   `dπ_λ(X) = Σ_slots X^{(c)}` (`dpi`), Eq. (I.57).
--
--   * `lAlg μ`, `nPlus μ`, `nMinus μ` — `l = ⊕_a L(V_a)`, `n_+ = ⊕_{ζ_a>ζ_b} L(V_b, V_a)` (entries `(i, j)`
--     with `μ_i > μ_j`), `n_− = ⊕ L(V_a, V_b)` (`μ_i < μ_j`) (J.1), (I.3); `projMinus/Zero/Plus` the
--     Hilbert–Schmidt orthogonal projections `P_−, P_0, P_+`.
--   * `vlam` — the normalized highest-weight vector; `Elam = U(l) v_λ` (J.5); `Fk k = U_{≤k}(n_−) E_λ` (J.6).
--   * `IsWeightVec ω u`, `Wt S` — `t`-weight vectors and the set of weights (J.11)-(J.12).
--   * `blockTotal μ λ i = |λ(a)| = Σ_{j ∈ I_a} λ_j`, `blockSize μ i = d_a` for `i ∈ I_a`; `chiLam μ λ L`
--     `= Σ_a Tr_{V_a}(L^{(a)}) |λ(a)|/d_a` (J.45).
--   * Coordinates on `K_hor`: `x : JMode μ → ℂ`, `x = Σ x_kl E_kl` (I.33), `⟨u, x⟩ = Σ ū_kl x_kl`.
--     `Lmat μ λ x = Σ s_kl(λ)^{−1/2} x_kl |e_l⟩⟨e_k|` (`L_λ`, J.73); `Umat μ λ w = Σ s_kl(λ)^{−1/2} w_kl |e_k⟩⟨e_l|`
--     (`U^lin_λ(ū)` with `w` the coordinates of `ū`, i.e. `w = conj u`, J.74); `LmatInv`, `UmatInv` their
--     inverses on `n_−`, `n_+`; `Clam x = dπ_λ(L_λ(x))`, `Alin w = dπ_λ(U^lin_λ(w))`,
--     `Alam u = Alin (conj u)` (J.79)-(J.80).
--   * `Qlam μ λ w x = [U^lin_λ(w), L_λ(x)]` (J.84) and `Xi1 … Xi5`, `Dlam` of (J.81)-(J.91).
--   * `vnorm v = (Σ |v_x|²)^{1/2}`; `hsNorm X` — the Hilbert–Schmidt norm.
-- source:
--   K. Yamaguchi, H. Tajima, Quantifying Symmetry Breaking with Metric Adjusted Quantum Geometric Tensors, arXiv:2609.11926v3, Eqs. (I.53)-(I.59), (J.1)-(J.12), (J.45), Definitions J.2, J.14, J.16, (J.81)-(J.91), SM pp. 49-66

import Mathlib
import Definitions.hex_ac.hex_3b.Def_SymBreakQGT_QLAN

/-!
# Typical Schur blocks: `H_λ`, `dπ_λ`, the ground component `E_λ`, the filtration `F_kH_λ`,
# weights, and the normalized ladder operators of Appendix J 1-2

Yamaguchi–Tajima, arXiv:2609.11926v3, Eqs. (I.53)-(I.59) (SM p. 49), (J.1)-(J.12), Definition J.2
(SM pp. 56-58), (J.45), Definitions J.14, J.16 and (J.81)-(J.91) (SM pp. 62-66).

**Model.** `H = ℂ^D` in the fixed ordered eigenbasis of `ρ₀` (I.32): `ρ₀ = diag(μ)` with
`μ₁ ≥ ⋯ ≥ μ_D`; blocks `I_a` are the level sets of `μ`. For a partition `λ ⊢ n` (`λ ∈ Par n D`)
the tensor power `H^{⊗n}` has its `n` slots labelled by the cells of `λ` (`SlotIdx λ = cells λ → Fin D`;
relabelling slots commutes with every `X^{⊗n}`). `hwVec λ = ⊗_{columns j} (e_1 ∧ ⋯ ∧ e_{λ'_j})` (unnormalized
antisymmetrizers, written as determinants) is a highest-weight vector of weight `λ`, and
`Hlam λ = span{X^{⊗n} hwVec λ : X ∈ L(H)}` is the irreducible `GL(H)`-module of highest weight `λ`
(Fact I.7 is quoted by the paper; this is one copy of `H_λ` inside `H^{⊗n}`, with the induced inner
product, unique up to unitary equivalence). On it `π_λ(X) = X^{⊗n}` (`cellPow`) and
`dπ_λ(X) = Σ_slots X^{(c)}` (`dpi`), Eq. (I.57).

* `lAlg μ`, `nPlus μ`, `nMinus μ` — `l = ⊕_a L(V_a)`, `n_+ = ⊕_{ζ_a>ζ_b} L(V_b, V_a)` (entries `(i, j)`
  with `μ_i > μ_j`), `n_− = ⊕ L(V_a, V_b)` (`μ_i < μ_j`) (J.1), (I.3); `projMinus/Zero/Plus` the
  Hilbert–Schmidt orthogonal projections `P_−, P_0, P_+`.
* `vlam` — the normalized highest-weight vector; `Elam = U(l) v_λ` (J.5); `Fk k = U_{≤k}(n_−) E_λ` (J.6).
* `IsWeightVec ω u`, `Wt S` — `t`-weight vectors and the set of weights (J.11)-(J.12).
* `blockTotal μ λ i = |λ(a)| = Σ_{j ∈ I_a} λ_j`, `blockSize μ i = d_a` for `i ∈ I_a`; `chiLam μ λ L`
  `= Σ_a Tr_{V_a}(L^{(a)}) |λ(a)|/d_a` (J.45).
* Coordinates on `K_hor`: `x : JMode μ → ℂ`, `x = Σ x_kl E_kl` (I.33), `⟨u, x⟩ = Σ ū_kl x_kl`.
  `Lmat μ λ x = Σ s_kl(λ)^{−1/2} x_kl |e_l⟩⟨e_k|` (`L_λ`, J.73); `Umat μ λ w = Σ s_kl(λ)^{−1/2} w_kl |e_k⟩⟨e_l|`
  (`U^lin_λ(ū)` with `w` the coordinates of `ū`, i.e. `w = conj u`, J.74); `LmatInv`, `UmatInv` their
  inverses on `n_−`, `n_+`; `Clam x = dπ_λ(L_λ(x))`, `Alin w = dπ_λ(U^lin_λ(w))`,
  `Alam u = Alin (conj u)` (J.79)-(J.80).
* `Qlam μ λ w x = [U^lin_λ(w), L_λ(x)]` (J.84) and `Xi1 … Xi5`, `Dlam` of (J.81)-(J.91).
* `vnorm v = (Σ |v_x|²)^{1/2}`; `hsNorm X` — the Hilbert–Schmidt norm.
-/

noncomputable section

open Matrix
open scoped ComplexOrder

attribute [local instance] Classical.propDecidable

namespace SymBreakQGT

open OneHalfDeFinetti

variable {D : ℕ}

/-- The slot labels of `H^{⊗n}`, `n = |λ|`: the cells of `λ`. -/
abbrev Cell (lam : Fin D → ℕ) : Type := ↥(cells lam)

/-- Basis labels of `H^{⊗n}` with slots indexed by the cells of `λ`. -/
abbrev SlotIdx (lam : Fin D → ℕ) : Type := Cell lam → Fin D

/-- `π_λ(X) = X^{⊗n}` on `H^{⊗n}` (slots = cells of `λ`). -/
def cellPow (lam : Fin D → ℕ) (X : Matrix (Fin D) (Fin D) ℂ) :
    Matrix (SlotIdx lam) (SlotIdx lam) ℂ :=
  Matrix.of fun x y => ∏ c, X (x c) (y c)

/-- `dπ_λ(X) = Σ_c I ⊗ ⋯ ⊗ X^{(c)} ⊗ ⋯ ⊗ I` (I.57). -/
def dpi (lam : Fin D → ℕ) (X : Matrix (Fin D) (Fin D) ℂ) : Matrix (SlotIdx lam) (SlotIdx lam) ℂ :=
  Matrix.of fun x y => ∑ c, X (x c) (y c) * ∏ c' ∈ Finset.univ.erase c, (if x c' = y c' then 1 else 0)

/-- The `(a, b)` matrix of column `j` of a filling `x`: row `a` of column `j` is the indicator of
`x(a, j)` if `(a, j)` is a cell, and the identity row otherwise. -/
def colMat (lam : Fin D → ℕ) (x : SlotIdx lam) (j : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun a b => if h : (a, j) ∈ cells lam then (if x ⟨(a, j), h⟩ = b then 1 else 0)
    else (if a = b then 1 else 0)

/-- The highest-weight vector `⊗_{columns j} (e_1 ∧ ⋯ ∧ e_{λ'_j})` (unnormalized). -/
def hwVec (lam : Fin D → ℕ) : SlotIdx lam → ℂ :=
  fun x => ∏ j ∈ Finset.range (∑ i, lam i), (colMat lam x j).det

/-- The Euclidean norm of a coefficient vector. -/
def vnorm {ι : Type*} [Fintype ι] (v : ι → ℂ) : ℝ := Real.sqrt (∑ x, ‖v x‖ ^ 2)

/-- The Hilbert–Schmidt norm of a matrix. -/
def hsNorm {m n : Type*} [Fintype m] [Fintype n] (X : Matrix m n ℂ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ‖X i j‖ ^ 2)

/-- `H_λ = span{X^{⊗n} v : X ∈ L(H)}`, the `GL(H)`-module generated by the highest-weight vector. -/
def Hlam (lam : Fin D → ℕ) : Submodule ℂ (SlotIdx lam → ℂ) :=
  Submodule.span ℂ (Set.range fun X : Matrix (Fin D) (Fin D) ℂ => cellPow lam X *ᵥ hwVec lam)

/-- The normalized highest-weight vector `v_λ`. -/
def vlam (lam : Fin D → ℕ) : SlotIdx lam → ℂ := ((vnorm (hwVec lam))⁻¹ : ℂ) • hwVec lam

/-- `l = ⊕_a L(V_a)`: block-diagonal matrices. -/
def lAlg (μ : Fin D → ℝ) : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ) where
  carrier := {X | ∀ i j, μ i ≠ μ j → X i j = 0}
  add_mem' := by intro a b ha hb i j h; simp [ha i j h, hb i j h]
  zero_mem' := by intro i j _; rfl
  smul_mem' := by intro c a ha i j h; simp [ha i j h]

/-- `n_+ = ⊕_{ζ_a > ζ_b} L(V_b, V_a)`: entries `(i, j)` with `μ_i > μ_j` only. -/
def nPlus (μ : Fin D → ℝ) : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ) where
  carrier := {X | ∀ i j, ¬ μ j < μ i → X i j = 0}
  add_mem' := by intro a b ha hb i j h; simp [ha i j h, hb i j h]
  zero_mem' := by intro i j _; rfl
  smul_mem' := by intro c a ha i j h; simp [ha i j h]

/-- `n_− = ⊕_{ζ_a > ζ_b} L(V_a, V_b)`: entries `(i, j)` with `μ_i < μ_j` only. -/
def nMinus (μ : Fin D → ℝ) : Submodule ℂ (Matrix (Fin D) (Fin D) ℂ) where
  carrier := {X | ∀ i j, ¬ μ i < μ j → X i j = 0}
  add_mem' := by intro a b ha hb i j h; simp [ha i j h, hb i j h]
  zero_mem' := by intro i j _; rfl
  smul_mem' := by intro c a ha i j h; simp [ha i j h]

/-- The orthogonal projections `P_−`, `P_0`, `P_+` of `g = n_− ⊕ l ⊕ n_+` (Hilbert–Schmidt). -/
def projMinus (μ : Fin D → ℝ) (X : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun i j => if μ i < μ j then X i j else 0
def projZero (μ : Fin D → ℝ) (X : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun i j => if μ i = μ j then X i j else 0
def projPlus (μ : Fin D → ℝ) (X : Matrix (Fin D) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  Matrix.of fun i j => if μ j < μ i then X i j else 0

/-- The operator word `dπ(X₁) ⋯ dπ(X_m)`. -/
def opWord (lam : Fin D → ℕ) (Xs : List (Matrix (Fin D) (Fin D) ℂ)) :
    Matrix (SlotIdx lam) (SlotIdx lam) ℂ :=
  (Xs.map (dpi lam)).prod

/-- The ground component `E_λ = U(l) v_λ = span{dπ(L₁) ⋯ dπ(L_m) v_λ : L_i ∈ l}` (J.5). -/
def Elam (μ : Fin D → ℝ) (lam : Fin D → ℕ) : Submodule ℂ (SlotIdx lam → ℂ) :=
  Submodule.span ℂ {u | ∃ Ls : List (Matrix (Fin D) (Fin D) ℂ), (∀ L ∈ Ls, L ∈ lAlg μ) ∧
    u = opWord lam Ls *ᵥ vlam lam}

/-- The `k`-excitation filtration `F_kH_λ = U_{≤k}(n_−) E_λ` (J.6). -/
def Fk (μ : Fin D → ℝ) (lam : Fin D → ℕ) (k : ℕ) : Submodule ℂ (SlotIdx lam → ℂ) :=
  Submodule.span ℂ {u | ∃ (Xs : List (Matrix (Fin D) (Fin D) ℂ)) (ξ : SlotIdx lam → ℂ),
    Xs.length ≤ k ∧ (∀ X ∈ Xs, X ∈ nMinus μ) ∧ ξ ∈ Elam μ lam ∧ u = opWord lam Xs *ᵥ ξ}

/-- A `t`-weight vector of weight `ω`: `u ≠ 0` and `dπ(E_ii) u = ω_i u` for all `i` (J.11). -/
def IsWeightVec (lam : Fin D → ℕ) (ω : Fin D → ℝ) (u : SlotIdx lam → ℂ) : Prop :=
  u ≠ 0 ∧ ∀ i, dpi lam (Matrix.single i i 1) *ᵥ u = (ω i : ℂ) • u

/-- The weights `Wt(S) = {ω : S contains a weight vector of weight ω}` of a subspace (J.12). -/
def Wt (lam : Fin D → ℕ) (S : Submodule ℂ (SlotIdx lam → ℂ)) : Set (Fin D → ℝ) :=
  {ω | ∃ u ∈ S, IsWeightVec lam ω u}

/-- `|λ(a)| = Σ_{j ∈ I_a} λ_j` for the block `I_a ∋ i`. -/
def blockTotal (μ : Fin D → ℝ) (lam : Fin D → ℕ) (i : Fin D) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => μ j = μ i), (lam j : ℝ)

/-- `d_a = |I_a|` for the block `I_a ∋ i`. -/
def blockSize (μ : Fin D → ℝ) (i : Fin D) : ℕ := (Finset.univ.filter (fun j => μ j = μ i)).card

/-- `χ_λ(L) = Σ_a Tr_{V_a}(L^{(a)}) |λ(a)|/d_a` (J.45). -/
def chiLam (μ : Fin D → ℝ) (lam : Fin D → ℕ) (L : Matrix (Fin D) (Fin D) ℂ) : ℂ :=
  ∑ i, L i i * ((blockTotal μ lam i / blockSize μ i : ℝ) : ℂ)

/-- The `|e_l⟩⟨e_k|`-coordinates: `L_λ(x) = Σ_{(k,l) ∈ J} s_kl(λ)^{−1/2} x_kl |e_l⟩⟨e_k|` (J.73). -/
def Lmat (μ : Fin D → ℝ) (lam : Fin D → ℕ) (x : JMode μ → ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  ∑ j : JMode μ, (x j * ((Real.sqrt (blockGap μ lam j.1.1 j.1.2))⁻¹ : ℂ)) •
    Matrix.single j.1.2 j.1.1 1

/-- `U^lin_λ(w) = Σ_{(k,l) ∈ J} s_kl(λ)^{−1/2} w_kl |e_k⟩⟨e_l|` (J.74), `w` the coordinates of `ū`. -/
def Umat (μ : Fin D → ℝ) (lam : Fin D → ℕ) (w : JMode μ → ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  ∑ j : JMode μ, (w j * ((Real.sqrt (blockGap μ lam j.1.1 j.1.2))⁻¹ : ℂ)) •
    Matrix.single j.1.1 j.1.2 1

/-- `(L_λ)⁻¹ : n_− → K_hor`, `X ↦ (s_kl^{1/2} X_lk)_{(k,l)}`. -/
def LmatInv (μ : Fin D → ℝ) (lam : Fin D → ℕ) (X : Matrix (Fin D) (Fin D) ℂ) : JMode μ → ℂ :=
  fun j => (Real.sqrt (blockGap μ lam j.1.1 j.1.2) : ℂ) * X j.1.2 j.1.1

/-- `(U^lin_λ)⁻¹ : n_+ → K̄_hor`, `Y ↦ (s_kl^{1/2} Y_kl)_{(k,l)}`. -/
def UmatInv (μ : Fin D → ℝ) (lam : Fin D → ℕ) (Y : Matrix (Fin D) (Fin D) ℂ) : JMode μ → ℂ :=
  fun j => (Real.sqrt (blockGap μ lam j.1.1 j.1.2) : ℂ) * Y j.1.1 j.1.2

/-- `C_λ(x) = dπ_λ(L_λ(x))` (J.79). -/
def Clam (μ : Fin D → ℝ) (lam : Fin D → ℕ) (x : JMode μ → ℂ) :
    Matrix (SlotIdx lam) (SlotIdx lam) ℂ := dpi lam (Lmat μ lam x)

/-- `A^lin_λ(w) = dπ_λ(U^lin_λ(w))` (J.79). -/
def Alin (μ : Fin D → ℝ) (lam : Fin D → ℕ) (w : JMode μ → ℂ) :
    Matrix (SlotIdx lam) (SlotIdx lam) ℂ := dpi lam (Umat μ lam w)

/-- `A_λ(u) = A^lin_λ(ū)` (J.80): antilinear in `u`. -/
def Alam (μ : Fin D → ℝ) (lam : Fin D → ℕ) (u : JMode μ → ℂ) :
    Matrix (SlotIdx lam) (SlotIdx lam) ℂ := Alin μ lam (fun j => star (u j))

/-- `⟨u, x⟩_{K_hor} = Σ ū_kl x_kl`. -/
def khorInner {μ : Fin D → ℝ} (u x : JMode μ → ℂ) : ℂ := ∑ j, star (u j) * x j

/-- `Q_λ(ū, x) = [U^lin_λ(ū), L_λ(x)]` (J.84). -/
def Qlam (μ : Fin D → ℝ) (lam : Fin D → ℕ) (u x : JMode μ → ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  let w : JMode μ → ℂ := fun j => star (u j)
  Umat μ lam w * Lmat μ lam x - Lmat μ lam x * Umat μ lam w

/-- `Ξ₁(x, y) = √n (L_λ)⁻¹([L_λ(x), L_λ(y)])` (J.81). -/
def Xi1 (μ : Fin D → ℝ) (lam : Fin D → ℕ) (n : ℕ) (x y : JMode μ → ℂ) : JMode μ → ℂ :=
  (Real.sqrt n : ℂ) • LmatInv μ lam (Lmat μ lam x * Lmat μ lam y - Lmat μ lam y * Lmat μ lam x)

/-- `Ξ₂(ū, x) = √n (L_λ)⁻¹(Q⁻_λ(ū, x))` (J.86). -/
def Xi2 (μ : Fin D → ℝ) (lam : Fin D → ℕ) (n : ℕ) (u x : JMode μ → ℂ) : JMode μ → ℂ :=
  (Real.sqrt n : ℂ) • LmatInv μ lam (projMinus μ (Qlam μ lam u x))

/-- `Ξ₃(ū, x) = √n (U^lin_λ)⁻¹(Q⁺_λ(ū, x))` (J.86), as the coordinates of an element of `K̄_hor`. -/
def Xi3 (μ : Fin D → ℝ) (lam : Fin D → ℕ) (n : ℕ) (u x : JMode μ → ℂ) : JMode μ → ℂ :=
  (Real.sqrt n : ℂ) • UmatInv μ lam (projPlus μ (Qlam μ lam u x))

/-- `Ξ₄(ū, x, y) = n (L_λ)⁻¹([Q⁰_λ(ū, x), L_λ(y)])` (J.90). -/
def Xi4 (μ : Fin D → ℝ) (lam : Fin D → ℕ) (n : ℕ) (u x y : JMode μ → ℂ) : JMode μ → ℂ :=
  (n : ℂ) • LmatInv μ lam (projZero μ (Qlam μ lam u x) * Lmat μ lam y -
    Lmat μ lam y * projZero μ (Qlam μ lam u x))

/-- `Ξ₅(ū, x, ȳ) = n (U^lin_λ)⁻¹([Q⁰_λ(ū, x), U^lin_λ(ȳ)])` (J.90). -/
def Xi5 (μ : Fin D → ℝ) (lam : Fin D → ℕ) (n : ℕ) (u x y : JMode μ → ℂ) : JMode μ → ℂ :=
  let wy : JMode μ → ℂ := fun j => star (y j)
  (n : ℂ) • UmatInv μ lam (projZero μ (Qlam μ lam u x) * Umat μ lam wy -
    Umat μ lam wy * projZero μ (Qlam μ lam u x))

/-- `D_λ(ū, x) = dπ_λ(Q⁰_λ(ū, x)) − ⟨u, x⟩ I` (J.87). -/
def Dlam (μ : Fin D → ℝ) (lam : Fin D → ℕ) (u x : JMode μ → ℂ) :
    Matrix (SlotIdx lam) (SlotIdx lam) ℂ :=
  dpi lam (projZero μ (Qlam μ lam u x)) - khorInner u x • 1

end SymBreakQGT


