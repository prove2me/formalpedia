-- Prove2me | Definitions.hex_a5.hex_61.Def_SharpQCap_Placements
-- name    : SharpQCap_Placements
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:10:13.876629+00:00
-- url     : https://prove2.me/theorems/a5612d05-2e33-5738-aadb-805e840f8f5a
-- title:
--   Decoder placements and the fidelity projectors $P_x$ on $H_{\mathrm{tot}}$ (Eqs. (S5)–(S6))
-- statement:
--   Fix $n$, $M$, an output system $B$, and for every $x\in\{0,1\}^n$ an ancilla $G_x$, an environment $E_x$ and a unitary $U_x:B_xG_x\to\hat SE_x$ ($|\hat S|=|R|=M$, $B_x=\bigotimes_jB_{j,x_j}$, every $B_{j,c}\simeq B$). On $H_{\mathrm{tot}}=H_R\otimes\bigotimes_j(H_{B_{j,0}}\otimes H_{B_{j,1}})\otimes\bigotimes_yH_{G_y}$ (Eq. (S5)) the **fidelity projector** of placement $x$ is
--   $$P_x=(I_R\otimes U_x^\dagger)(\Phi_{R\hat S}\otimes I_{E_x})(I_R\otimes U_x)\otimes I_{B_{\bar x}}\otimes I_{G_{\neq x}}\qquad\text{(S6)},$$
--   with $B_{\bar x}=\bigotimes_jB_{j,1-x_j}$ and $G_{\ne x}=\bigotimes_{y\ne x}G_y$.
--
--   **Formalization Note.** A basis label of $\bigotimes_j(B_{j,0}\otimes B_{j,1})$ is $b:\{1..n\}\times\{0,1\}\to B$; the "canonical tensor-factor permutations" of the paper are the explicit selections $b\mapsto(j\mapsto b_{j,x_j})$ and $b\mapsto(j\mapsto b_{j,1-x_j})$. Expanding $\Phi_{R\hat S}$ gives the entries $\langle r,b,g|P_x|r',b',g'\rangle=[b_{\bar x}=b'_{\bar x}][g_{\ne x}=g'_{\ne x}]\,M^{-1}\sum_e\overline{U_x((r,e),(b_x,g_x))}\,U_x((r',e),(b'_x,g'_x))$. $U_x$ is a matrix with rows $\hat S\times E_x$ and columns $B_x\times G_x$; its unitarity is a hypothesis where it is used.
-- source:
--   Kondra, Brinster, Kampermann, Bruß, Wyderka, Sharp Quantum Capacity Thresholds, arXiv:2608.01308v1, Supplemental Material, Appendix S1, Eqs. (S1)–(S6), p. 11

import Mathlib

/-!
# Decoder placements and fidelity projectors on the common space `H_tot` (Appendix S1)

Kondra, Brinster, Kampermann, Bruß, Wyderka, arXiv:2608.01308v1, Supplemental Material,
Appendix S1, p. 11:

"`B := ⊗_{j=1}^n (B_{j,0} ⊗ B_{j,1})` (S1). For `x ∈ {0,1}ⁿ` put `B_x := ⊗_j B_{j,x_j}` … To each `x`
we attach a private ancilla `G_x`, prepared in `|0⟩`, and a unitary dilation; the ancilla and
environment are enlarged as necessary so that the input and output dimensions match,
`U_x : B_x G_x → Ŝ E_x` (S4) of a copy `D_x` of the decoder … All objects are placed on the common
space `H_tot := H_R ⊗ ⊗_j (H_{B_{j,0}} ⊗ H_{B_{j,1}}) ⊗ ⊗_{y∈{0,1}ⁿ} H_{G_y}` (S5), and the fidelity
projector of the `x`-th placement is
`P_x := (I_R ⊗ U_x†)(Φ_{RŜ} ⊗ I_{E_x})(I_R ⊗ U_x) ⊗ I_{B_x̄} ⊗ I_{G_{≠x}}` (S6), where
`B_x̄ := ⊗_j B_{j,1−x_j}` is the complementary selection and `G_{≠x} := ⊗_{y≠x} G_y`. Canonical
tensor-factor permutations needed to place `U_x` on `B_x G_x` are understood throughout."

Encoding: `{0,1}ⁿ` is `Fin n → Bool`; all `B_{j,c}` are copies of `B`, so a basis vector of
`⊗_j (B_{j,0} ⊗ B_{j,1})` is `b : Fin n → Bool → B` (`b j c` the label on `B_{j,c}`); `R` and `Ŝ` are
`Fin M`; the ancilla `G_y` and the environment `E_x` are arbitrary finite types. The tensor-factor
permutations are made explicit by the selections `selectB x b = (j ↦ b j (x j))` (the factor
`B_x`) and `unselectB x b = (j ↦ b j (¬ x j))` (the factor `B_x̄`). Expanding
`Φ_{RŜ} = M^{−1} ∑_{i,i'} |i i⟩⟨i' i'|` gives the matrix entries of `P_x` below.
-/

open Matrix

namespace SharpQCap

section

variable {n M : ℕ} {B : Type}

/-- The selected factor `B_x = ⊗_j B_{j,x_j}` of a basis label `b` of `⊗_j (B_{j,0} ⊗ B_{j,1})`. -/
def selectB (x : Fin n → Bool) (b : Fin n → Bool → B) : Fin n → B :=
  fun j => b j (x j)

/-- The complementary selection `B_x̄ = ⊗_j B_{j,1−x_j}`. -/
def unselectB (x : Fin n → Bool) (b : Fin n → Bool → B) : Fin n → B :=
  fun j => b j (!(x j))

/-- The index type of `H_tot = H_R ⊗ ⊗_j (H_{B_{j,0}} ⊗ H_{B_{j,1}}) ⊗ ⊗_y H_{G_y}` (Eq. (S5)). -/
abbrev Htot (n M : ℕ) (B : Type) (G : (Fin n → Bool) → Type) : Type :=
  Fin M × (Fin n → Bool → B) × ((y : Fin n → Bool) → G y)

open Classical in
/-- **The fidelity projector `P_x`** (Eq. (S6)) of the placement `x`, for unitaries
`U_x : B_x ⊗ G_x → Ŝ ⊗ E_x` given as matrices indexed by `Fin M × E x` (rows, `Ŝ E_x`) and
`(Fin n → B) × G x` (columns, `B_x G_x`):
`⟨r, b, g| P_x |r', b', g'⟩ = [b_x̄ = b'_x̄] [g_{≠x} = g'_{≠x}] · M^{−1} ∑_e conj(U_x(r,e),(b_x,g_x)) U_x(r',e),(b'_x,g'_x)`,
which is `(I_R ⊗ U_x†)(Φ_{RŜ} ⊗ I_{E_x})(I_R ⊗ U_x) ⊗ I_{B_x̄} ⊗ I_{G_{≠x}}` after the canonical
permutation of tensor factors. -/
noncomputable def placementProj (G E : (Fin n → Bool) → Type) [∀ x, Fintype (E x)]
    (U : ∀ x, Matrix (Fin M × E x) ((Fin n → B) × G x) ℂ) (x : Fin n → Bool) :
    Matrix (Htot n M B G) (Htot n M B G) ℂ :=
  Matrix.of fun p p' =>
    if unselectB x p.2.1 = unselectB x p'.2.1 ∧ (∀ y, y ≠ x → p.2.2 y = p'.2.2 y) then
      (M : ℂ)⁻¹ * ∑ e : E x, star (U x (p.1, e) (selectB x p.2.1, p.2.2 x)) *
        U x (p'.1, e) (selectB x p'.2.1, p'.2.2 x)
    else 0

end

end SharpQCap


