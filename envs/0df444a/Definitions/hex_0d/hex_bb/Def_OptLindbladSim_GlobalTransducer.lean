-- Prove2me | Definitions.hex_0d.hex_bb.Def_OptLindbladSim_GlobalTransducer
-- name    : OptLindbladSim_GlobalTransducer
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:47:47.136377+00:00
-- url     : https://prove2.me/theorems/0dbb33f2-c5de-5ac0-8d49-bfbae0cd1562
-- title:
--   The global transducer: W_j (25), H_J ⊕ K (57), G_j, Q (64), S = (G_{J−1}⋯G_0)Q (65), Γ (61), blocks S_00…S_11 (69), and the time-dependent S of (101)
-- statement:
--   $R_{<J}=\mathcal H_{E_0}\otimes\cdots\otimes\mathcal H_{E_{J-1}}$ has the basis of label strings $(\ell_0,\dots,\ell_{J-1})$; $\mathcal H_J=R_{<J}\otimes\mathcal H_S$ and $\mathcal H_j\subseteq\mathcal H_J$ is spanned by strings vanishing from position $j$ on. $\mathcal K_j=R_{<j}\otimes\mathcal H_{{\rm priv},j}$ and $\mathcal K=\bigoplus_j\mathcal K_j$ (57).
--   - `Wpart V n` is $W_n$ of (25): $W_0\psi=\psi_0=|0\cdots0\rangle\otimes\psi$, $W_{j+1}=(I_{R<j}\otimes V_j)W_j$; `WJ` is $W_J$ for $V_j=W_\delta$.
--   - `Gj G j` is $G_j$: $I_{R<j}\otimes G$ on $\mathcal H_{j+1}\oplus\mathcal K_j$ under the identification (59), the identity on its orthogonal complement.
--   - `Qmat` is $Q=I_{\mathcal H_J}\oplus\bigoplus_j(I_{R<j}\otimes\Omega_j)$ (64) and `Sgen` is $S=(G_{J-1}\cdots G_0)Q$ (65).
--   - `Gam` is $\Gamma\psi=\bigoplus_jx_j$, $x_j=(I_{R<j}\otimes\gamma^{(j)})W_j\psi$ (58), (61).
--   - `Strans`, `GammaT`: the time-independent $S$ and $\Gamma$ ($\Omega_j=\Omega$, $\gamma^{(j)}=\gamma$, $G$ from $\kappa,\beta$ of $\delta$); `Stranstd`, `GammaTtd`, `WJtd`: the construction (101) with $\Omega_j=U_{H,j}\oplus U_{B,j}\oplus U_{B,j}^\dagger$ and steps built from $(H_j,B_j)$.
--   - `blk00`, `blk01`, `blk10`, `blk11` are $S_{00},S_{01},S_{10},S_{11}$ with respect to $\mathcal H_J\oplus\mathcal K$ (69).
-- source:
--   Chen, Gao, Wang, Zhou, Query-Optimal and Gate-Efficient Lindbladian Simulation, arXiv:2609.18757v2, Sections 2, 4 and 8, (25), (57)-(65), (69), (101), pp. 11-12, 20-23, 34

import Definitions.hex_26.hex_af.Def_OptLindbladSim_LocalTransducer

/-!
Chen, Gao, Wang, Zhou, arXiv:2609.18757v2, Sections 2 and 4, (25), (57)-(65), (69), pp. 11-12, 20-23,
and Section 8, (101), p. 34: the product isometries `W_j`, the global spaces `H_J ⊕ K`,
the updates `G_j`, the query `Q`, the transducer `S = (G_{J−1}⋯G_0)Q`, the catalyst `Γ` and the
blocks `S_00, S_01, S_10, S_11`.

**Formalization Note** `R_{<J} = H_{E_0} ⊗ ⋯ ⊗ H_{E_{J−1}}` is indexed by label strings
`Fin J → Lab m`, so `H_J = R_{<J} ⊗ H_S` is `Pub J m ι`, and `H_j ⊆ H_J` is the span of strings
vanishing from position `j` on (the fixed factors `|0⟩_{E_r}`, `r ≥ j`). `K_j = R_{<j} ⊗ H_{priv,j}`
is indexed by `(j, w, p)` with `w` a string vanishing from position `j` on, and `K = ⊕_j K_j`.
Under the identification (59), `G_j` acts as `I_{R<j} ⊗ G` on `H_{j+1} ⊕ K_j` (a basis vector of
this block is determined by its prefix in `R_{<j}` and its local index in `(H_{E_j} ⊗ H_S) ⊕ H_priv`)
and as the identity elsewhere. The constructions take step data per grid point (`V_j`, `γ^{(j)}`,
`Ω_j`), so that (25), (58), (61), (64), (65) (constant data) and (101) (time-dependent data) are
instances of one definition.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Matrix ComplexConjugate

namespace OptLindbladSim

open LindbladQueryOptimal.Simulation

/-- Kraus-label strings `(ℓ_0, …, ℓ_{J−1})`, the basis of `R_{<J}`. -/
abbrev Str (J m : ℕ) := Fin J → Lab m

/-- The public space `H_J = R_{<J} ⊗ H_S`. -/
abbrev Pub (J m : ℕ) (ι : Type) := Str J m × ι

/-- The private space `K = ⊕_j K_j`, `K_j = R_{<j} ⊗ H_{priv,j}` (57). -/
abbrev KIdx (J m : ℕ) (AH AB ι : Type) :=
  Σ j : Fin J, {w : Str J m // ∀ r : Fin J, j ≤ r → w r = 0} × Priv AH AB ι m

/-- The global space `H_J ⊕ K` (57). -/
abbrev Glob (J m : ℕ) (AH AB ι : Type) := Pub J m ι ⊕ KIdx J m AH AB ι

variable {AH AB ι : Type} [Fintype AH] [Fintype AB] [Fintype ι]
  [DecidableEq AH] [DecidableEq AB] [DecidableEq ι] {J m : ℕ}

/-- Membership of a basis vector in `H_{j+1} ⊕ K_j`. -/
def inBlock (j : Fin J) : Glob J m AH AB ι → Bool
  | .inl (w, _) => decide (∀ r : Fin J, j < r → w r = 0)
  | .inr ⟨k, _, _⟩ => decide (k = j)

/-- The `R_{<j}` part of a basis vector of `H_{j+1} ⊕ K_j` (labels at positions `≥ j` cleared). -/
def pre (j : Fin J) : Glob J m AH AB ι → Str J m
  | .inl (w, _) => fun r => if r < j then w r else 0
  | .inr ⟨_, w, _⟩ => w.1

/-- The local index in `(H_{E_j} ⊗ H_S) ⊕ H_{priv,j}` of a basis vector of `H_{j+1} ⊕ K_j`. -/
def loc (j : Fin J) : Glob J m AH AB ι → Loc AH AB ι m
  | .inl (w, x) => .inl (w j, x)
  | .inr ⟨_, _, p⟩ => .inr p

/-- `G_j`: `I_{R<j} ⊗ G` on `H_{j+1} ⊕ K_j` under (59), the identity on its complement. -/
def Gj (G : Op (Loc AH AB ι m)) (j : Fin J) : Op (Glob J m AH AB ι) :=
  Matrix.of fun o i =>
    if inBlock j i then (if inBlock j o ∧ pre j o = pre j i then G (loc j o) (loc j i) else 0)
    else if o = i then 1 else 0

/-- `Q = I_{H_J} ⊕ ⊕_j (I_{R<j} ⊗ Ω_j)` (64), (101). -/
def Qmat (Ωf : Fin J → Op (Priv AH AB ι m)) : Op (Glob J m AH AB ι) :=
  Matrix.of fun o i => match o, i with
  | .inl a, .inl b => if a = b then 1 else 0
  | .inr ⟨k, w, p⟩, .inr ⟨k', w', p'⟩ => if k = k' ∧ w.1 = w'.1 then Ωf k p p' else 0
  | _, _ => 0

/-- `S = (G_{J−1} ⋯ G_0) Q` (65), (101). -/
def Sgen (G : Op (Loc AH AB ι m)) (Ωf : Fin J → Op (Priv AH AB ι m)) : Op (Glob J m AH AB ι) :=
  ((List.finRange J).map (Gj G)).reverse.prod * Qmat Ωf

/-- `I_{R<j} ⊗ V : H_j → H_{j+1}`, extended by zero off `H_j`. -/
def stepMat (V : Matrix (Lab m × ι) ι ℂ) (j : Fin J) : Op (Pub J m ι) :=
  Matrix.of fun o i =>
    if (∀ r : Fin J, j ≤ r → i.1 r = 0) ∧ (∀ r : Fin J, r ≠ j → o.1 r = i.1 r)
    then V (o.1 j, o.2) i.2 else 0

/-- `ψ ↦ ψ_0 = |0⟩_{E_0} ⋯ |0⟩_{E_{J−1}} ⊗ ψ`, the embedding `H_S = H_0 ⊆ H_J`. -/
def embed0 : Matrix (Pub J m ι) ι ℂ := fun o y => if o.1 = 0 ∧ o.2 = y then 1 else 0

/-- The product isometries (25): `W_0 = I`, `W_{j+1} = (I_{R<j} ⊗ V_j) W_j`, as maps
`H_S → H_J` (with values in `H_j`). -/
def Wpart (Vf : Fin J → Matrix (Lab m × ι) ι ℂ) : ℕ → Matrix (Pub J m ι) ι ℂ
  | 0 => embed0
  | n + 1 => if h : n < J then stepMat (Vf ⟨n, h⟩) ⟨n, h⟩ * Wpart Vf n else Wpart Vf n

/-- The global catalyst (58), (61): `Γψ = ⊕_j x_j`, `x_j = (I_{R<j} ⊗ γ^{(j)}) W_j ψ`. -/
def Gam (γf : Fin J → Matrix (Priv AH AB ι m) ι ℂ) (Vf : Fin J → Matrix (Lab m × ι) ι ℂ) :
    Matrix (KIdx J m AH AB ι) ι ℂ :=
  fun o y => ∑ x : ι, γf o.1 o.2.2 x * Wpart Vf o.1 (o.2.1.1, x) y

/-! ### The time-independent construction (Sections 2-4) -/

/-- `W_J` (25) for the rational step `W_δ`. -/
def WJ (J : ℕ) (δ : ℝ) (H : Op ι) (L : Fin m → Op ι) : Matrix (Pub J m ι) ι ℂ :=
  Wpart (fun _ : Fin J => Wdel δ H L) J

/-- The transducer `S` of (65), with `G` from `κ, β` of (40) and `Ω = U_H ⊕ U_B ⊕ U_B†`. -/
def Strans (J : ℕ) (oH : AH) (oB : AB) (δ αH αB : ℝ) (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι)) :
    Op (Glob J m AH AB ι) :=
  Sgen (Gmat oH oB (kappa δ αH) (betaP δ αB)) (fun _ : Fin J => omega UH UB)

/-- The global catalyst `Γ` of (61). -/
def GammaT (J : ℕ) (oH : AH) (oB : AB) (δ αH αB : ℝ) (H : Op ι) (L : Fin m → Op ι)
    (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι)) : Matrix (KIdx J m AH AB ι) ι ℂ :=
  Gam (fun _ : Fin J => gammaMap oH oB δ αH αB H L UH UB) (fun _ : Fin J => Wdel δ H L)

/-! ### The time-dependent construction (101) -/

/-- `W_J` for the steps `V_j` built from `H(t_j)`, `B(t_j)` (Section 8). -/
def WJtd (δ : ℝ) (Hf : Fin J → Op ι) (Lf : Fin J → Fin m → Op ι) : Matrix (Pub J m ι) ι ℂ :=
  Wpart (fun j => Wdel δ (Hf j) (Lf j)) J

/-- The transducer (101): the same `G`, and `Ω_j = U_{H,j} ⊕ U_{B,j} ⊕ U_{B,j}†` on `K_j`. -/
def Stranstd (oH : AH) (oB : AB) (δ αH αB : ℝ) (UHf : Fin J → Op (AH × ι))
    (UBf : Fin J → Op (AB × Lab m × ι)) : Op (Glob J m AH AB ι) :=
  Sgen (Gmat oH oB (kappa δ αH) (betaP δ αB)) (fun j => omega (UHf j) (UBf j))

/-- The catalyst `Γ` of (101). -/
def GammaTtd (oH : AH) (oB : AB) (δ αH αB : ℝ) (Hf : Fin J → Op ι) (Lf : Fin J → Fin m → Op ι)
    (UHf : Fin J → Op (AH × ι)) (UBf : Fin J → Op (AB × Lab m × ι)) :
    Matrix (KIdx J m AH AB ι) ι ℂ :=
  Gam (fun j => gammaMap oH oB δ αH αB (Hf j) (Lf j) (UHf j) (UBf j))
    (fun j => Wdel δ (Hf j) (Lf j))

/-! ### Blocks (69) -/

/-- `S_00 : H_J → H_J`. -/
def blk00 {P K : Type} (S : Op (P ⊕ K)) : Matrix P P ℂ := S.toBlocks₁₁
/-- `S_01 : K → H_J`. -/
def blk01 {P K : Type} (S : Op (P ⊕ K)) : Matrix P K ℂ := S.toBlocks₁₂
/-- `S_10 : H_J → K`. -/
def blk10 {P K : Type} (S : Op (P ⊕ K)) : Matrix K P ℂ := S.toBlocks₂₁
/-- `S_11 : K → K`. -/
def blk11 {P K : Type} (S : Op (P ⊕ K)) : Matrix K K ℂ := S.toBlocks₂₂

end OptLindbladSim


