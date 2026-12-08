-- Prove2me | Definitions.hex_56.hex_3f.Def_AutLimits_Symplectic
-- name    : AutLimits_Symplectic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:14:01.369929+00:00
-- url     : https://prove2.me/theorems/563f4ef3-6c00-5a3e-89cf-5d3b17801e6c
-- title:
--   The binary symplectic space and the subgroups of $\mathrm{Sp}(2k,\mathbb F_2)$: $P$, $U$, $\mathrm{GL}$, $O_\pm$, $\Omega_\pm$, large subgroups, Clifford types
-- statement:
--   Vectors of $\mathbb F_2^{2m}$ are indexed by $\iota\oplus\iota$ in the $(x\,|\,z)$ order (Definition 21); $\Omega=\begin{psmallmatrix}0&I\\I&0\end{psmallmatrix}$ and $\langle v,w\rangle=v^\top\Omega w=x\cdot z'+z\cdot x'$ (Definition 5). $\mathrm{Sp}(2m,\mathbb F_2)$ is Mathlib's `Matrix.symplecticGroup ι (ZMod 2)`, whose condition $MJM^\top=J$ with $J=\begin{psmallmatrix}0&-1\\1&0\end{psmallmatrix}=\Omega$ over $\mathbb F_2$ is equivalent to $M^\top\Omega M=\Omega$ (Definition 14); it acts on column vectors. Symplectic complement $U^\perp$, totally isotropic and Lagrangian subspaces (Definitions 9, 11). $\mathrm{Stab}(U)=\{M:MU=U\}$; $P_x=\mathrm{Stab}(X)$, the Siegel parabolic $P(2k,\mathbb F_2)=P_z=\mathrm{Stab}(Z)=\{\begin{psmallmatrix}A&0\\SA&A^{-\top}\end{psmallmatrix}\}$ (Definition 17); the unipotent radicals $U_x$, $U(2k,\mathbb F_2)=U_z=\{\begin{psmallmatrix}I&0\\S&I\end{psmallmatrix}\}$, written as the pointwise fixers of $X$, resp. $Z$ (Definition 18); $\mathrm{GL}(k,\mathbb F_2)=\{\mathrm{diag}(A,A^{-\top})\}=P_x\cap P_z$. $H\preceq_R K$ iff $rHr^{-1}\le K$ for some $r\in R$; $H\sim_R K$ iff $rHr^{-1}=K$ (Table II). Reducible subgroups (Definition 15). $Q_+(x,z)=\sum x_iz_i$, $Q_-=x_1z_1+x_1+z_1+\sum_{i\ge2}x_iz_i$ (Definition 7), $O_\pm(2k,\mathbb F_2)$ their isometry groups inside $\mathrm{Sp}$ (Definition 19), $\Omega_\pm=[O_\pm,O_\pm]$ (Definition 20). Large subgroups: proper with $|K|^3\ge|G|$ (Definition 42). Blocks $M=\begin{psmallmatrix}A&C\\B&D\end{psmallmatrix}$; preserving-type ($A,D$ invertible), exchange-type ($B,C$ invertible), pure variants (Definition 33).
--
--   **Formalization Note.** The generic subgroups `preservingOn E β` (stabilize $E$ and preserve $\beta$ on it) and `invariant Q` are proved to be subgroups. For $k=0$, $Q_-$ is taken to be $Q_+=0$ (the paper leaves it undefined; every statement using $O_-$ has $k\ge3$).
-- source:
--   Koh, Majidy, Chakraborty, Gong, Tan, Yao, arXiv:2609.19250v1, Appendices A-E (pp. 21-104)

import Mathlib

set_option autoImplicit false

open Matrix Pointwise

/-!
# The binary symplectic space and the subgroups of `Sp(2k, F₂)`

Koh, Majidy, Chakraborty, Gong, Tan, Yao, *Achieving the limits of automorphism gates*,
arXiv:2609.19250v1, Appendix A (pp. 23-28): Definitions 5, 7, 9, 11, 14-20, 33, 42 and the
conjugacy relations `⪯_R`, `∼_R` of Table II (p. 21).

Conventions.
* A vector of `F₂^{2m}` is indexed by `ι ⊕ ι` (`ι` a finite index set, usually `Fin k` or the
  physical qubits): `v (inl i)` is the X bit and `v (inr i)` the Z bit of index `i`, the paper's
  `(x | z)` ordering (Definition 21). A `2m × 2m` matrix in block form `[[A, C], [B, D]]`
  (Definition 33) is `Matrix.fromBlocks A C B D`, with `A` the `inl × inl` block.
* `Sp ι` is Mathlib's `Matrix.symplecticGroup ι (ZMod 2)`, the matrices with
  `M * J * Mᵀ = J`, `J = fromBlocks 0 (-1) 1 0`. Over `F₂`, `-1 = 1`, so `J` is the paper's
  `Ω_k = [[0, I], [I, 0]]` and (`SymplecticGroup.mem_iff'`) the condition is the paper's
  `Mᵀ Ω M = Ω` (Definition 14, Eq. (A14)).
* Matrices act on column vectors (`M • v = M *ᵥ v`), as in Fact 11.
* Subgroups of `Sp(2k, F₂)` defined by "stabilizer of a subspace" are `MulAction.stabilizer` of the
  subspace as a set (pointwise action `g • U = {g v : v ∈ U}`), exactly Definitions 16-17.
-/

namespace AutLimits

/-- Binary symplectic vectors `F₂^{2m}` indexed by `ι ⊕ ι`: `v (inl i)` is the X bit and
`v (inr i)` the Z bit of index `i` ((x | z) ordering, Definition 21, p. 29). -/
abbrev BVec (ι : Type) := ι ⊕ ι → ZMod 2

/-- `2m × 2m` binary matrices on `F₂^{2m}` in `(x | z)` block order. -/
abbrev BMat (ι : Type) := Matrix (ι ⊕ ι) (ι ⊕ ι) (ZMod 2)

/-- The Gram matrix `Ω = [[0, I], [I, 0]]` of the standard symplectic form (Eq. (A5), p. 24). -/
def omegaMat (ι : Type) [DecidableEq ι] : BMat ι := Matrix.fromBlocks 0 1 1 0

/-- The standard symplectic form `⟨(x, z), (x', z')⟩ = x · z' + z · x'` on `F₂^{2m}`
(Definition 5, Eq. (A4), p. 24), as the bilinear form with Gram matrix `Ω`. -/
def sympForm (ι : Type) [Fintype ι] [DecidableEq ι] : LinearMap.BilinForm (ZMod 2) (BVec ι) :=
  Matrix.toBilin' (omegaMat ι)

/-- `⟨v, w⟩`, the standard symplectic form (Definition 5). -/
def symp {ι : Type} [Fintype ι] [DecidableEq ι] (v w : BVec ι) : ZMod 2 := sympForm ι v w

/-- The symplectic complement `U^⊥ = {v : ⟨u, v⟩ = 0 ∀ u ∈ U}` (Definition 9, Eq. (A11), p. 25). -/
def sympPerp {ι : Type} [Fintype ι] [DecidableEq ι] (U : Submodule (ZMod 2) (BVec ι)) :
    Submodule (ZMod 2) (BVec ι) :=
  (sympForm ι).orthogonal U

/-- A totally isotropic subspace: `⟨u, u'⟩ = 0` for all `u, u' ∈ U` (Definition 9, p. 25). -/
def IsTotallyIsotropic {ι : Type} [Fintype ι] [DecidableEq ι] (U : Submodule (ZMod 2) (BVec ι)) :
    Prop :=
  ∀ u ∈ U, ∀ v ∈ U, symp u v = 0

/-- A Lagrangian subspace: a maximal totally isotropic subspace (Definition 11, p. 25). -/
def IsLagrangian {ι : Type} [Fintype ι] [DecidableEq ι] (U : Submodule (ZMod 2) (BVec ι)) : Prop :=
  IsTotallyIsotropic U ∧ ∀ W : Submodule (ZMod 2) (BVec ι), U ≤ W → IsTotallyIsotropic W → W = U

/-- The binary symplectic group `Sp(2m, F₂)` on `F₂^{2m}` indexed by `ι ⊕ ι`
(Definition 14, p. 26); see the module docstring for the identification with Mathlib's
`Matrix.symplecticGroup`. `Sp (Fin k)` is the paper's `Sp(2k, F₂) ≅ PCl_k`. -/
abbrev Sp (ι : Type) [Fintype ι] [DecidableEq ι] := Matrix.symplecticGroup ι (ZMod 2)

/-- The underlying matrix of an element of `Sp`. -/
abbrev toBMat {ι : Type} [Fintype ι] [DecidableEq ι] (g : Sp ι) : BMat ι := g.1

/-- `Sp(2m, F₂)` acts on `F₂^{2m}` by left multiplication of column vectors (Fact 11). -/
instance instSpAction (ι : Type) [Fintype ι] [DecidableEq ι] : MulAction (Sp ι) (BVec ι) where
  smul g v := toBMat g *ᵥ v
  one_smul v := by
    show ((1 : Sp ι) : BMat ι) *ᵥ v = v
    simp
  mul_smul g h v := by
    show ((g * h : Sp ι) : BMat ι) *ᵥ v = _ *ᵥ (_ *ᵥ v)
    simp [Matrix.mulVec_mulVec]

/-- The general linear group `GL(k, F₂)` (matrices over `F₂` indexed by `Fin k`). -/
abbrev GLk (k : ℕ) := Matrix.GeneralLinearGroup (Fin k) (ZMod 2)

/-- `GL(k, F₂)` acts on `F₂^k` by left multiplication of column vectors. -/
instance instGLAction (k : ℕ) : MulAction (GLk k) (Fin k → ZMod 2) where
  smul g v := (g : Matrix (Fin k) (Fin k) (ZMod 2)) *ᵥ v
  one_smul v := by
    show ((1 : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2)) *ᵥ v = v
    simp
  mul_smul g h v := by
    show ((g * h : GLk k) : Matrix (Fin k) (Fin k) (ZMod 2)) *ᵥ v = _ *ᵥ (_ *ᵥ v)
    simp [Matrix.mulVec_mulVec]

/-- The subgroup of a group `G` acting on `V` whose elements stabilize the set `E`
(`g • E = E`) and preserve the form `β` on `E` (`β (g v) (g w) = β v w` for `v, w ∈ E`). With
`E = univ` this is the isometry group `Isom(V, β)` of Definition 37 (p. 46). -/
def preservingOn {G V F : Type} [Group G] [MulAction G V] (E : Set V) (β : V → V → F) :
    Subgroup G where
  carrier := {g | g • E = E ∧ ∀ v ∈ E, ∀ w ∈ E, β (g • v) (g • w) = β v w}
  one_mem' := by simp
  mul_mem' := by
    rintro a b ⟨ha1, ha2⟩ ⟨hb1, hb2⟩
    refine ⟨by rw [mul_smul, hb1, ha1], fun v hv w hw => ?_⟩
    have hv' : b • v ∈ E := hb1 ▸ Set.smul_mem_smul_set hv
    have hw' : b • w ∈ E := hb1 ▸ Set.smul_mem_smul_set hw
    rw [mul_smul, mul_smul, ha2 _ hv' _ hw', hb2 v hv w hw]
  inv_mem' := by
    rintro a ⟨ha1, ha2⟩
    have hE : a⁻¹ • E = E := by
      conv_lhs => rw [← ha1]
      rw [inv_smul_smul]
    refine ⟨hE, fun v hv w hw => ?_⟩
    have hv' : a⁻¹ • v ∈ E := hE ▸ Set.smul_mem_smul_set hv
    have hw' : a⁻¹ • w ∈ E := hE ▸ Set.smul_mem_smul_set hw
    have := ha2 _ hv' _ hw'
    rw [smul_inv_smul, smul_inv_smul] at this
    exact this.symm

/-- The subgroup of elements `g` with `Q (g v) = Q v` for all `v` (e.g. the isometry group of a
quadratic form, Definition 19). -/
def invariant {G V F : Type} [Group G] [MulAction G V] (Q : V → F) : Subgroup G where
  carrier := {g | ∀ v, Q (g • v) = Q v}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb v
    rw [mul_smul, ha, hb]
  inv_mem' := by
    intro a ha v
    have := ha (a⁻¹ • v)
    rw [smul_inv_smul] at this
    exact this.symm

/-- `Stab_{Sp}(U) = {M ∈ Sp : M U = U}` (Eq. (A16), p. 26). -/
def stabSp {ι : Type} [Fintype ι] [DecidableEq ι] (U : Set (BVec ι)) : Subgroup (Sp ι) :=
  MulAction.stabilizer (Sp ι) U

/-- The X Lagrangian `X = F₂^k ⊕ {0}` (vectors with zero Z part) (Definition 17, p. 26). -/
def Xlag (ι : Type) : Set (BVec ι) := {v | ∀ i, v (Sum.inr i) = 0}

/-- The Z Lagrangian `Z = {0} ⊕ F₂^k` (vectors with zero X part) (Definition 17, p. 26). -/
def Zlag (ι : Type) : Set (BVec ι) := {v | ∀ i, v (Sum.inl i) = 0}

/-- `P_x(2k, F₂) := Stab_{Sp(2k,F₂)}(X) = {[[A, AS], [0, A⁻ᵀ]]}` (Eq. (A17a), p. 26). -/
def Px (ι : Type) [Fintype ι] [DecidableEq ι] : Subgroup (Sp ι) := stabSp (Xlag ι)

/-- The Siegel parabolic `P(2k, F₂) := P_z(2k, F₂) := Stab_{Sp(2k,F₂)}(Z)
= {[[A, 0], [SA, A⁻ᵀ]] : A ∈ GL(k, F₂), S = Sᵀ} ≅ ⟨S_k, CX_k⟩` (Eq. (A17b) and Fact 8,
p. 26). -/
def P (ι : Type) [Fintype ι] [DecidableEq ι] : Subgroup (Sp ι) := stabSp (Zlag ι)

/-- The unipotent radical `U_x(2k, F₂) = {[[I, S], [0, I]] : S = Sᵀ}` (Definition 18, p. 27),
written as the pointwise fixer of the X Lagrangian: an element of `Sp` fixes every `(x | 0)` iff
its block form is `[[I, S], [0, I]]`. -/
def Ux (ι : Type) [Fintype ι] [DecidableEq ι] : Subgroup (Sp ι) := fixingSubgroup (Sp ι) (Xlag ι)

/-- The unipotent radical `U(2k, F₂) := U_z(2k, F₂) = {[[I, 0], [S, I]] : S = Sᵀ}
≅ ⟨S_k, CZ_k⟩ ≅ C₂^{k(k+1)/2}` (Definition 18, p. 27), written as the pointwise fixer of the
Z Lagrangian: an element of `Sp` fixes every `(0 | z)` iff its block form is `[[I, 0], [S, I]]`
(the kernel of `P(2k, F₂) → GL(k, F₂)`, Eq. (A18b)). -/
def U (ι : Type) [Fintype ι] [DecidableEq ι] : Subgroup (Sp ι) := fixingSubgroup (Sp ι) (Zlag ι)

/-- `GL(k, F₂)` inside `Sp(2k, F₂)` as the pure preserving-type matrices
`{diag(A, A⁻ᵀ) : A ∈ GL(k, F₂)}` (Proposition 4 (2), p. 36; Table II), written as the joint
stabilizer of the X and Z Lagrangians. -/
def GLemb (ι : Type) [Fintype ι] [DecidableEq ι] : Subgroup (Sp ι) := Px ι ⊓ P ι

/-- `H ⪯_R K`: `H` is `R`-conjugate to a subgroup of `K`, i.e. `r H r⁻¹ ≤ K` for some `r ∈ R`
(Table II, p. 21). `K ⪰_R H` is `ConjLE R H K`. -/
def ConjLE {G : Type} [Group G] (R H K : Subgroup G) : Prop :=
  ∃ r ∈ R, MulAut.conj r • H ≤ K

/-- `H ∼_R K`: `r H r⁻¹ = K` for some `r ∈ R` (Table II, p. 21). -/
def ConjEq {G : Type} [Group G] (R H K : Subgroup G) : Prop :=
  ∃ r ∈ R, MulAut.conj r • H = K

/-- A subgroup `G ≤ Sp(2k, F₂)` is reducible if it preserves a nonzero proper subspace of
`F₂^{2k}` (Definition 15, p. 26); otherwise it is irreducible. -/
def IsReducible {ι : Type} [Fintype ι] [DecidableEq ι] (G : Subgroup (Sp ι)) : Prop :=
  ∃ W : Submodule (ZMod 2) (BVec ι), W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∀ g ∈ G, g • (W : Set (BVec ι)) = W

/-- The standard quadratic form of plus type `Q₊(x, z) = Σᵢ xᵢ zᵢ` (Eq. (A8), p. 24). -/
def Qplus {ι : Type} [Fintype ι] (v : BVec ι) : ZMod 2 :=
  ∑ i, v (Sum.inl i) * v (Sum.inr i)

/-- The standard quadratic form of minus type `Q₋(x, z) = x₁z₁ + x₁ + z₁ + Σ_{i ≥ 2} xᵢ zᵢ`
(Eq. (A8), p. 24) on `F₂^{2k}` indexed by `Fin k`; the first coordinate is `0 : Fin k`. For
`k = 0` (where the paper leaves `Q₋` undefined) this is `Q₊ = 0`; every statement using `Q₋`
assumes `k ≥ 1`. -/
def Qminus {k : ℕ} (v : BVec (Fin k)) : ZMod 2 :=
  Qplus v + if h : 0 < k then v (Sum.inl ⟨0, h⟩) + v (Sum.inr ⟨0, h⟩) else 0

/-- `O₊(2k, F₂) = {M : Q₊(M v) = Q₊(v) ∀ v}` (Definition 19, Eq. (A19), p. 27). The paper
defines it inside `GL(2k, F₂)` and notes `O₊ ≤ Sp(2k, F₂)`; here it is taken inside `Sp`. -/
def Oplus (k : ℕ) : Subgroup (Sp (Fin k)) := invariant (G := Sp (Fin k)) (Qplus (ι := Fin k))

/-- `O₋(2k, F₂) = {M : Q₋(M v) = Q₋(v) ∀ v}` (Definition 19, p. 27), inside `Sp(2k, F₂)`. -/
def Ominus (k : ℕ) : Subgroup (Sp (Fin k)) := invariant (G := Sp (Fin k)) (Qminus (k := k))

/-- The orthogonal core `Ω₊(2k, F₂) := [O₊(2k, F₂), O₊(2k, F₂)]`, the derived subgroup
(Definition 20, p. 27). -/
def OmegaPlus (k : ℕ) : Subgroup (Sp (Fin k)) := ⁅Oplus k, Oplus k⁆

/-- The orthogonal core `Ω₋(2k, F₂) := [O₋(2k, F₂), O₋(2k, F₂)]` (Definition 20, p. 27). -/
def OmegaMinus (k : ℕ) : Subgroup (Sp (Fin k)) := ⁅Ominus k, Ominus k⁆

/-- A proper subgroup `K < G` is large iff `|K|³ ≥ |G|` (Definition 42, p. 63). -/
def IsLarge {G : Type} [Group G] (K : Subgroup G) : Prop :=
  K ≠ ⊤ ∧ Nat.card G ≤ Nat.card K ^ 3

/-- The blocks of `M = [[A, C], [B, D]]` (Eq. (B1), p. 36): `blkA M = A`. -/
def blkA {ι : Type} (M : BMat ι) : Matrix ι ι (ZMod 2) := M.toBlocks₁₁
/-- The block `C` (upper right) of `M = [[A, C], [B, D]]`. -/
def blkC {ι : Type} (M : BMat ι) : Matrix ι ι (ZMod 2) := M.toBlocks₁₂
/-- The block `B` (lower left) of `M = [[A, C], [B, D]]`. -/
def blkB {ι : Type} (M : BMat ι) : Matrix ι ι (ZMod 2) := M.toBlocks₂₁
/-- The block `D` (lower right) of `M = [[A, C], [B, D]]`. -/
def blkD {ι : Type} (M : BMat ι) : Matrix ι ι (ZMod 2) := M.toBlocks₂₂

/-- Preserving-type: `A, D ∈ GL(k, F₂)` (Definition 33, p. 36). -/
def IsPreservingType {ι : Type} [Fintype ι] [DecidableEq ι] (M : BMat ι) : Prop :=
  IsUnit (blkA M).det ∧ IsUnit (blkD M).det

/-- Pure preserving-type: preserving-type with `B = C = 0` (Definition 33, p. 36). -/
def IsPurePreservingType {ι : Type} [Fintype ι] [DecidableEq ι] (M : BMat ι) : Prop :=
  IsPreservingType M ∧ blkB M = 0 ∧ blkC M = 0

/-- Exchange-type: `B, C ∈ GL(k, F₂)` (Definition 33, p. 36). -/
def IsExchangeType {ι : Type} [Fintype ι] [DecidableEq ι] (M : BMat ι) : Prop :=
  IsUnit (blkB M).det ∧ IsUnit (blkC M).det

/-- Pure exchange-type: exchange-type with `A = D = 0` (Definition 33, p. 36). -/
def IsPureExchangeType {ι : Type} [Fintype ι] [DecidableEq ι] (M : BMat ι) : Prop :=
  IsExchangeType M ∧ blkA M = 0 ∧ blkD M = 0

end AutLimits


