-- Prove2me | Definitions.hex_2f.hex_07.Def_QAdvOpNorm_Oracle
-- name    : QAdvOpNorm_Oracle
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:14.202508+00:00
-- url     : https://prove2.me/theorems/2f071ae1-6f2c-5754-8161-287f811fbd50
-- title:
--   Oracle spaces, phase-oracle circuits, the function and permutation database hierarchies, one-point reprogramming and the salted hierarchy
-- statement:
--   - **Oracle space**: a finite nonempty oracle set $F$ (uniform), query inputs $X$, responses in $\mathbb Z_m$, $H\mapsto H(x)$. QROM: $F=\{H:[N]\to[M]\}$, $m=M$; QRPM: $F=S_N$, $m=N$ (forward queries). The phase query is $|H\rangle|x\rangle|u\rangle\mapsto\omega_m^{uH(x)}|H\rangle|x\rangle|u\rangle$; on a general register the query $(x,u)$ is read off the basis state by a label map. An oracle circuit is $U_t O U_{t-1}\cdots O U_0$ with oracle-independent $U_i$.
--   - **Function hierarchy** (§2.1): Fourier states $|\phi_D\rangle=M^{-N/2}\sum_H\omega_M^{\langle D,H\rangle}|H\rangle$, $|D|$ = number of nonzero coordinates, $L_P=\mathrm{span}\{|\phi_D\rangle:|D|\le P\}$.
--   - **Permutation hierarchy** (§2.2): partial injective assignments $\alpha$, $|v_\alpha\rangle=((N-|\alpha|)!)^{-1/2}\sum_{\alpha\subseteq H}|H\rangle$, $L^{perm}_P=\mathrm{span}\{|v_\alpha\rangle:|\alpha|\le P\}$.
--   - For either model: $D_0=L_0$, $D_j=L_j\cap L_{j-1}^\perp$, the projections $\Pi_{\le P}$, $\Pi_{=j}$ and $\Lambda=\sum_j j\Pi_{=j}$.
--   - **Reprogramming** $H_{x\to h}$ and circuits with standard queries $|x\rangle|u\rangle\mapsto|x\rangle|u+H(x)\rangle$ (§2.3).
--   - **Salting** (§4.1): $F^K$ with queries $(s,x)\mapsto H_s(x)$; $L^{(K)}_P=\bigoplus_{j_1+\dots+j_K\le P}D_{j_1}\otimes\dots\otimes D_{j_K}$ (as the span of product vectors), $\Pi^{(K)}_{\le P}$, $\Lambda_s$, $\Pi_{s,=j}$.
--
--   **Formalization Note** $\Lambda$ is written $\sum_{j=0}^{N}j\Pi_{=j}$: the $j=0$ term vanishes and $\Pi^{perm}_{=N}=0$ since $L^{perm}_{N-1}$ is the whole space. $L^{(K)}_P$ is the span of the product vectors with factors in $D_{j_s}$, $\sum_s j_s\le P$; the summands are mutually orthogonal, so this is the printed direct sum.
-- source:
--   Hhan, Jo, Liu, arXiv:2609.37467v1, §2.1–2.3, pp. 9–13; §4.1, p. 20

import Mathlib
import Definitions.hex_da.hex_49.Def_QAdvOpNorm_Basic

set_option autoImplicit false

open Matrix WithLp

/-!
Oracle spaces, phase-oracle queries, the function database hierarchy (§2.1, pp. 9–11), the
permutation database hierarchy (§2.2, pp. 11–12), one-point reprogramming (§2.3, p. 13) and the
salted database hierarchy (§4.1, p. 20) of Hhan, Jo, Liu, *An Operator-Norm Approach to Security
with Quantum Advice*, arXiv:2609.37467v1.
-/

namespace QAdvOpNorm

/-- An oracle space (§2, §3.1, pp. 9–13): a finite nonempty set `F` of oracles (sampled
uniformly), a finite query-input set `X`, responses in `Z_m = Fin m`, and the evaluation
`H ↦ H(x)`. `q0` is a fixed query-register basis state (the `|0⟩` of a query register).

The phase-oracle query is `|H⟩|x⟩|u⟩ ↦ ω_m^{u H(x)} |H⟩|x⟩|u⟩` (p. 10). -/
structure OracleSpace where
  /-- Query inputs. -/
  X : Type
  [instFX : Fintype X]
  [instDX : DecidableEq X]
  /-- The response modulus `m` (responses in `Z_m`). -/
  m : ℕ
  /-- The oracle space. -/
  F : Type
  [instFF : Fintype F]
  [instDF : DecidableEq F]
  [instNF : Nonempty F]
  /-- `eval H x = H(x) ∈ Z_m`. -/
  eval : F → X → Fin m
  /-- A fixed basis state of the query register `X ⊗ Z_m`. -/
  q0 : X × Fin m

attribute [instance] OracleSpace.instFX OracleSpace.instDX OracleSpace.instFF
  OracleSpace.instDF OracleSpace.instNF

namespace OracleSpace

variable (Ω : OracleSpace)

/-- The phase `ω_m^{u H(x)}` of the query `(x, u)` to the oracle `H`. -/
noncomputable def phase (H : Ω.F) (xu : Ω.X × Fin Ω.m) : ℂ :=
  omega Ω.m ((xu.2 : ℕ) * (Ω.eval H xu.1 : ℕ))

/-- One phase-oracle query to a fixed oracle `H` on a register `Z` whose query registers are read
off by the label map `q : Z → X × Z_m` (basis state `z` holds the query `(x, u) = q z`):
`|z⟩ ↦ ω_m^{u H(x)} |z⟩`. With `Z = (X × Z_m) × R'` and `q` the projection this is exactly the
paper's phase oracle on the query registers, identity on `R'`. -/
noncomputable def phaseOp {Z : Type} [DecidableEq Z] (q : Z → Ω.X × Fin Ω.m) (H : Ω.F) : Matrix Z Z ℂ :=
  Matrix.diagonal fun z => Ω.phase H (q z)

/-- The purified phase-oracle query `O` on `O ⊗ R` (p. 10):
`|H⟩_O |z⟩_R ↦ ω_m^{u H(x)} |H⟩ |z⟩`, `(x, u) = q z`. -/
noncomputable def purPhaseOp {R : Type} [DecidableEq R] (q : R → Ω.X × Fin Ω.m) : Matrix (Ω.F × R) (Ω.F × R) ℂ :=
  Matrix.diagonal fun p => Ω.phase p.1 (q p.2)

end OracleSpace

/-- An oracle circuit on register `Z` making exactly `t` phase-oracle queries:
`U_t · O_{q_{t−1}} · U_{t−1} ⋯ U_1 · O_{q_0} · U_0`, with oracle-independent matrices `U_0, …, U_t`
and query label maps `q_0, …, q_{t−1}` (entries beyond `t` are unused). Since a query with
response label `u = 0` is the identity, "at most `t` queries" is covered. -/
structure QCirc (Ω : OracleSpace) (Z : Type) (t : ℕ) where
  /-- The oracle-independent operations `U_0, …, U_t`. -/
  U : ℕ → Matrix Z Z ℂ
  /-- The query label maps `q_0, …, q_{t−1}`. -/
  q : ℕ → Z → Ω.X × Fin Ω.m

namespace QCirc

variable {Ω : OracleSpace} {Z : Type} [Fintype Z] [DecidableEq Z] {t : ℕ}

/-- `U_k · O_{q_{k−1}} · U_{k−1} ⋯ O_{q_0} · U_0` for the oracle `H`. -/
noncomputable def runTo (c : QCirc Ω Z t) (H : Ω.F) : ℕ → Matrix Z Z ℂ
  | 0 => c.U 0
  | k + 1 => c.U (k + 1) * Ω.phaseOp (c.q k) H * runTo c H k

/-- The circuit's unitary for the oracle `H`. -/
noncomputable def run (c : QCirc Ω Z t) (H : Ω.F) : Matrix Z Z ℂ :=
  c.runTo H t

/-- Well-formedness: `U_0, …, U_t` are unitary. -/
def WF (c : QCirc Ω Z t) : Prop :=
  ∀ i, i ≤ t → IsUnitaryMat (c.U i)

end QCirc

/-! ### The two oracle models -/

/-- The QROM oracle space (§2.1, p. 9): `F = {H : [N] → [M]}`, `[M] = Z_M`, `X = [N]`. -/
def qromSpace (N M : ℕ) (hN : 0 < N) (hM : 0 < M) : OracleSpace where
  X := Fin N
  m := M
  F := Fin N → Fin M
  instNF := ⟨fun _ => ⟨0, hM⟩⟩
  eval := fun H x => H x
  q0 := (⟨0, hN⟩, ⟨0, hM⟩)

/-- The QRPM oracle space (§2.2, p. 11): `F = S_N`, forward queries `x ↦ H(x)` with responses
added modulo `N`. -/
def qrpmSpace (N : ℕ) (hN : 0 < N) : OracleSpace where
  X := Fin N
  m := N
  F := Equiv.Perm (Fin N)
  eval := fun H x => H x
  q0 := (⟨0, hN⟩, ⟨0, hN⟩)

/-! ### Function database hierarchy (§2.1, pp. 10–11) -/

/-- The database size `|D|`: the number of nonzero coordinates of `D ∈ Z_M^N`. -/
def dbSize {N M : ℕ} (D : Fin N → Fin M) : ℕ :=
  (Finset.univ.filter fun x => (D x : ℕ) ≠ 0).card

/-- The Fourier state `|φ_D⟩ = M^{−N/2} Σ_H ω_M^{⟨D,H⟩} |H⟩`, `⟨D, H⟩ = Σ_x D(x) H(x) mod M`. -/
noncomputable def fourierState (N M : ℕ) (D : Fin N → Fin M) :
    EuclideanSpace ℂ (Fin N → Fin M) :=
  toLp 2 fun H => ((Real.sqrt ((M : ℝ) ^ N))⁻¹ : ℂ) *
    omega M (∑ x, (D x : ℕ) * (H x : ℕ))

/-- `L_P = span{|φ_D⟩ : |D| ≤ P}` (p. 10). -/
noncomputable def funL (N M P : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Fin N → Fin M)) :=
  Submodule.span ℂ (Set.range fun D : {D : Fin N → Fin M // dbSize D ≤ P} => fourierState N M D.1)

/-! ### Permutation database hierarchy (§2.2, pp. 11–12) -/

/-- A partial permutation assignment (database) `α : D → [N]`, `D ⊆ [N]`, injective, encoded as
`α : [N] → Option [N]` (`none` off the domain). -/
def IsPartialPerm {N : ℕ} (α : Fin N → Option (Fin N)) : Prop :=
  ∀ x y z, α x = some z → α y = some z → x = y

/-- The size `|α| = |dom α|`. -/
def ppSize {N : ℕ} (α : Fin N → Option (Fin N)) : ℕ :=
  (Finset.univ.filter fun x => (α x).isSome).card

/-- `α ⊆ H`: `H(x) = α(x)` for every `x ∈ dom α`. -/
def ppConsistent {N : ℕ} (α : Fin N → Option (Fin N)) (H : Equiv.Perm (Fin N)) : Prop :=
  ∀ x z, α x = some z → H x = z

/-- The partial assignment state `|v_α⟩ = ((N − |α|)!)^{−1/2} Σ_{α ⊆ H ∈ S_N} |H⟩` (p. 11). -/
noncomputable def vState (N : ℕ) (α : Fin N → Option (Fin N)) :
    EuclideanSpace ℂ (Equiv.Perm (Fin N)) := by
  classical
  exact toLp 2 fun H => if ppConsistent α H then
    ((Real.sqrt ((Nat.factorial (N - ppSize α) : ℕ) : ℝ))⁻¹ : ℂ) else 0

/-- `L^perm_P = span{|v_α⟩ : |α| ≤ P}` (p. 12). -/
noncomputable def permL (N P : ℕ) : Submodule ℂ (EuclideanSpace ℂ (Equiv.Perm (Fin N))) :=
  Submodule.span ℂ (Set.range fun α : {α : Fin N → Option (Fin N) //
    IsPartialPerm α ∧ ppSize α ≤ P} => vState N α.1)

/-! ### Base models with their hierarchies -/

/-- The two oracle models of the paper (§3.1, p. 13): the QROM with `H : [N] → [M]` and the QRPM
with `H ∈ S_N`, `N, M ≥ 1`. -/
inductive BaseModel
  | qrom (N M : ℕ) (hN : 0 < N) (hM : 0 < M)
  | qrpm (N : ℕ) (hN : 0 < N)

namespace BaseModel

/-- The oracle space of the model. -/
def space : BaseModel → OracleSpace
  | qrom N M hN hM => qromSpace N M hN hM
  | qrpm N hN => qrpmSpace N hN

/-- The domain size `N`. -/
def dom : BaseModel → ℕ
  | qrom N _ _ _ => N
  | qrpm N _ => N

/-- The database hierarchy `L_P` of the model: `L_P` (functions, §2.1) or `L^perm_P`
(permutations, §2.2). -/
noncomputable def L : (Ω : BaseModel) → ℕ → Submodule ℂ (EuclideanSpace ℂ Ω.space.F)
  | qrom N M _ _, P => funL N M P
  | qrpm N _, P => permL N P

/-- The exact-size space `D_0 = L_0`, `D_j = L_j ∩ L_{j−1}^⊥` (pp. 10, 12). -/
noncomputable def Dexact (Ω : BaseModel) (j : ℕ) : Submodule ℂ (EuclideanSpace ℂ Ω.space.F) :=
  if j = 0 then Ω.L 0 else Ω.L j ⊓ (Ω.L (j - 1))ᗮ

/-- `Π_{≤P}`, the orthogonal projection onto `L_P`. -/
noncomputable def projLe (Ω : BaseModel) (P : ℕ) : Matrix Ω.space.F Ω.space.F ℂ :=
  projMat (Ω.L P)

/-- `Π_{=j}`, the orthogonal projection onto `D_j`. -/
noncomputable def projEq (Ω : BaseModel) (j : ℕ) : Matrix Ω.space.F Ω.space.F ℂ :=
  projMat (Ω.Dexact j)

/-- The database-size observable `Λ = Σ_{j=1}^{N} j Π_{=j}` (p. 11) and
`Λ^perm = Σ_{j=1}^{N−1} j Π^perm_{=j}` (p. 12), written as `Σ_{j=0}^{N} j Π_{=j}` (the `j = 0`
term vanishes, and `Π^perm_{=N} = 0` because `L^perm_{N−1}` is the whole space). -/
noncomputable def Lam (Ω : BaseModel) : Matrix Ω.space.F Ω.space.F ℂ :=
  ∑ j ∈ Finset.range (Ω.dom + 1), (j : ℂ) • Ω.projEq j

end BaseModel

/-! ### One-point reprogramming (§2.3, p. 13) -/

/-- `H_{x→h}(w) = h` if `w = x`, `H(w)` otherwise. -/
def reprogram {N M : ℕ} (H : Fin N → Fin M) (x : Fin N) (h : Fin M) : Fin N → Fin M :=
  Function.update H x h

/-- The standard oracle `|x⟩|u⟩|w⟩ ↦ |x⟩|u + G(x)⟩|w⟩` (addition modulo `M`) on
`(X ⊗ Z_M) ⊗ W` (p. 9; §A.1, p. 31). -/
def stdOracle {N M : ℕ} (W : Type) [DecidableEq W] (G : Fin N → Fin M) :
    Matrix ((Fin N × Fin M) × W) ((Fin N × Fin M) × W) ℂ :=
  fun r c => if r.1.1 = c.1.1 ∧ r.2 = c.2 ∧ r.1.2 = c.1.2 + G c.1.1 then 1 else 0

/-- A quantum circuit making `t` standard-oracle queries (§2.3, p. 13): a fixed (oracle-independent)
initial state `init` on `(X ⊗ Z_M) ⊗ W`, fixed inter-query unitaries `U_0, …, U_t`, and a fixed
accepting projector `Pacc`. -/
structure StdCirc (N M : ℕ) (W : Type) (t : ℕ) where
  /-- Initial state. -/
  init : (Fin N × Fin M) × W → ℂ
  /-- Inter-query operations `U_0, …, U_t`. -/
  U : ℕ → Matrix ((Fin N × Fin M) × W) ((Fin N × Fin M) × W) ℂ
  /-- The accepting projector of the final measurement. -/
  Pacc : Matrix ((Fin N × Fin M) × W) ((Fin N × Fin M) × W) ℂ

namespace StdCirc

variable {N M : ℕ} {W : Type} [Fintype W] [DecidableEq W] {t : ℕ}

/-- Well-formedness: a unit initial state, unitary `U_0, …, U_t`, an orthogonal projector. -/
def WF (c : StdCirc N M W t) : Prop :=
  IsUnitVec c.init ∧ (∀ i, i ≤ t → IsUnitaryMat (c.U i)) ∧ c.Pacc.IsHermitian ∧
    c.Pacc * c.Pacc = c.Pacc

/-- `U_k O_G U_{k−1} ⋯ O_G U_0`. -/
def runTo (c : StdCirc N M W t) (G : Fin N → Fin M) :
    ℕ → Matrix ((Fin N × Fin M) × W) ((Fin N × Fin M) × W) ℂ
  | 0 => c.U 0
  | k + 1 => c.U (k + 1) * stdOracle W G * runTo c G k

/-- The acceptance probability `‖Π U_t O_G ⋯ O_G U_0 |init⟩‖²` with oracle `G`. -/
noncomputable def accProb (c : StdCirc N M W t) (G : Fin N → Fin M) : ℝ :=
  normSq (c.Pacc *ᵥ (c.runTo G t *ᵥ c.init))

end StdCirc

/-! ### Salting (Definition 4.1 and §4.1, pp. 19–20) -/

/-- The salted oracle space: `K` independent oracles `H = (H_1, …, H_K) ∈ F^K`, queried at
`(s, x)` with response `H_s(x)` (pp. 19–20). -/
def saltSpace (Ω : OracleSpace) (K : ℕ) (hK : 0 < K) : OracleSpace where
  X := Fin K × Ω.X
  m := Ω.m
  F := Fin K → Ω.F
  eval := fun H sx => Ω.eval (H sx.1) sx.2
  q0 := ((⟨0, hK⟩, Ω.q0.1), Ω.q0.2)

/-- The product vector `v_1 ⊗ ⋯ ⊗ v_K` on `O_1 ⊗ ⋯ ⊗ O_K`. -/
noncomputable def prodVec {F : Type} [Fintype F] {K : ℕ} (v : Fin K → EuclideanSpace ℂ F) :
    EuclideanSpace ℂ (Fin K → F) :=
  toLp 2 fun H => ∏ s, ofLp (v s) (H s)

/-- The salted database hierarchy `L^(K)_P = ⊕_{j_1+⋯+j_K ≤ P} D_{j_1} ⊗ ⋯ ⊗ D_{j_K}` (p. 20),
written as the span of the product vectors with factors in `D_{j_s}` (the summands are mutually
orthogonal, so the span is their direct sum). -/
noncomputable def saltedL (Ω : BaseModel) (K P : ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin K → Ω.space.F)) :=
  Submodule.span ℂ {w | ∃ (j : Fin K → ℕ) (v : Fin K → EuclideanSpace ℂ Ω.space.F),
    ∑ s, j s ≤ P ∧ (∀ s, v s ∈ Ω.Dexact (j s)) ∧ w = prodVec v}

/-- `Π^(K)_{≤P} = Proj_{L^(K)_P}` (p. 20). -/
noncomputable def saltedProjLe (Ω : BaseModel) (K P : ℕ) :
    Matrix (Fin K → Ω.space.F) (Fin K → Ω.space.F) ℂ :=
  projMat (saltedL Ω K P)

/-- An operator `X` on one oracle register `O_s` of `O_1 ⊗ ⋯ ⊗ O_K`, identity on the others:
`I_{O_1} ⊗ ⋯ ⊗ X ⊗ ⋯ ⊗ I_{O_K}`. -/
def localOp {F : Type} [DecidableEq F] {K : ℕ} (X : Matrix F F ℂ) (s : Fin K) :
    Matrix (Fin K → F) (Fin K → F) ℂ :=
  fun H H' => if ∀ t, t ≠ s → H t = H' t then X (H s) (H' s) else 0

/-- The local database-size observable `Λ_s = I ⊗ ⋯ ⊗ Λ ⊗ ⋯ ⊗ I` (`Λ` on `O_s`, p. 20). -/
noncomputable def saltLam (Ω : BaseModel) (K : ℕ) (s : Fin K) :
    Matrix (Fin K → Ω.space.F) (Fin K → Ω.space.F) ℂ :=
  localOp Ω.Lam s

/-- `Π_{s,=j} = I ⊗ ⋯ ⊗ Π_{=j} ⊗ ⋯ ⊗ I` (`Π_{=j}` on `O_s`, p. 20). -/
noncomputable def saltProjEq (Ω : BaseModel) (K : ℕ) (s : Fin K) (j : ℕ) :
    Matrix (Fin K → Ω.space.F) (Fin K → Ω.space.F) ℂ :=
  localOp (Ω.projEq j) s

end QAdvOpNorm


