-- Prove2me | Definitions.hex_46.hex_9e.Def_WeldedTreeHard_Paths
-- name    : WeldedTreeHard_Paths
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:37:28.671647+00:00
-- url     : https://prove2.me/theorems/469ec3ec-ccae-50de-9a8b-a59af464fc9c
-- title:
--   Candidate paths, recorded paths, R and Π_R, Algorithm 3.8 (p_wt), p_cpWT and the verification projectors (30)-(31)
-- statement:
--   At $l=n/2$:
--   - A candidate path $x_{path}=(l_0,\alpha_1,l_1,\dots,\alpha_m,l_m)$ (list of steps $(\alpha_i,l_i)$, $l_0=0$ implicit): $m\ge1$, labels in $[0,M]$, pairwise distinct.
--   - $x_{path}\in I$: $L(r(T_2))=l_m$ and $L(sF(l_{i-1},\alpha_i,L,C))=l_i$ for all $i$; $R=\{I:\exists x_{path}\in I\}$; $I\cap R\ne\emptyset$ (some $I'\preceq I$ lies in $R$); $\Pi_R$; $R_{vis}$.
--   - Algorithm 3.8: $\sigma\sim D_{prod}$, run $A$ with $O^{(wt)}_\sigma$, read $x_{path}$ off the measured outcome (output map), accept iff $F^{(wt)}_\sigma(l_{i-1},\alpha_i)=l_i$ for all $i$, $l_m=\sigma_{label}(r(T_2))$ and $x_{path}\in R_{vis}$; `pWt38` is its success probability. `pCpWT` $=\|\Pi_R|\psi^{(cpWT)}_{A,q}\rangle\|^2$ (Algorithm 3.9).
--   - $\Pi_{(l,\alpha,l')}$, $\Pi^{cpWT}_{(x_{path})}=\prod_j\Pi_{(l_{j-1},\alpha_j,l_j)}$, $\Pi^{wt}_{(x_{path})}=\prod_{j=m}^1pCWT_{l_{j-1},\alpha_j}\Pi_{(l_{j-1},\alpha_j,l_j)}pCWT^\dagger_{l_{j-1},\alpha_j}$ ($pCWT=pC^{inv}_{lab}pC_{edg}pC^{for}_{lab}$ at a fixed query), and the joint operators $\sum_{x_{path}}\Pi_{(x_{path})}\otimes|x_{path}\rangle\langle x_{path}|_A$ for a path subregister read by an output map.
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Section 3.2.1, pp. 18-20

import Mathlib
import Definitions.hex_66.hex_ea.Def_WeldedTreeHard_Basic
import Definitions.hex_88.hex_f0.Def_WeldedPath_Supplement_pWt

set_option autoImplicit false

/-!
# Candidate paths, recorded paths and the two pathfinding games (Section 3.2)

Miloschewsky and Podder, *Hardness of Pathfinding in a Welded Tree*, arXiv:2609.20651v1,
pp. 17–20. The welded tree `G_n`, its coloring, the edge classes, the oracle `O^{(wt)}_σ`, the
distribution `D_prod` and the compressed oracle `cpWT` are the published `WeldedPath` objects
taken at `l = n/2`, so that the middle columns `[n − l, n + l]` are this paper's
`B_mid = [n/2, 3n/2]` (p. 14). A candidate path `x_path = (l_0, α_1, l_1, …, α_m, l_m)` is written as
the list of its steps `(α_i, l_i)`, `i = 1, …, m`, with `l_0 = 0` implicit; labels are numbers in
`[0, M]`, `M = 2^{2n}`.
-/

namespace WeldedTreeHard

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

variable {n : ℕ}

/-- The labels `l_0 = 0, l_1, …, l_m` of a list of steps `(α_1, l_1), …, (α_m, l_m)`. -/
def labelsOf (xs : List (Fin 3 × ℕ)) : List ℕ := 0 :: xs.map Prod.snd

/-- `x_path` is a candidate path (arXiv:2609.20651v1, p. 18): length `m ≥ 1`, `l_0 = 0`, labels in
`[0, M]` and pairwise distinct ("in order to avoid cycles. In particular, `l_i ≠ 0` for `i ≥ 1`"). -/
def IsCandidate (n : ℕ) (xs : List (Fin 3 × ℕ)) : Prop :=
  xs ≠ [] ∧ (∀ s ∈ xs, s.2 ≤ labelBound n) ∧ (labelsOf xs).Nodup

/-- `x_path ∈ I` (arXiv:2609.20651v1, p. 19): the database `I = (L, C)` records the colored candidate
path `x_path` from entrance to exit: `l_0 = 0`, `L(r(T_2)) = l_m` and
`L(sF(l_{i−1}, α_i, L, C)) = l_i` for every `i ∈ [m]` (with `L(0) = 0`; `sF` is (26), p. 17). -/
def InPath (l : ℕ) (G : WeldedInstance n) (xs : List (Fin 3 × ℕ)) (I : Db l G) : Prop :=
  IsCandidate n xs ∧ lookupL I.1 (exitIdx n) = some ((labelsOf xs).getLastD 0) ∧
    ∀ i, i < xs.length →
      (sF l G ((labelsOf xs).getD i 0) ((xs.getD i (0, 0)).1) I.1 I.2).bind (lookupL I.1) =
        some ((labelsOf xs).getD (i + 1) 0)

/-- `I ∈ R` ((34), p. 20): some colored candidate path is recorded in `I`. -/
def InR (l : ℕ) (G : WeldedInstance n) (I : Db l G) : Prop :=
  ∃ xs : List (Fin 3 × ℕ), InPath l G xs I

/-- `I' ⪯ I` (pp. 6 and 16): `L' ⪯ L` and `C'_b ⪯ C_b` for every `b ∈ B_edg` (every record of `I'` is a
record of `I`). -/
def DbLe {l : ℕ} {G : WeldedInstance n} (I' I : Db l G) : Prop :=
  I'.1 ≤ I.1 ∧ ∀ b, I'.2 b ≤ I.2 b

/-- `I ∩ R ≠ ∅` ((35), p. 20): some sub-database `I' ⪯ I` lies in `R`. -/
def MeetsR (l : ℕ) (G : WeldedInstance n) (I : Db l G) : Prop :=
  ∃ I' : Db l G, DbLe I' I ∧ InR l G I'

open Classical in
/-- The projector `Π_R` on the database register, `Π_R|I⟩ = |I⟩` if `I ∩ R ≠ ∅` and `0` otherwise
(p. 20), tensored with the identity on the algorithm registers `X ⊗ Y ⊗ W`. -/
noncomputable def projR (l : ℕ) (G : WeldedInstance n) (W : Type*) [Fintype W] [DecidableEq W] :
    Hil ((QReg n × W) × Db l G) →L[ℂ] Hil ((QReg n × W) × Db l G) :=
  diagProj fun p : (QReg n × W) × Db l G => MeetsR l G p.2

/-- `R_vis` ((36), p. 20): the candidate paths recorded in some database. -/
def InRvis (l : ℕ) (G : WeldedInstance n) (xs : List (Fin 3 × ℕ)) : Prop :=
  ∃ I : Db l G, InPath l G xs I

/-- The steps `(α_i, l_i)` written by the algorithm, with each label read as the number its
`(2n+1)`-bit string encodes. -/
def readSteps (out : List (Fin 3 × Qubits (2 * n + 1))) : List (Fin 3 × ℕ) :=
  out.map fun s => (s.1, bitsToNat s.2)

/-- Acceptance in Step 3 of Algorithm 3.8 (Standard Oracle Pathfinding, arXiv:2609.20651v1, p. 20)
for the oracle `O^{(wt)}_σ`: the output is a candidate path, `F^{(wt)}_σ(l_{i−1}, α_i) = l_i` for every
`i ∈ [m]`, `l_m` is the exit label `σ_label(r(T_2))`, and `x_path ∈ R_vis`. -/
def Accepts38 (l : ℕ) (G : WeldedInstance n) (σ : Equiv.Perm (Label n) × Equiv.Perm G.edges)
    (xs : List (Fin 3 × ℕ)) : Prop :=
  IsCandidate n xs ∧
    (∀ i, i < xs.length →
      Fnat l G σ ((labelsOf xs).getD i 0) ((xs.getD i (0, 0)).1) = (labelsOf xs).getD (i + 1) 0) ∧
    (labelsOf xs).getLastD 0 = (σ.1 (exitLabelIdx n)).1 ∧ InRvis l G xs

open Classical in
/-- The success probability `p_wt` of Algorithm 3.8 (p. 20): choose `σ = (σ_label, σ_edg)` uniformly
(`σ_label ∼ S^{(0)}_M`, `σ_edg ∼ S_edg`, i.e. `D_prod`, the published `prodSupport`), run the `q`-query
algorithm `A` with `O^{(wt)}_σ`, measure, read the candidate path off the outcome with the output map
`out`, and run the verifier of Step 3. -/
noncomputable def pWt38 (l : ℕ) (G : WeldedInstance n) {W : Type*} [Fintype W] [DecidableEq W]
    {q : ℕ} (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q)
    (out : QReg n × W → List (Fin 3 × Qubits (2 * n + 1))) : ℝ :=
  G.probOver l (G.prodSupport l) A fun σ z => Accepts38 l G σ (readSteps (out z))

/-- The final state `|ψ^{(cpWT)}_{A,q}⟩ = A_q cpWT A_{q−1} ⋯ cpWT A_0 |0⟩_A |⊥⟩_I` (Definition 3.4,
p. 17), with the published `cpWT`. -/
noncomputable def psiCpWT (l : ℕ) (G : WeldedInstance n) {W : Type*} [Fintype W] [DecidableEq W]
    {q : ℕ} (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q) :
    Hil ((QReg n × W) × Db l G) :=
  finalDb A (cpWT l G) (emptyDb l G)

/-- The success probability `p_cpWT = ‖Π_R |ψ^{(cpWT)}_{A,q}⟩‖²` of Algorithm 3.9 (Pathfinding using
Compressed Oracle, p. 20). -/
noncomputable def pCpWT (l : ℕ) (G : WeldedInstance n) {W : Type*} [Fintype W] [DecidableEq W]
    {q : ℕ} (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q) : ℝ :=
  ‖projR l G W (psiCpWT l G A)‖ ^ 2

/-! ### Verification projectors (30)–(31) -/

/-- The edge count `|C| = Σ_b |C_b|` of an edge database (p. 16). -/
def edgeSize {l : ℕ} {G : WeldedInstance n} (C : EdgeDb l G) : ℕ := ∑ b, (C b).size

open Classical in
/-- `Π_{(l, α, l')} = Σ_{L, C : L(sF(l, α, L, C)) = l'} |L, C⟩⟨L, C|_I` (p. 18). -/
noncomputable def projTriple (l : ℕ) (G : WeldedInstance n) (x : ℕ) (α : Fin 3) (x' : ℕ) :
    Hil (Db l G) →L[ℂ] Hil (Db l G) :=
  diagProj fun I : Db l G => (sF l G x α I.1 I.2).bind (lookupL I.1) = some x'

/-- The operator `O_{l,α}` on the database register induced by an operator `O` on `X ⊗ Y ⊗ I`
that is controlled on the query register, for the fixed query `|l, α⟩_X |0⟩_Y`:
`⟨I'|O_{l,α}|I⟩ = ⟨l, α, 0, I'|O|l, α, 0, I⟩` (the subscript `pCWT_{l_{j−1},α_j}` of p. 18). -/
noncomputable def atQuery {l : ℕ} {G : WeldedInstance n}
    (O : Hil (QReg n × Db l G) →L[ℂ] Hil (QReg n × Db l G)) (x : ℕ) (α : Fin 3) :
    Hil (Db l G) →L[ℂ] Hil (Db l G) :=
  ofBasis fun I => ∑ I' : Db l G,
    inner ℂ (WeldedPath.ket (((natToBits (2 * n + 1) x, α), (0 : Qubits (2 * n + 1))), I'))
      (O (WeldedPath.ket (((natToBits (2 * n + 1) x, α), (0 : Qubits (2 * n + 1))), I))) •
      WeldedPath.ket I'

/-- `pCWT := pC^{inv}_lab · pC_edg · pC^{for}_lab` (p. 17), the three compression operators of (29). -/
noncomputable def pCWT (l : ℕ) (G : WeldedInstance n) :
    Hil (QReg n × Db l G) →L[ℂ] Hil (QReg n × Db l G) :=
  (pCinvLab l G).comp ((pCedge l G).comp (pCforLab l G))

/-- The ordered product `X_{k−1} ⋯ X_1 X_0` of operators (the first factor applied is `X_0`). -/
noncomputable def opProd {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] :
    List (V →L[ℂ] V) → (V →L[ℂ] V)
  | [] => 1
  | X :: Xs => (opProd Xs).comp X

/-- `Π^{cpWT}_{(x_path)} = Π_{j ∈ [m]} Π_{(l_{j−1}, α_j, l_j)}` (p. 18). -/
noncomputable def projPathCp (l : ℕ) (G : WeldedInstance n) (xs : List (Fin 3 × ℕ)) :
    Hil (Db l G) →L[ℂ] Hil (Db l G) :=
  opProd ((List.range xs.length).map fun i =>
    projTriple l G ((labelsOf xs).getD i 0) ((xs.getD i (0, 0)).1) ((labelsOf xs).getD (i + 1) 0))

/-- `Π^{wt}_{(x_path)} = Π_{j=m}^{1} pCWT_{l_{j−1},α_j} Π_{(l_{j−1},α_j,l_j)} pCWT†_{l_{j−1},α_j}` (p. 18): the
factor `j = m` is leftmost. -/
noncomputable def projPathWt (l : ℕ) (G : WeldedInstance n) (xs : List (Fin 3 × ℕ)) :
    Hil (Db l G) →L[ℂ] Hil (Db l G) :=
  opProd ((List.range xs.length).map fun i =>
    let x := (labelsOf xs).getD i 0
    let α := (xs.getD i (0, 0)).1
    (atQuery (pCWT l G) x α).comp ((projTriple l G x α ((labelsOf xs).getD (i + 1) 0)).comp
      (ContinuousLinearMap.adjoint (atQuery (pCWT l G) x α))))

open Classical in
/-- The joint verification operator `Σ_{x_path} Π_{(x_path),I} ⊗ |x_path⟩⟨x_path|_A` ((30), (31), p. 18),
for an algorithm register whose path subregister is read by `out` (the colored candidate path held
in the algorithm basis state `a` is `out a`; basis states holding no candidate path get `0`). -/
noncomputable def jointVerif (l : ℕ) (G : WeldedInstance n) {W : Type*} [Fintype W] [DecidableEq W]
    (out : QReg n × W → List (Fin 3 × ℕ))
    (proj : List (Fin 3 × ℕ) → (Hil (Db l G) →L[ℂ] Hil (Db l G))) :
    Hil ((QReg n × W) × Db l G) →L[ℂ] Hil ((QReg n × W) × Db l G) :=
  ofBasis fun p => if IsCandidate n (out p.1) then
      ketTensor (WeldedPath.ket p.1) (proj (out p.1) (WeldedPath.ket p.2)) else 0

end WeldedTreeHard


