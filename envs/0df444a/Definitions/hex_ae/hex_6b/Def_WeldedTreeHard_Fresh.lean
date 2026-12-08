-- Prove2me | Definitions.hex_ae.hex_6b.Def_WeldedTreeHard_Fresh
-- name    : WeldedTreeHard_Fresh
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:38:38.595604+00:00
-- url     : https://prove2.me/theorems/ae6b78ae-153f-539e-825e-eaf93114a59a
-- title:
--   Logical graph, Supp, the fresh oracle c̃pWT, step decomposition, basis histories, last-addition times, weld records, W_{ρ,t}, A^σ_{ρ,t} and Π^bdry
-- statement:
--   At $l=n/2$:
--   - $\hat E(I)=\{\{tail(e),head(f)\}:C(e)=f\}$, $\hat V(I)$, $\hat G(I)$; $V_{perm}$; $Supp(I)=(\mathrm{Dom}(L)\cap V_{perm})\cup\bigcup_{e\in\mathrm{Dom}(C)\cup\mathrm{Im}(C)}\{tail(e),head(e)\}$ ((39)-(41)).
--   - $\mathcal A^{\to}_{e,b,I}$, $\mathcal A^{\leftarrow}_{e,b,I}$ ((42), (44)), the fresh plus states ((43), (45)), $\widetilde{pC}_{edg}$ ($pC_{edg}$ with these plus states; identity on blocks with an empty available set) and $\widetilde{cpWT}=pC^{inv}_{lab}\widetilde{pC}_{edg}pC^{for}_{lab}P\,pC^{for}_{lab}\widetilde{pC}_{edg}pC^{inv}_{lab}$ ((46), as printed).
--   - The $T=8q+1$ steps $V_t$ (algorithm unitaries and the 7 primitives), $|\psi_t\rangle=V_t\cdots V_1|0\rangle|\perp\rangle$; basis histories (Def. 4.6); $\lambda_h$ (Def. 4.8).
--   - Weld records $\rho=(\alpha,e,f)$, $e,f\in E_{wld,\alpha}$; $\Pi_\rho$; $W_{\rho,t}=\Pi_\rho V_T\Pi_\rho\cdots\Pi_\rho V_{t+1}\Pi_\rho$; $A^\sigma_{\rho,t}$ (Def. 4.11); $r_{\rho,\sigma}$; $K_{\rho,\sigma}(I)$ (vertex and edge sets of the component of $r$ in $\hat G(I)\setminus E(\rho)$); $Bdry_{\rho,\sigma}$ and $\Pi^{bdry}_{\rho,\sigma}$.
--
--   **Formalization Note** $\lambda_h$ is a `Finset.sup` (used only on edges of $\hat E(I_T)$, where the set is nonempty). $CrossE$, $\Pi_{Cross}$, $\rho^*$ and $\Pi^{can}_\rho$ occur only in proofs and are not defined.
-- source:
--   Miloschewsky and Podder, arXiv:2609.20651v1, Sections 4.1-4.2, pp. 24-29

import Mathlib
import Definitions.hex_46.hex_9e.Def_WeldedTreeHard_Paths

set_option autoImplicit false

/-!
# The fresh oracle, basis histories and the reduction to a fixed weld (Sections 4.1–4.2)

Miloschewsky and Podder, *Hardness of Pathfinding in a Welded Tree*, arXiv:2609.20651v1,
pp. 24–29. Databases `I = (L, C)` are the published `Db l G` (`L` an injective database over `[M]`,
the index `i` standing for the number `i + 1`; `C = (C_b)_{b ∈ B_edg}`, each `C_b` an injective database
over a fixed enumeration `edgeIdx` of `E_b`). The statements of the mission take `l = n/2`.
-/

namespace WeldedTreeHard

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

variable {n : ℕ}

/-! ### Records, the logical graph and the support -/

/-- The records `{(e, f) : e ∈ Dom(C_b), C_b(e) = f, b ∈ B_edg}` of an edge database, as pairs of
edges. -/
noncomputable def recs {l : ℕ} {G : WeldedInstance n} (C : EdgeDb l G) : Finset (Edge × Edge) :=
  Finset.univ.biUnion fun b : PClass n l =>
    ((Finset.univ ×ˢ Finset.univ).filter fun jj : Fin (classSize l G b) × Fin (classSize l G b) =>
        C b jj.1 = some jj.2).image
      fun jj => (((edgeIdx l G b).symm jj.1).1, ((edgeIdx l G b).symm jj.2).1)

/-- The logical edges `{{tail(e), head(f)} : (e, f) ∈ R}` of a set of records `R` ((39), p. 24). -/
def logEdgesOf (n : ℕ) (R : Finset (Edge × Edge)) : Finset (Sym2 ℕ) :=
  R.image fun θ => s(θ.1.tail, θ.2.head n)

/-- `Ê(I) = {{tail(e), head(f)} : e ∈ Dom(C), C(e) = f}` ((39), p. 24). -/
noncomputable def logEdges {l : ℕ} {G : WeldedInstance n} (I : Db l G) : Finset (Sym2 ℕ) :=
  logEdgesOf n (recs I.2)

/-- `V̂(I) = ⋃_{e ∈ Ê(I)} e` ((40), p. 24). -/
noncomputable def logVerts {l : ℕ} {G : WeldedInstance n} (I : Db l G) : Finset ℕ :=
  (recs I.2).biUnion fun θ => {θ.1.tail, θ.2.head n}

/-- The graph on structural indices whose edge set is a set of logical edges. -/
def graphOf (E : Finset (Sym2 ℕ)) : SimpleGraph ℕ := SimpleGraph.fromEdgeSet (E : Set (Sym2 ℕ))

/-- The logical graph `Ĝ(I) = (V̂(I), Ê(I))` (p. 24), as a simple graph on `ℕ` (vertices outside `V̂(I)`
are isolated). -/
noncomputable def logGraph {l : ℕ} {G : WeldedInstance n} (I : Db l G) : SimpleGraph ℕ :=
  graphOf (logEdges I)

/-- `Dom(L)` as a set of structural indices `[M]` (the index `i` of `Fin M` is the number `i + 1`). -/
def domL (L : LabelDb n) : Finset ℕ :=
  (Finset.univ.filter fun i : Fin (labelBound n) => (L i).isSome).image fun i => i.1 + 1

/-- `V_perm = ⋃_{b ∈ B_edg} ⋃_{e ∈ E_b} {tail(e), head(e)}` (p. 24). -/
noncomputable def Vperm (l : ℕ) (G : WeldedInstance n) : Finset ℕ :=
  Finset.univ.biUnion fun b : PClass n l => (G.classEdges l b.1).biUnion fun e => {e.tail, e.head n}

/-- `Supp(L, C) = (Dom(L) ∩ V_perm) ∪ ⋃_{e ∈ Dom(C) ∪ Im(C)} {tail(e), head(e)}` ((41), p. 24), for a label
domain `Dom(L)` and a set of edge records `C`. -/
noncomputable def suppOf (l : ℕ) (G : WeldedInstance n) (dL : Finset ℕ) (R : Finset (Edge × Edge)) :
    Finset ℕ :=
  dL.filter (· ∈ Vperm l G) ∪ R.biUnion fun θ => {θ.1.tail, θ.1.head n, θ.2.tail, θ.2.head n}

/-- `Supp(I)` ((41), p. 24). -/
noncomputable def supp {l : ℕ} {G : WeldedInstance n} (I : Db l G) : Finset ℕ :=
  suppOf l G (domL I.1) (recs I.2)

/-! ### The fresh oracle (Definition 4.2) -/

/-- `C[e → f]` for `e, f ∈ E_b`: the record `e ↦ f` is added to `C_b` (p. 16). -/
noncomputable def addRec {l : ℕ} {G : WeldedInstance n} (C : EdgeDb l G) (b : PClass n l)
    (e f : ↥(G.classEdges l b.1)) : EdgeDb l G :=
  Function.update C b ((C b).addPair (edgeIdx l G b e) (edgeIdx l G b f))

open Classical in
/-- The fresh available sets ((42), (44), p. 24), for `b ∈ B_edg`: `A^→_{e,b,I}` (`dir = true`) is
`{f ∈ E_b \ (Dom(C_b) ∪ Im(C_b)) : head(f) ∉ Supp(I)}`, and `A^←_{e,b,I}` (`dir = false`) is
`{f ∈ E_b \ (Dom(C_b) ∪ Im(C_b)) : tail(f) ∉ Supp(I)}`. -/
noncomputable def avail {l : ℕ} {G : WeldedInstance n} (I : Db l G) (b : PClass n l)
    (dir : Bool) : Finset ↥(G.classEdges l b.1) :=
  Finset.univ.filter fun f =>
    I.2 b (edgeIdx l G b f) = none ∧ (I.2 b).symm (edgeIdx l G b f) = none ∧
      (if dir then f.1.head n else f.1.tail) ∉ supp I

/-- The fresh plus states ((43), (45), p. 24): `|+̃^→_{e,b,I}⟩ = |A^→|^{-1/2} Σ_{f ∈ A^→} |C[e → f]⟩`
(`dir = true`) and `|+̃^←_{e,b,I}⟩ = |A^←|^{-1/2} Σ_{f ∈ A^←} |C[f → e]⟩` (`dir = false`). -/
noncomputable def plusFresh {l : ℕ} {G : WeldedInstance n} (I : Db l G) (b : PClass n l)
    (e : ↥(G.classEdges l b.1)) (dir : Bool) : Hil (EdgeDb l G) :=
  ((Real.sqrt ((avail I b dir).card : ℝ))⁻¹ : ℂ) •
    ∑ f ∈ avail I b dir, WeldedPath.ket (if dir then addRec I.2 b e f else addRec I.2 b f e)

open Classical in
/-- The fresh edge-compression operator on `C` for the label database `L`, the class `b` and the
edge `e`: `⨁_{C : e ∉ Dom(C_b)} pCF(|+̃^→_{e,b,(L,C)}⟩, |C⟩)` (`dir = true`, (21) with (43)) or
`⨁_{C : e ∉ Im(C_b)} pCF(|+̃^←_{e,b,(L,C)}⟩, |C⟩)` (`dir = false`, (23) with (45)), with the identity on the
blocks whose available set is empty (p. 24). Written `1 + Σ_C (pCF(…) − 1)` over those blocks. -/
noncomputable def pCfreshOp {l : ℕ} {G : WeldedInstance n} (L : LabelDb n) (b : PClass n l)
    (e : ↥(G.classEdges l b.1)) (dir : Bool) : Hil (EdgeDb l G) →L[ℂ] Hil (EdgeDb l G) :=
  1 + ∑ C ∈ Finset.univ.filter (fun C : EdgeDb l G =>
      (if dir then C b (edgeIdx l G b e) = none else (C b).symm (edgeIdx l G b e) = none) ∧
        (avail (L, C) b dir).Nonempty),
    (pCF (plusFresh (L, C) b e dir) (WeldedPath.ket C) - 1)

/-- The fresh controlled edge-compression operator `p̃C_edg` (p. 24): `pC_edg` ((25), p. 17) with the
plus states (20), (22) replaced by (43), (45): `|l, α⟩_X |L⟩_L (p̃C'_{v,α} |C⟩_C)` if `l ∈ Im(L)` and
`v = L^{-1}(l)`, with `p̃C'_{v,α}` the fresh operator for `e = e_α(v)`, `b = b_edg(e) ∈ B_edg`, direction
`→` if `v = tail(e)` and `←` if `v = head(e)`; the identity otherwise. -/
noncomputable def pCedgFresh (l : ℕ) (G : WeldedInstance n) :
    Hil (QReg n × Db l G) →L[ℂ] Hil (QReg n × Db l G) :=
  ofBasis fun p =>
    let x := bitsToNat p.1.1.1
    if x = 0 then WeldedPath.ket p
    else
      match invL p.2.1 x with
      | some v =>
        match permData l G v p.1.1.2 with
        | some ⟨b, e, isTail⟩ =>
          partImg (pCfreshOp p.2.1 b e isTail) p.2.2 fun C' => (p.1, (p.2.1, C'))
        | none => WeldedPath.ket p
      | none => WeldedPath.ket p

/-- The fresh compressed welded trees oracle (Definition 4.2, (46), p. 24):
`c̃pWT := pC^{inv}_lab · p̃C_edg · pC^{for}_lab · P · pC^{for}_lab · p̃C_edg · pC^{inv}_lab`, as printed (no
adjoints; each factor is self-adjoint). -/
noncomputable def freshCpWT (l : ℕ) (G : WeldedInstance n) :
    Hil (QReg n × Db l G) →L[ℂ] Hil (QReg n × Db l G) :=
  (pCinvLab l G).comp ((pCedgFresh l G).comp ((pCforLab l G).comp ((xorP l G).comp
    ((pCforLab l G).comp ((pCedgFresh l G).comp (pCinvLab l G))))))

/-- The final state `|ψ^{(c̃pWT)}_{A,q}⟩ = A_q c̃pWT ⋯ c̃pWT A_0 |0⟩_A |⊥⟩_I`. -/
noncomputable def psiFresh (l : ℕ) (G : WeldedInstance n) {W : Type*} [Fintype W] [DecidableEq W]
    {q : ℕ} (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q) :
    Hil ((QReg n × W) × Db l G) :=
  finalDb A (freshCpWT l G) (emptyDb l G)

/-! ### The step decomposition and basis histories (pp. 25–26) -/

/-- The primitive `j ∈ [1, 7]` of (46), in the order of application:
`pC^{inv}_lab, p̃C_edg, pC^{for}_lab, P, pC^{for}_lab, p̃C_edg, pC^{inv}_lab`. -/
noncomputable def freshPrim (l : ℕ) (G : WeldedInstance n) (j : ℕ) :
    Hil (QReg n × Db l G) →L[ℂ] Hil (QReg n × Db l G) :=
  if j = 1 ∨ j = 7 then pCinvLab l G
  else if j = 2 ∨ j = 6 then pCedgFresh l G
  else if j = 3 ∨ j = 5 then pCforLab l G
  else if j = 4 then xorP l G
  else 1

/-- The number of steps `T = 8q + 1` of a `q`-query algorithm with `c̃pWT` (p. 25). -/
def numSteps (q : ℕ) : ℕ := 8 * q + 1

/-- The step `V_t`, `t ∈ [T]`, of the decomposition `V = (V_1, …, V_T)` of a `q`-query algorithm with
`c̃pWT` into its unitaries and the 7 primitives of each query (p. 25): `V_{8i+1} = A_i` and
`V_{8i+1+j}` the primitive `j` of the `(i+1)`-st query. (`V_0` is unused and set to `1`.) -/
noncomputable def stepV (l : ℕ) (G : WeldedInstance n) {W : Type*} [Fintype W] [DecidableEq W]
    {q : ℕ} (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q) (t : ℕ) :
    Hil ((QReg n × W) × Db l G) →L[ℂ] Hil ((QReg n × W) × Db l G) :=
  if t = 0 then 1
  else if (t - 1) % 8 = 0 then
    (if h : (t - 1) / 8 < q + 1 then liftAlgU (A.U ⟨(t - 1) / 8, h⟩ : Matrix _ _ ℂ) else 1)
  else liftOracle (freshPrim l G ((t - 1) % 8))

/-- The intermediate states `|ψ_0⟩ = |0⟩_A |⊥⟩_I`, `|ψ_t⟩ = V_t ⋯ V_1 |ψ_0⟩` (p. 27). -/
noncomputable def psiStep (l : ℕ) (G : WeldedInstance n) {W : Type*} [Fintype W] [DecidableEq W]
    {q : ℕ} (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q) :
    ℕ → Hil ((QReg n × W) × Db l G)
  | 0 => ketTensor A.start (WeldedPath.ket (emptyDb l G))
  | t + 1 => stepV l G A (t + 1) (psiStep l G A t)

/-- A basis history (Definition 4.6, p. 26): basis states `h_t = (a_t, I_t)`, `t ∈ [0, T]`, of `A ⊗ I`
with `I_0 = ⊥` and `Π_{t ∈ [T]} ⟨a_t, I_t| V_t |a_{t−1}, I_{t−1}⟩ ≠ 0`. -/
def IsBasisHistory (l : ℕ) (G : WeldedInstance n) {W : Type*} [Fintype W] [DecidableEq W]
    {q : ℕ} (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q)
    (h : ℕ → (QReg n × W) × Db l G) : Prop :=
  (h 0).2 = emptyDb l G ∧
    ∏ t ∈ Finset.Icc 1 (numSteps q),
      inner ℂ (WeldedPath.ket (h t)) (stepV l G A t (WeldedPath.ket (h (t - 1)))) ≠ 0

/-- The last-addition time `λ_h(e) = max{t ∈ [T] : e ∉ Ê(I_{t−1}), e ∈ Ê(I_t)}` of a logical edge
(Definition 4.8, p. 26).

**Formalization Note.** The maximum is `Finset.sup`; it is used only for `e ∈ Ê(I_T)`, where the set
is nonempty because `Ê(I_0) = ∅`. -/
noncomputable def lastAdd (l : ℕ) (G : WeldedInstance n) {W : Type*} (q : ℕ)
    (h : ℕ → (QReg n × W) × Db l G) (e : Sym2 ℕ) : ℕ :=
  ((Finset.Icc 1 (numSteps q)).filter fun t =>
    e ∉ logEdges (h (t - 1)).2 ∧ e ∈ logEdges (h t).2).sup id

/-! ### Weld records (Section 4.2) -/

/-- The weld records `ρ = (α, e, f)` with `α ∈ C` and `e, f ∈ E_{wld,α}` (p. 27). -/
noncomputable def weldRecords (l : ℕ) (G : WeldedInstance n) : Finset (Fin 3 × Edge × Edge) :=
  Finset.univ.biUnion fun α : Fin 3 =>
    (G.classEdges l (.wld α) ×ˢ G.classEdges l (.wld α)).image fun p => (α, p.1, p.2)

open Classical in
/-- `Π_ρ = Σ_{I : ρ ∈ I} |I⟩⟨I|` (p. 27), `ρ = (α, e, f) ∈ I` when `C(e) = f`, tensored with the identity
on the algorithm registers. -/
noncomputable def projRho (l : ℕ) (G : WeldedInstance n) (W : Type*) [Fintype W] [DecidableEq W]
    (ρ : Fin 3 × Edge × Edge) :
    Hil ((QReg n × W) × Db l G) →L[ℂ] Hil ((QReg n × W) × Db l G) :=
  diagProj fun p : (QReg n × W) × Db l G => (ρ.2.1, ρ.2.2) ∈ recs p.2.2

/-- The products `Π_ρ V_k Π_ρ ⋯ Π_ρ V_{t+1} Π_ρ` (`Π_ρ` for `k ≤ t`). -/
noncomputable def retained (l : ℕ) (G : WeldedInstance n) {W : Type*} [Fintype W] [DecidableEq W]
    {q : ℕ} (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q)
    (ρ : Fin 3 × Edge × Edge) (t : ℕ) :
    ℕ → (Hil ((QReg n × W) × Db l G) →L[ℂ] Hil ((QReg n × W) × Db l G))
  | 0 => projRho l G W ρ
  | k + 1 => if k + 1 ≤ t then projRho l G W ρ
      else (projRho l G W ρ).comp ((stepV l G A (k + 1)).comp (retained l G A ρ t k))

/-- The future retained weld projector `W_{ρ,t} := Π_ρ V_T Π_ρ ⋯ Π_ρ V_{t+1} Π_ρ` (p. 27). -/
noncomputable def Wret (l : ℕ) (G : WeldedInstance n) {W : Type*} [Fintype W] [DecidableEq W]
    {q : ℕ} (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q)
    (ρ : Fin 3 × Edge × Edge) (t : ℕ) :
    Hil ((QReg n × W) × Db l G) →L[ℂ] Hil ((QReg n × W) × Db l G) :=
  retained l G A ρ t (numSteps q)

/-- The condition of Definition 4.11 (p. 28) on two basis states `x = |a, L, C⟩`, `y = |a, L, C'⟩`
(same `a` and `L`), for `ρ = (α, e, f)` and direction `σ` (`true` for `→`): `ρ ∉ C`, `ρ ∈ C'`, with
`B = C ∩ C'` we have `C' = B[e → f]`, and the applied action is the block
`pCF(|+̃^→_{e,(wld,α),B}⟩, |B⟩)` (σ = →: the query is `(l, α)` with `L^{-1}(l) = tail(e)`) or
`pCF(|+̃^←_{f,(wld,α),B}⟩, |B⟩)` (σ = ←: the query is `(l, α)` with `L^{-1}(l) = head(f)`). -/
def DirCond (l : ℕ) (G : WeldedInstance n) {W : Type*} (ρ : Fin 3 × Edge × Edge) (σ : Bool)
    (x y : (QReg n × W) × Db l G) : Prop :=
  x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ (ρ.2.1, ρ.2.2) ∉ recs x.2.2 ∧ (ρ.2.1, ρ.2.2) ∈ recs y.2.2 ∧
    recs y.2.2 = insert (ρ.2.1, ρ.2.2) (recs x.2.2 ∩ recs y.2.2) ∧ x.1.1.1.2 = ρ.1 ∧
    invL x.2.1 (bitsToNat x.1.1.1.1) = some (if σ then ρ.2.1.tail else ρ.2.2.head n)

open Classical in
/-- The edge-insertion direction operator `A^σ_{ρ,t}` (Definition 4.11, p. 28): `0` unless `V_t` is a
`p̃C_edg` step; otherwise `⟨y|A^σ_{ρ,t}|x⟩ = ⟨y|V_t|x⟩` exactly when `DirCond ρ σ x y`, and `0` otherwise. -/
noncomputable def Adir (l : ℕ) (G : WeldedInstance n) {W : Type*} [Fintype W] [DecidableEq W]
    {q : ℕ} (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q)
    (ρ : Fin 3 × Edge × Edge) (σ : Bool) (t : ℕ) :
    Hil ((QReg n × W) × Db l G) →L[ℂ] Hil ((QReg n × W) × Db l G) :=
  if 1 ≤ t ∧ ((t - 1) % 8 = 2 ∨ (t - 1) % 8 = 6) then
    ofBasis fun x => ∑ y : (QReg n × W) × Db l G,
      (if DirCond l G ρ σ x y then
        inner ℂ (WeldedPath.ket y) (stepV l G A t (WeldedPath.ket x)) else 0) • WeldedPath.ket y
  else 0

/-- The endpoint `r_{ρ,σ}` of `ρ = (α, e, f)` in direction `σ` (p. 28): `head(f)` for `σ = →` (`true`),
`tail(e)` for `σ = ←`. -/
def rootOf (ρ : Fin 3 × Edge × Edge) (σ : Bool) : ℕ :=
  if σ then ρ.2.2.head n else ρ.2.1.tail

/-- `E(ρ) = {tail(e), head(f)}` (p. 27). -/
def weldEdge (n : ℕ) (ρ : Fin 3 × Edge × Edge) : Sym2 ℕ := s(ρ.2.1.tail, ρ.2.2.head n)

/-- The vertex set of `K_{ρ,σ}(I) = Comp_{Ĝ(I) \ E(ρ)}(r_{ρ,σ})` (p. 29): the vertices joined to `r_{ρ,σ}` in
`Ĝ(I)` with the edge `E(ρ)` removed. -/
noncomputable def compVerts {l : ℕ} {G : WeldedInstance n} (I : Db l G) (ρ : Fin 3 × Edge × Edge)
    (σ : Bool) : Set ℕ :=
  {u | (graphOf (logEdges I \ {weldEdge n ρ})).Reachable (rootOf (n := n) ρ σ) u}

/-- The edge set of `K_{ρ,σ}(I)`: the edges of `Ĝ(I) \ E(ρ)` with an endpoint in its vertex set. -/
noncomputable def compEdges {l : ℕ} {G : WeldedInstance n} (I : Db l G) (ρ : Fin 3 × Edge × Edge)
    (σ : Bool) : Set (Sym2 ℕ) :=
  {s | s ∈ logEdges I \ {weldEdge n ρ} ∧ ∃ u ∈ s, u ∈ compVerts I ρ σ}

/-- `Bdry_{ρ,σ}(I) = 1[∃ u ∈ V(K_{ρ,σ}(I)) : col(u) ∈ {n/2, 3n/2}]` (p. 29), with `n/2 = n − l` and
`3n/2 = n + l` at `l = n/2`. -/
def Bdry (l : ℕ) (G : WeldedInstance n) (I : Db l G) (ρ : Fin 3 × Edge × Edge) (σ : Bool) : Prop :=
  ∃ u ∈ compVerts I ρ σ, col n u = n - l ∨ col n u = n + l

open Classical in
/-- The diagonal projector `Π^{bdry}_{ρ,σ}` of `Bdry_{ρ,σ}` (p. 29), tensored with the identity on the
algorithm registers. -/
noncomputable def projBdry (l : ℕ) (G : WeldedInstance n) (W : Type*) [Fintype W] [DecidableEq W]
    (ρ : Fin 3 × Edge × Edge) (σ : Bool) :
    Hil ((QReg n × W) × Db l G) →L[ℂ] Hil ((QReg n × W) × Db l G) :=
  diagProj fun p : (QReg n × W) × Db l G => Bdry l G p.2 ρ σ

end WeldedTreeHard


