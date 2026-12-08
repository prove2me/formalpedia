-- Prove2me | Definitions.hex_64.hex_fa.Def_HarrowThesis_Tradeoffs_Protocol
-- name    : HarrowThesis_Tradeoffs_Protocol
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T15:25:40.099707+00:00
-- url     : https://prove2.me/theorems/64fa9626-a6b5-5e3b-8d35-26a7e02a6082
-- title:
--   Elementary protocols $\mathbf P$ and $\eta$-validity (Definition 1.7)
-- statement:
--   **Definition 1.7** (pp. 30–31). An elementary protocol takes a depth-$\ell$ finite resource $(\mathcal N:\omega)^\ell$, $\mathcal N_i:A_i'B_i'\to A_iB_i$ with test states $\omega_i$, to a depth-1 finite resource $(\mathcal P:\Omega^{A^{\rm rel}B^{\rm rel}})$, $\mathcal P:A'B'\to AB$, constructed as follows: (1) select a permutation $\pi$; (2) perform local operations $\mathcal E_0:A'\to A_0A_0^{\rm aux}$, $\mathcal E_0':B'\to B_0B_0^{\rm aux}$; (3) for $i=1,\dots,\ell$: (a) perform local isometries $\mathcal E_i:A_{i-1}A_{i-1}^{\rm aux}\to A_i'A_i^{\rm aux}$, $\mathcal E_i':B_{i-1}B_{i-1}^{\rm aux}\to B_i'B_i^{\rm aux}$, (b) apply $\mathcal N_{\pi(i)}$ to $A_i'B_i'$; (4) perform local operations $\mathcal E_{\ell+1}:A_\ell A_\ell^{\rm aux}\to A$, $\mathcal E'_{\ell+1}:B_\ell B_\ell^{\rm aux}\to B$. With $\mathcal P_i$ the protocol up to, but not including, step 3(b)$_i$ and $\hat{\mathcal P}_i$ = $\mathcal P_i$ followed by restriction to $A_i^{\rm rel}B_i^{\rm rel}$, the protocol is **$\eta$-valid** on the input resource if $\|\hat{\mathcal P}_i(\Omega)-\omega_{\pi(i)}\|_1\le\eta$ for all $i$.
--
--   In Lean a `Protocol L t` is built for the resources in the order of the list of slots `L` (this order is the permutation $\pi$ of step 1) and produces a resource with systems and test state `t`; `Protocol.eval` is $\mathcal P$, applied to the operations of a list (`OpList`). `Achieves L target η ε` says that some $\eta$-valid protocol on a rearrangement of the depth-$\ell$ resource `L` outputs a resource $\varepsilon$-close to `target` (same systems and test state); `Realizes L target η` the same with exact equality. `OpList.IsValid` says the operations are CPTP and the test states are states; `OpList.dist` is the indexwise sum $\sum_i\|(\mathcal N_i:\omega_i)-(\mathcal A_i:\omega_i)\|$.
--
--   **Formalization Note** $\hat{\mathcal P}_i(\Omega)$ is printed with the test state $\Omega$ alone, but $\mathcal P_i$ also acts on the absolute inputs; validity is required for every input of the protocol that extends $\Omega$ (every state on $A'B'$ whose restriction to $A^{\rm rel}B^{\rm rel}$ is $\Omega$), as in the validity condition (1.6) and the extensions $\Upsilon\supseteq\Omega$ of Definition 1.12. Step 4 prints $A'_\ell A^{\rm aux}_\ell$ for the input of $\mathcal E_{\ell+1}$; after step 3(b)$_\ell$ Alice holds $A_\ell A^{\rm aux}_\ell$, which is what is used.
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Definition 1.7, pp. 30–31

import Mathlib
import Definitions.hex_de.hex_e6.Def_HarrowThesis_Tradeoffs_Reduces
import Definitions.hex_dd.hex_b8.Def_HarrowThesis_Tradeoffs_Tensor

/-!
# Elementary protocols and η-validity (Harrow, Definition 1.7)

Harrow, arXiv:quant-ph/0512255v1, Definition 1.7, pp. 30–31.

A protocol is described for the order in which it uses the resources: the permutation `π` chosen
in step 1 of Definition 1.7 is the order of the list of slots the protocol is built on (see
`Achieves`, which lets the protocol use the entries of a depth-ℓ resource in any order).
-/

open scoped Matrix ComplexOrder MatrixMap

namespace HarrowThesis.Tradeoffs

/-- `E` is (conjugation by) an **isometry** `V : X → Y`, `V†V = 1`, `E(ρ) = VρV†`. -/
def IsIsometryMap {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (E : MatrixMap X Y ℂ) : Prop :=
  ∃ V : Matrix Y X ℂ, Vᴴ * V = 1 ∧ ∀ ρ : Matrix X X ℂ, E ρ = V * ρ * Vᴴ

/-- Operations of a list of slots, in order: `N_i : A′_iB′_i → A_iB_i` for the `i`-th slot. -/
inductive OpList : List Slot → Type 1
  | nil : OpList []
  | cons {s : Slot} {L : List Slot} (N : MatrixMap s.In s.Out ℂ) (rest : OpList L) :
      OpList (s :: L)

/-- The operations of a list of finite resources, over the list of their slots. -/
def OpList.ofRes : (L : List FinRes) → OpList (L.map FinRes.slot)
  | [] => OpList.nil
  | r :: L => OpList.cons r.op (OpList.ofRes L)

/-- Every operation of the list is a quantum operation (CPTP), and every test state of the slots is a
state: the list is a depth-ℓ finite resource in the sense of Definitions 1.5–1.6. -/
def OpList.IsValid : {L : List Slot} → OpList L → Prop
  | _, OpList.nil => True
  | _, @OpList.cons s _ N ops => HarrowThesis.Resources.IsOperation N ∧ HarrowThesis.Resources.IsDensity s.ω ∧ OpList.IsValid ops

/-- Indexwise distance `Σ_i ‖(N_i : ω_i) − (A_i : ω_i)‖` of two operation lists on the same slots
(Definition 1.6's distance of depth-ℓ resources, with the matching of the entries given by the
common indexing). -/
noncomputable def OpList.dist : {L : List Slot} → OpList L → OpList L → ENNReal
  | _, OpList.nil, OpList.nil => 0
  | _, @OpList.cons s _ N ops, OpList.cons A ops' => s.dist N A + OpList.dist ops ops'

/-- Steps 3–4 of Definition 1.7 for the resources used in the order of the list of slots.
Starting from Alice's system `HA` and Bob's system `HB`, each `step` performs local isometries
`E_i : A_{i-1}A^aux_{i-1} → A′_i A^aux_i` and `E′_i : B_{i-1}B^aux_{i-1} → B′_i B^aux_i` (step (a)_i;
`XA = A^aux_i`, `XB = B^aux_i`) and then applies the `i`-th resource to `A′_iB′_i` (step (b)_i),
which leaves Alice with `A_i A^aux_i` and Bob with `B_i B^aux_i`; `done` performs the final local
operations `E_{ℓ+1}`, `E′_{ℓ+1}` onto the protocol's outputs `OA`, `OB` (step 4). -/
inductive Chain : Type → Type → List Slot → Type → Type → Type 1
  | done {HA HB OA OB : Type} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
      [Fintype OA] [Fintype OB] (EA : MatrixMap HA OA ℂ) (EB : MatrixMap HB OB ℂ)
      (hEA : HarrowThesis.Resources.IsOperation EA) (hEB : HarrowThesis.Resources.IsOperation EB) : Chain HA HB [] OA OB
  | step {HA HB OA OB : Type} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]
      (s : Slot) {L : List Slot} (XA XB : Type) [Fintype XA] [DecidableEq XA] [Fintype XB]
      [DecidableEq XB] (EA : MatrixMap HA (s.Ain × XA) ℂ) (EB : MatrixMap HB (s.Bin × XB) ℂ)
      (hEA : IsIsometryMap EA) (hEB : IsIsometryMap EB)
      (rest : Chain (s.Aout × XA) (s.Bout × XB) L OA OB) : Chain HA HB (s :: L) OA OB

/-- Step (b)_i: apply `N : A′B′ → AB` to the regrouped state of `(A′ A^aux)(B′ B^aux)`, leaving
`(A A^aux)(B B^aux)`; the auxiliary systems are untouched (`N ⊗ id_aux`). -/
noncomputable def applyRes (s : Slot) (XA XB : Type) [Fintype XA] [DecidableEq XA] [Fintype XB]
    [DecidableEq XB] (N : MatrixMap s.In s.Out ℂ) :
    MatrixMap ((s.Ain × XA) × (s.Bin × XB)) ((s.Aout × XA) × (s.Bout × XB)) ℂ :=
  MatrixMap.submatrix ℂ (Equiv.prodProdProdComm s.Aout s.Bout XA XB).symm ∘ₗ
    (N ⊗ₖₘ MatrixMap.id (XA × XB) ℂ) ∘ₗ
    MatrixMap.submatrix ℂ (Equiv.prodProdProdComm s.Ain XA s.Bin XB).symm

/-- The quantum operation `HA HB → OA OB` performed by a chain on the operations `ops`. -/
noncomputable def Chain.eval : {HA HB : Type} → {L : List Slot} → {OA OB : Type} →
    Chain HA HB L OA OB → OpList L → MatrixMap (HA × HB) (OA × OB) ℂ
  | _, _, _, _, _, Chain.done EA EB _ _, OpList.nil => localMap EA EB
  | _, _, _, _, _, Chain.step s XA XB EA EB _ _ rest, OpList.cons N ops =>
      Chain.eval rest ops ∘ₗ applyRes s XA XB N ∘ₗ localMap EA EB

/-- η-validity of the steps of a chain started on the state `ρ` (Definition 1.7, p. 31): just
before step (b)_i the restriction `\hat P_i(ρ)` of the state to `A_i^rel B_i^rel` is `η`-close in
trace norm to the test state `ω_i` of the resource used at step `i`. -/
def Chain.ValidFrom (η : ℝ) : {HA HB : Type} → {L : List Slot} → {OA OB : Type} →
    Chain HA HB L OA OB → OpList L → Matrix (HA × HB) (HA × HB) ℂ → Prop
  | _, _, _, _, _, Chain.done _ _ _ _, OpList.nil, _ => True
  | _, _, _, _, _, Chain.step s XA XB EA EB _ _ rest, OpList.cons N ops, ρ =>
      HarrowThesis.Resources.traceNorm (s.relPart (HarrowThesis.Resources.ptraceSnd
          (MatrixMap.submatrix ℂ (Equiv.prodProdProdComm s.Ain XA s.Bin XB).symm
            (localMap EA EB ρ))) - s.ω) ≤ η ∧
        Chain.ValidFrom η rest ops (applyRes s XA XB N (localMap EA EB ρ))

/-- An **elementary protocol**, Harrow, arXiv:quant-ph/0512255v1, Definition 1.7, pp. 30–31, for
resources used in the order of the list `L` of slots (step 1's permutation `π`), producing the
depth-1 resource `(P : Ω^{A^rel B^rel})` with systems and test state `t`. Step 2: local
operations `E₀ : A′ → A₀A₀^aux` (Alice's system `HA = A₀A₀^aux`) and `E′₀ : B′ → B₀B₀^aux`;
steps 3–4: `chain`. -/
structure Protocol (L : List Slot) (t : Slot) where
  (HA HB : Type)
  [fHA : Fintype HA]
  [dHA : DecidableEq HA]
  [fHB : Fintype HB]
  [dHB : DecidableEq HB]
  /-- Alice's first local operation `E₀ : A′ → A₀A₀^aux`. -/
  E0A : MatrixMap t.Ain HA ℂ
  /-- Bob's first local operation `E′₀ : B′ → B₀B₀^aux`. -/
  E0B : MatrixMap t.Bin HB ℂ
  hE0A : HarrowThesis.Resources.IsOperation E0A
  hE0B : HarrowThesis.Resources.IsOperation E0B
  /-- Steps 3 and 4. -/
  chain : Chain HA HB L t.Aout t.Bout

attribute [instance] Protocol.fHA Protocol.dHA Protocol.fHB Protocol.dHB

/-- The operation `P : A′B′ → AB` of `P[(N : ω)^ℓ] = (P : Ω)` (Definition 1.7). -/
noncomputable def Protocol.eval {L : List Slot} {t : Slot} (P : Protocol L t) (ops : OpList L) :
    MatrixMap t.In t.Out ℂ :=
  P.chain.eval ops ∘ₗ localMap P.E0A P.E0B

/-- **η-validity** (Definition 1.7, p. 31): `P` is η-valid on the input resource if
`‖\hat P_i(Ω) − ω_{π(i)}‖₁ ≤ η` for all `i`, for every input of the protocol that extends its test
state `Ω` (every state `ρ` on `A′B′` whose restriction to `A^rel B^rel` is `Ω`). -/
def Protocol.IsValid {L : List Slot} {t : Slot} (P : Protocol L t) (η : ℝ) (ops : OpList L) :
    Prop :=
  ∀ ρ : Matrix t.In t.In ℂ, HarrowThesis.Resources.IsDensity ρ → t.relPart ρ = t.ω →
    P.chain.ValidFrom η ops (localMap P.E0A P.E0B ρ)

/-- `L` (a depth-ℓ resource) admits an `η`-valid elementary protocol whose output is `ε`-close to
the finite resource `target` (same systems and test state):
`∃ P, P η-valid on L ∧ ‖P[L] − target‖ ≤ ε`. The protocol may use the entries of `L` in any
order (step 1 of Definition 1.7), i.e. it is a protocol on some rearrangement `L′` of `L`. -/
def Achieves (L : List FinRes) (target : FinRes) (η ε : ℝ) : Prop :=
  ∃ (L' : List FinRes) (_ : L'.Perm L) (P : Protocol (L'.map FinRes.slot) target.slot),
    P.IsValid η (OpList.ofRes L') ∧
      target.slot.dist (P.eval (OpList.ofRes L')) target.op ≤ ENNReal.ofReal ε

/-- `L` admits an `η`-valid elementary protocol whose output is exactly `target`:
`∃ P, P η-valid on L ∧ P[L] = target`. -/
def Realizes (L : List FinRes) (target : FinRes) (η : ℝ) : Prop :=
  ∃ (L' : List FinRes) (_ : L'.Perm L) (P : Protocol (L'.map FinRes.slot) target.slot),
    P.IsValid η (OpList.ofRes L') ∧ P.eval (OpList.ofRes L') = target.op

end HarrowThesis.Tradeoffs


