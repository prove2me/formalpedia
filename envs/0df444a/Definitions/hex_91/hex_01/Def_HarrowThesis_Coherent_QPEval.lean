-- Prove2me | Definitions.hex_91.hex_01.Def_HarrowThesis_Coherent_QPEval
-- name    : HarrowThesis_Coherent_QPEval
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:37:20.895266+00:00
-- url     : https://prove2.me/theorems/91011beb-75f1-5853-bc06-693b73c9136f
-- title:
--   QQ and QP evaluations of a protocol: isometric extensions, the copying operation Δ, side outputs (environments $E$, classical copies $Z$), junk of local operations
-- statement:
--   (§1.1.1, pp. 21–24; Definitions 1.12–1.14, pp. 34–35.) An **isometric (Stinespring) extension** of an operation $\mathcal M:X\to Y$ is an isometry $V:X\to YJ$ with $\mathcal M(\rho)=\operatorname{Tr}_J V\rho V^\dagger$; `stine M` is a fixed one with environment $J=X\times Y$ (every operation has one), and `dilate M` is $\rho\mapsto V\rho V^\dagger$. The **copying operation** $\Delta:X\to XX'$ is the isometry $|x\rangle\mapsto|x\rangle|x\rangle$ (p. 23: classical systems are unchanged under copying).
--
--   The entries of the depth-$\ell$ resource a protocol uses are **tagged** classical or quantum (`tagList`: the entries of $\alpha_m$ quantum, those of $\gamma_m$ classical; `tTimes`: $k$ sequential copies). Each entry is evaluated with **side outputs** kept to the end and never touched by the protocol: a classical entry $\mathcal N$ becomes $\Delta\circ\mathcal N$, its output copied into $Z_i$; a quantum entry becomes, in the **QP formalism** (`opsQP`), its isometric extension with environment $E_i$, and in the **QQ formalism** (`opsQQ`) itself. `Chain.evalS` / `Protocol.evalQQ` run the protocol of Definition 1.7 with these side outputs ($A'B'\to AB\,E\,Z$). `Chain.evalSD` / `Protocol.evalQP` run it in the QP formalism: in addition, Alice's and Bob's first and last local operations are replaced by isometric extensions, whose environments (the **junk** $J_A$, $J_B$) stay in Alice's and Bob's laboratories ($A'B'\to(AJ_A)(BJ_B)\,E\,Z$); the intermediate local operations of Definition 1.7 are isometries already.
--
--   **Formalization Note** For the noiseless classical resources of the thesis ($[c\to c]$, $[c\to c:\tau]$, $[c\,c]$), whose outputs are classical, $\Delta\circ\mathcal N$ equals the isometric extension of $\mathcal N$ with environment $Z_i$ followed by dephasing $Z_i$; $Z$ is a classical system, so this is the QP form of the classical entry. The choice of isometric extension does not affect the decoupling tests of `HarrowThesis.Coherent.Decoupled`: two extensions differ by an isometry of the environment, and trace distances are invariant under isometries.
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, §1.1.1, pp. 21–24, and Definitions 1.12–1.14, pp. 34–35

import Mathlib
import Definitions.hex_a1.hex_c0.Def_HarrowThesis_Coherent_UnitRes

/-!
# The QQ and QP evaluations of a protocol, with the classical systems copied into `Z`
(Harrow, §1.1.1 and Definitions 1.12–1.14)

Harrow, *Applications of coherent classical communication and the Schur transform to quantum
information theory*, arXiv:quant-ph/0512255v1, §1.1.1 (pp. 21–24: the QQ and QP formalisms, the
copying operation `Δ`, isometric extensions) and Definitions 1.12–1.14 (pp. 34–35).

A depth-ℓ resource used by a protocol is a list of finite resources; for decoupling, each entry is
**tagged** `true` if it belongs to the classical resource and `false` if it belongs to a quantum
resource. Evaluating a protocol with *side outputs* keeps, next to the protocol's outputs,

* for every classical entry, a copy `Z_i` of its (classical) output, made by the copying operation
  `Δ : X → XX′`, `|x⟩ ↦ |x⟩|x⟩` (p. 23: "classical systems are unchanged under the copying
  operation"); the systems `Z = (Z_i)_i` are kept to the end and never touched by the protocol;
* in the QP formalism, for every quantum entry, the environment `E_i` of an isometric
  (Stinespring) extension of its operation (p. 23: "a CPTP map `N : A → B` is referred to by its
  isometric extension `U_N : A → BE`"); in the QQ formalism nothing (`E_i` trivial).

In the QP evaluation Alice's and Bob's own local operations `E₀`, `E′₀` and the final `E_{ℓ+1}`,
`E′_{ℓ+1}` of Definition 1.7 are isometrically extended as well, and their environments (the
**junk** `J_A`, `J_B`) stay in Alice's and Bob's laboratories. (The intermediate local operations of
Definition 1.7, step (a)_i, are isometries already.)
-/

open scoped Matrix ComplexOrder MatrixMap

set_option warn.classDefReducibility false

namespace HarrowThesis.Coherent

/-! ## Isometric extensions and copying -/

/-- `V : X → Y J` is an **isometric (Stinespring) extension** of the operation `M : X → Y` with
environment `J` (p. 23): `V†V = 1` and `M(ρ) = Tr_J (V ρ V†)` for every `ρ`. -/
def IsStinespring {X Y J : Type} [Fintype X] [Fintype Y] [Fintype J] [DecidableEq X]
    (V : Matrix (Y × J) X ℂ) (M : MatrixMap X Y ℂ) : Prop :=
  Vᴴ * V = 1 ∧ ∀ ρ : Matrix X X ℂ, M ρ = HarrowThesis.Resources.ptraceSnd (V * ρ * Vᴴ)

open Classical in
/-- A fixed isometric extension of `M : X → Y` with environment `X × Y` (every quantum operation has
one: its Kraus rank is at most `|X|·|Y|`); `0` if there is none. Which extension is chosen does not
matter for decoupling: two extensions differ by an isometry on the environment, and the trace
distances of Definitions 1.13–1.14 are invariant under isometries of the quantum systems. -/
noncomputable def stine {X Y : Type} [Fintype X] [Fintype Y] (M : MatrixMap X Y ℂ) :
    Matrix (Y × (X × Y)) X ℂ :=
  if h : ∃ V : Matrix (Y × (X × Y)) X ℂ, IsStinespring V M then h.choose else 0

/-- The isometric extension `ρ ↦ V ρ V†` of `M : X → Y`, `V = stine M`, as a map `X → Y (X Y)`
whose second output is the environment. -/
noncomputable def dilate {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (M : MatrixMap X Y ℂ) : MatrixMap X (Y × (X × Y)) ℂ :=
  MatrixMap.conj (stine M)

/-- The copying isometry `Δ : X → X X′`, `|x⟩ ↦ |x⟩|x⟩` (Kraus representation `{|x⟩|x⟩⟨x|}`,
p. 23). -/
def copyIso (X : Type) [DecidableEq X] : Matrix (X × X) X ℂ :=
  fun p x => if p.1 = x ∧ p.2 = x then 1 else 0

/-- The copying operation `Δ` as a map `X → X X′` (the second output is the copy). -/
noncomputable def copyMap (X : Type) [Fintype X] [DecidableEq X] : MatrixMap X (X × X) ℂ :=
  MatrixMap.conj (copyIso X)

/-! ## Operations with side outputs and the evaluation of a chain -/

/-- Operations of a list of slots, in order, each with **side outputs** `E_i` (an environment,
quantum) and `Z_i` (a copy of classical variables): `V_i : A′_iB′_i → A_iB_i E_i Z_i`. The side
outputs are collected in `E = E_1 × ⋯` and `Z = Z_1 × ⋯`. -/
inductive OpListS : List Slot → Type → Type → Type 1
  | nil : OpListS [] Unit Unit
  | cons {s : Slot} {L : List Slot} {E Z : Type} (Ei Zi : Type) [Fintype Ei] [DecidableEq Ei]
      [Fintype Zi] [DecidableEq Zi] [Fintype E] [DecidableEq E] [Fintype Z] [DecidableEq Z]
      (V : MatrixMap s.In ((s.Out × Ei) × Zi) ℂ) (rest : OpListS L E Z) :
      OpListS (s :: L) (Ei × E) (Zi × Z)

/-- Step (b)_i with side outputs: apply `V : A′B′ → AB E_i Z_i` to the regrouped state of
`(A′ A^aux)(B′ B^aux)`, leaving `(A A^aux)(B B^aux)` and the side outputs `E_i Z_i`. -/
noncomputable def applyResS (s : Slot) (XA XB Ei Zi : Type) [Fintype XA] [DecidableEq XA]
    [Fintype XB] [DecidableEq XB] [Fintype Ei] [Fintype Zi]
    (V : MatrixMap s.In ((s.Out × Ei) × Zi) ℂ) :
    MatrixMap ((s.Ain × XA) × (s.Bin × XB)) (((s.Aout × XA) × (s.Bout × XB)) × (Ei × Zi)) ℂ :=
  MatrixMap.submatrix ℂ (fun q : ((s.Aout × XA) × (s.Bout × XB)) × (Ei × Zi) =>
      ((((q.1.1.1, q.1.2.1), q.2.1), q.2.2), (q.1.1.2, q.1.2.2))) ∘ₗ
    (V ⊗ₖₘ MatrixMap.id (XA × XB) ℂ) ∘ₗ
    MatrixMap.submatrix ℂ (Equiv.prodProdProdComm s.Ain XA s.Bin XB).symm

/-- **QQ evaluation with side outputs** of a chain (steps 3–4 of Definition 1.7): as `Chain.eval`,
but every resource operation carries its side outputs `E_i Z_i` to the end untouched. -/
noncomputable def Chain.evalS {OA OB : Type} [Fintype OA] [Fintype OB] :
    {HA HB : Type} → {L : List Slot} → {E Z : Type} →
    Chain HA HB L OA OB → OpListS L E Z → MatrixMap (HA × HB) ((OA × OB) × (E × Z)) ℂ
  | _, _, _, _, _, Chain.done EA EB _ _, OpListS.nil =>
      MatrixMap.submatrix ℂ (fun q : (OA × OB) × (Unit × Unit) => q.1) ∘ₗ localMap EA EB
  | _, _, _, _, _, Chain.step s XA XB EA EB _ _ rest, OpListS.cons Ei Zi V ops =>
      MatrixMap.submatrix ℂ (fun q => ((q.1, (q.2.1.2, q.2.2.2)), (q.2.1.1, q.2.2.1))) ∘ₗ
        (Chain.evalS rest ops ⊗ₖₘ MatrixMap.id (Ei × Zi) ℂ) ∘ₗ
        applyResS s XA XB Ei Zi V ∘ₗ localMap EA EB

/-- Alice's junk of the final local operation `E_{ℓ+1} : H_A → O_A` of a chain: the environment
`H_A × O_A` of its isometric extension `stine`. -/
def Chain.JA : {HA HB : Type} → {L : List Slot} → {OA OB : Type} → Chain HA HB L OA OB → Type
  | _, _, _, _, _, @Chain.done HA _ OA _ _ _ _ _ _ _ _ _ _ _ => HA × OA
  | _, _, _, _, _, Chain.step _ _ _ _ _ _ _ rest => Chain.JA rest

/-- Bob's junk of the final local operation `E′_{ℓ+1} : H_B → O_B` of a chain. -/
def Chain.JB : {HA HB : Type} → {L : List Slot} → {OA OB : Type} → Chain HA HB L OA OB → Type
  | _, _, _, _, _, @Chain.done _ HB _ OB _ _ _ _ _ _ _ _ _ _ => HB × OB
  | _, _, _, _, _, Chain.step _ _ _ _ _ _ _ rest => Chain.JB rest

/-- `Fintype` instance of Alice's final junk. -/
def Chain.fintypeJA : {HA HB : Type} → {L : List Slot} → {OA OB : Type} →
    (c : Chain HA HB L OA OB) → Fintype c.JA
  | _, _, _, _, _, @Chain.done _ _ _ _ i1 _ _ _ i5 _ _ _ _ _ => @instFintypeProd _ _ i1 i5
  | _, _, _, _, _, Chain.step _ _ _ _ _ _ _ rest => Chain.fintypeJA rest

/-- `Fintype` instance of Bob's final junk. -/
def Chain.fintypeJB : {HA HB : Type} → {L : List Slot} → {OA OB : Type} →
    (c : Chain HA HB L OA OB) → Fintype c.JB
  | _, _, _, _, _, @Chain.done _ _ _ _ _ _ i3 _ _ i6 _ _ _ _ => @instFintypeProd _ _ i3 i6
  | _, _, _, _, _, Chain.step _ _ _ _ _ _ _ rest => Chain.fintypeJB rest

attribute [instance] Chain.fintypeJA Chain.fintypeJB

/-- **QP evaluation with side outputs** of a chain: as `Chain.evalS`, but the final local
operations `E_{ℓ+1}`, `E′_{ℓ+1}` are replaced by their isometric extensions, whose environments
(the junk `J_A`, `J_B`) stay with Alice and Bob. -/
noncomputable def Chain.evalSD {OA OB : Type} [Fintype OA] [Fintype OB] [DecidableEq OA]
    [DecidableEq OB] :
    {HA HB : Type} → {L : List Slot} → {E Z : Type} →
    (c : Chain HA HB L OA OB) → OpListS L E Z →
      MatrixMap (HA × HB) (((OA × c.JA) × (OB × c.JB)) × (E × Z)) ℂ
  | _, _, _, _, _, Chain.done EA EB _ _, OpListS.nil =>
      MatrixMap.submatrix ℂ (fun q => q.1) ∘ₗ localMap (dilate EA) (dilate EB)
  | _, _, _, _, _, Chain.step s XA XB EA EB _ _ rest, OpListS.cons Ei Zi V ops =>
      MatrixMap.submatrix ℂ (fun q => ((q.1, (q.2.1.2, q.2.2.2)), (q.2.1.1, q.2.2.1))) ∘ₗ
        (Chain.evalSD rest ops ⊗ₖₘ MatrixMap.id (Ei × Zi) ℂ) ∘ₗ
        applyResS s XA XB Ei Zi V ∘ₗ localMap EA EB

/-- **QQ evaluation** `P′` of a protocol with side outputs (Definition 1.12: the modified protocol
that retains `Z` in the final state): `A′B′ → A B E Z`. -/
noncomputable def Protocol.evalQQ {L : List Slot} {t : Slot} {E Z : Type} [Fintype E]
    [DecidableEq E] [Fintype Z] [DecidableEq Z] (P : Protocol L t)
    (ops : OpListS L E Z) : MatrixMap t.In ((t.Aout × t.Bout) × (E × Z)) ℂ :=
  P.chain.evalS ops ∘ₗ localMap P.E0A P.E0B

/-- Alice's junk in the QP evaluation of a protocol: the environment `A′ × H_A` of her first
operation `E₀` and the junk of her final operation. -/
abbrev Protocol.JunkA {L : List Slot} {t : Slot} (P : Protocol L t) : Type :=
  (t.Ain × P.HA) × P.chain.JA

/-- Bob's junk in the QP evaluation of a protocol. -/
abbrev Protocol.JunkB {L : List Slot} {t : Slot} (P : Protocol L t) : Type :=
  (t.Bin × P.HB) × P.chain.JB

/-- **QP evaluation** of a protocol with side outputs (Definitions 1.13–1.14: all channels and all
local operations isometrically extended): `A′B′ → (A J_A)(B J_B) E Z`. -/
noncomputable def Protocol.evalQP {L : List Slot} {t : Slot} {E Z : Type} [Fintype E]
    [DecidableEq E] [Fintype Z] [DecidableEq Z] (P : Protocol L t)
    (ops : OpListS L E Z) :
    MatrixMap t.In (((t.Aout × P.JunkA) × (t.Bout × P.JunkB)) × (E × Z)) ℂ :=
  MatrixMap.submatrix ℂ
      (fun q : ((t.Aout × P.JunkA) × (t.Bout × P.JunkB)) × (E × Z) =>
        ((((q.1.1.1, q.1.1.2.2), (q.1.2.1, q.1.2.2.2)), q.2), (q.1.1.2.1, q.1.2.2.1))) ∘ₗ
    (P.chain.evalSD ops ⊗ₖₘ MatrixMap.id ((t.Ain × P.HA) × (t.Bin × P.HB)) ℂ) ∘ₗ
    MatrixMap.submatrix ℂ
      (fun q : (P.HA × P.HB) × ((t.Ain × P.HA) × (t.Bin × P.HB)) =>
        ((q.1.1, q.2.1), (q.1.2, q.2.2))) ∘ₗ
    localMap (dilate P.E0A) (dilate P.E0B)

/-! ## Tagged resource lists -/

/-- An entry of a depth-ℓ resource used by a protocol, tagged `true` if it belongs to the classical
resource and `false` if it belongs to a quantum resource. -/
abbrev TRes : Type 1 := FinRes × Bool

/-- `(α_m, γ_m)` with the entries of the quantum resource `α_m` tagged `false` and those of the
classical resource `γ_m` tagged `true`. -/
def tagList (Lq Lc : List FinRes) : List TRes :=
  Lq.map (fun r => (r, false)) ++ Lc.map (fun r => (r, true))

/-- `k` sequential copies of a tagged list (as `listTimes`). -/
def tTimes (L : List TRes) (k : ℕ) : List TRes :=
  (List.replicate k L).flatten

/-- Environments of the quantum entries in the QP formalism (`In × Out` for each). -/
def sideEQP : List TRes → Type
  | [] => Unit
  | (r, false) :: L => (r.slot.In × r.slot.Out) × sideEQP L
  | (_, true) :: L => Unit × sideEQP L

/-- No environments are kept in the QQ formalism. -/
def sideEQQ : List TRes → Type
  | [] => Unit
  | _ :: L => Unit × sideEQQ L

/-- The copies `Z_i` of the outputs of the classical entries. -/
def sideZ : List TRes → Type
  | [] => Unit
  | (_, false) :: L => Unit × sideZ L
  | (r, true) :: L => r.slot.Out × sideZ L

/-- `Fintype` instance of `sideEQP`. -/
def fintypeSideEQP : (L : List TRes) → Fintype (sideEQP L)
  | [] => inferInstanceAs (Fintype Unit)
  | (r, false) :: L =>
      @instFintypeProd (r.slot.In × r.slot.Out) (sideEQP L) inferInstance (fintypeSideEQP L)
  | (_, true) :: L => @instFintypeProd Unit (sideEQP L) inferInstance (fintypeSideEQP L)

/-- `DecidableEq` instance of `sideEQP`. -/
def decEqSideEQP : (L : List TRes) → DecidableEq (sideEQP L)
  | [] => inferInstanceAs (DecidableEq Unit)
  | (r, false) :: L =>
      @instDecidableEqProd (r.slot.In × r.slot.Out) (sideEQP L) inferInstance (decEqSideEQP L)
  | (_, true) :: L => @instDecidableEqProd Unit (sideEQP L) inferInstance (decEqSideEQP L)

/-- `Fintype` instance of `sideEQQ`. -/
def fintypeSideEQQ : (L : List TRes) → Fintype (sideEQQ L)
  | [] => inferInstanceAs (Fintype Unit)
  | _ :: L => @instFintypeProd Unit (sideEQQ L) inferInstance (fintypeSideEQQ L)

/-- `DecidableEq` instance of `sideEQQ`. -/
def decEqSideEQQ : (L : List TRes) → DecidableEq (sideEQQ L)
  | [] => inferInstanceAs (DecidableEq Unit)
  | _ :: L => @instDecidableEqProd Unit (sideEQQ L) inferInstance (decEqSideEQQ L)

/-- `Fintype` instance of `sideZ`. -/
def fintypeSideZ : (L : List TRes) → Fintype (sideZ L)
  | [] => inferInstanceAs (Fintype Unit)
  | (_, false) :: L => @instFintypeProd Unit (sideZ L) inferInstance (fintypeSideZ L)
  | (r, true) :: L => @instFintypeProd r.slot.Out (sideZ L) inferInstance (fintypeSideZ L)

/-- `DecidableEq` instance of `sideZ`. -/
def decEqSideZ : (L : List TRes) → DecidableEq (sideZ L)
  | [] => inferInstanceAs (DecidableEq Unit)
  | (_, false) :: L => @instDecidableEqProd Unit (sideZ L) inferInstance (decEqSideZ L)
  | (r, true) :: L => @instDecidableEqProd r.slot.Out (sideZ L) inferInstance (decEqSideZ L)

attribute [instance] fintypeSideEQP decEqSideEQP fintypeSideEQQ decEqSideEQQ fintypeSideZ
  decEqSideZ

/-- The operations of a tagged list in the **QP formalism**: a quantum entry `(N, false)` is its
isometric extension `N ↦ V_N ρ V_N†` with environment `E_i`; a classical entry `(N, true)` is
`Δ ∘ N`, its output copied into `Z_i`. (For the noiseless classical resources of the thesis, whose
outputs are classical, `Δ ∘ N` is the isometric extension of `N` with environment `Z_i`, followed
by dephasing the copy `Z_i`, which is classical.) -/
noncomputable def opsQP : (L : List TRes) →
    OpListS ((L.map Prod.fst).map FinRes.slot) (sideEQP L) (sideZ L)
  | [] => OpListS.nil
  | (r, false) :: L =>
      OpListS.cons (r.slot.In × r.slot.Out) Unit
        (MatrixMap.submatrix ℂ (fun q : (r.slot.Out × (r.slot.In × r.slot.Out)) × Unit => q.1) ∘ₗ
          dilate r.op) (opsQP L)
  | (r, true) :: L =>
      OpListS.cons Unit r.slot.Out
        (MatrixMap.submatrix ℂ (fun q : (r.slot.Out × Unit) × r.slot.Out => (q.1.1, q.2)) ∘ₗ
          copyMap r.slot.Out ∘ₗ r.op) (opsQP L)

/-- The operations of a tagged list in the **QQ formalism**: a quantum entry is its operation, a
classical entry `(N, true)` is `Δ ∘ N`, its output copied into `Z_i`. -/
noncomputable def opsQQ : (L : List TRes) →
    OpListS ((L.map Prod.fst).map FinRes.slot) (sideEQQ L) (sideZ L)
  | [] => OpListS.nil
  | (r, false) :: L =>
      OpListS.cons Unit Unit
        (MatrixMap.submatrix ℂ (fun q : (r.slot.Out × Unit) × Unit => q.1.1) ∘ₗ r.op) (opsQQ L)
  | (r, true) :: L =>
      OpListS.cons Unit r.slot.Out
        (MatrixMap.submatrix ℂ (fun q : (r.slot.Out × Unit) × r.slot.Out => (q.1.1, q.2)) ∘ₗ
          copyMap r.slot.Out ∘ₗ r.op) (opsQQ L)

end HarrowThesis.Coherent


