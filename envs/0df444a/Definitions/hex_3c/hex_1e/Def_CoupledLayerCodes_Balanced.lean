-- Prove2me | Definitions.hex_3c.hex_1e.Def_CoupledLayerCodes_Balanced
-- name    : CoupledLayerCodes_Balanced
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:41:25.669969+00:00
-- url     : https://prove2.me/theorems/3c1e5291-d632-5996-8a13-1d0b7771cb81
-- title:
--   The balanced coupled-layer code (Sec. VII, Eq. (11))
-- statement:
--   **Balanced coupled-layer data** (pp. 24–25): a stabilizer code $\mathcal H=\langle h_t\rangle$ on $Q_1$ and a code $\mathcal F=\langle f_s\rangle$ on $Q_2$ of pure-type stabilizers $f_s$ (type $\tau(f_s)$), a group $G$ acting from the right on $\mathcal H$ and from the left on $\mathcal F$, freely permuting qubits and stabilizers, with a common onsite Clifford ($\mathcal U_g(O)_{q_1\cdot g}=U_g^\dagger O_{q_1}U_g$, $f\mapsto\bar U_gf\bar U_g^\dagger$, $U_gU_h=U_{gh}$); representatives $\tilde q_2$ of $G\backslash Q_2$ and $\tilde f$ of $G\backslash\mathcal F$ with $q_2=g_{q_2}\cdot\tilde q_2$, $f=\mathcal U_{g_f}(\tilde f)$; and for each $\tilde f$ excitations $e(\tilde f)$ of type $\tau(\tilde f)$ (non-identity, mutually disjoint supports, freely permuted by $G$), an auxiliary system $Q^{(\tilde f)}$ and an algebra-preserving map $\Gamma^{(\tilde f)}$ on $\mathcal A^{(\tilde f)}=\langle h_t,e(\tilde f)\rangle$. The code lives on $(Q_1\otimes(G\backslash Q_2))\oplus(\bigoplus_{\tilde f}Q^{(\tilde f)})$ with $\mathcal S_0=\langle h_t^{(\tilde q_2)},\Gamma^{(\tilde f)}(h_t)\rangle$,
--   $$A(e,\tilde f)=\Gamma^{(\tilde f)}(e)\prod_{q_2\in\tilde f}\mathcal U_{g_{q_2}}(e^{(\tilde q_2)})\quad(11),\qquad B(h_t,\tilde q_2)=h_t^{(\tilde q_2)}\prod_{f\ni\tilde q_2}\Gamma^{(\tilde f)}(\mathcal U_{g_f}(h_t)),$$
--   and stabilizer group $\langle A(e,\tilde f),B(h_t,\tilde q)\rangle$. Appendix C: the layer terms $\mathcal U_{g_{q_2}}(e^{(\tilde q_2)})$, the layer part of $A$, and the set $\mathcal K$ of Lemma 6. Also the instance of p. 26 (CSS codes with an e − m symmetry, single-Pauli excitations, gauging maps).
--
--   **Formalization Note** `BCLData` (data; `IsValid` separate) with `A`, `B`, `S0`, `ASet`, `BSet`, `switched`, `group`; `termE`, `layerA`, `lemma6K`, `IsExcFamily`, `emToBCL`, `emBCLQubitMap`. The generators of $\mathcal H$ and $\mathcal F$ are $G$-indexed families ($h_{t\cdot g}=\mathcal U_g(h_t)$), so that $\Gamma^{(\tilde f)}(\mathcal U_{g_f}(h_t))=\Gamma^{(\tilde f)}(h_{t\cdot g_f})$ is defined.
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Sec. VII pp. 24-26, Appendix C pp. 37-42

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_bb.hex_f4.Def_CoupledLayerCodes_Cells

/-!
The balanced coupled-layer code (Sec. VII, Eq. (11)) and the objects of Appendix C (the layer
terms of the code-switching operators `A(e, f̃)`, the pair set `𝒦` of Lemma 6), together with the
reduction of the e − m balanced product to a balanced coupled-layer code (Sec. VII, p. 26)
(Zhang, Wei, Tantivasadakarn, *Coupled-Layer Codes: Beyond Quantum Product Constructions*,
arXiv:2608.10069v1, pp. 24–26, 37–42).
-/

noncomputable section

open Classical

namespace CoupledLayerCodes

variable {G : Type} [Group G]

/-! ### Layer terms (Eq. (11) and Appendix C) -/

section Layer

variable {Q1 Q2 : Type} (act1 : Q1 → G → Q1) (act2 : G → Q2 → Q2) (c : G → Cliff1)
  (rep2 : Q2 → Q2) (elt2 : Q2 → G)

/-- The term `𝒰_{g_{q₂}}(e^{(q̃₂)})` of `A(e, f̃)` for `q₂ ∈ f̃` (Eq. (11), p. 25): the excitation `e`
transformed by the right action of `g_{q₂}` (`(𝒰_g(O))_{q·g} = U_g† O_q U_g`), placed in the layer
`q̃₂ = rep₂ q₂` (where `q₂ = g_{q₂} · q̃₂`). -/
def termE (e : Pauli Q1) (q2 : Q2) : Pauli (Q1 × Q2) :=
  relabel (fun q1 => (q1, rep2 q2)) (actR act1 c (elt2 q2) e)

/-- The layer part `∏_{q₂ ∈ f̃} 𝒰_{g_{q₂}}(e^{(q̃₂)})` of `A(e, f̃)` (Eq. (11)), for the stabilizer
`f̃` of `ℱ` given as a Pauli operator on `Q₂`. -/
def layerA (e : Pauli Q1) (F : Pauli Q2) : Pauli (Q1 × Q2) :=
  ∑ q2 ∈ F.support, termE act1 c rep2 elt2 e q2

/-- The set `𝒦 = {(q₂, g · q₂) ∈ f̃' × f̃ | Supp(e') ∩ Supp(𝒰_g(e)) ≠ ∅}` of Lemma 6 (p. 40), with
the group element `g` made explicit. -/
def lemma6K (e e' : Pauli Q1) (F F' : Pauli Q2) : Set (Q2 × Q2) :=
  {p | p.1 ∈ F'.support ∧ p.2 ∈ F.support ∧
    ∃ g, p.2 = act2 g p.1 ∧ ((e'.support ∩ (actR act1 c g e).support).Nonempty)}

end Layer

/-- The hypotheses on a family of excitations `e(f̃)` (p. 24–25): each is a non-identity operator,
their supports are pairwise disjoint, and the family of supports is permuted by `G` (the image of a
support under `g` is again a support) freely (`Supp(e) · g = Supp(e)` only for `g = 1`). -/
def IsExcFamily {Q1 I : Type} (act1 : Q1 → G → Q1) (E : I → Pauli Q1) : Prop :=
  (∀ i, (E i).support.Nonempty) ∧
    (∀ i j, i ≠ j → Disjoint (E i).support (E j).support) ∧
    (∀ i g, ∃ j, (E j).support = (E i).support.image (fun q => act1 q g)) ∧
    ∀ i g, (E i).support.image (fun q => act1 q g) = (E i).support → g = 1

/-! ### The balanced coupled-layer code (Sec. VII) -/

/-- The data of the balanced coupled-layer construction (Sec. VII, pp. 24–25).
* `ℋ = ⟨h_t⟩` on `Q₁`, with a right `G`-action on qubits (`act1`) and on the generator labels
  (`actT`); `ℱ = ⟨f_s⟩` on `Q₂`, each `f_s` of pure Pauli type `τ s`, with a left `G`-action on
  qubits (`act2`) and on the labels (`actS`); `c g : O ↦ U_g† O U_g` is the common onsite Clifford.
* `(rep2, elt2)` are the qubit representatives `q̃₂` with `q₂ = g_{q₂} · q̃₂`, `(repS, eltS)` the
  stabilizer representatives `f̃` with `f = 𝒰_{g_f}(f̃)`.
* For each representative `f̃ = s`: excitations `e s i` (`i ∈ E s`) of type `τ s`, the auxiliary
  system `Qa s = Q^{(f̃)}`, and the algebra-preserving map `Γ s` on the generators `h_t`, `e s i` of
  `𝒜^{(f̃)} = ⟨h_t, e(f̃)⟩`.
* `nbr q` is the finite set of stabilizers of `ℱ` containing the qubit `q` (`f ∋ q`).
Validity is `BCLData.IsValid`. -/
structure BCLData (G Q1 Q2 T S : Type) [Group G] where
  /-- the right action on the qubits of `ℋ` -/
  act1 : Q1 → G → Q1
  /-- the left action on the qubits of `ℱ` -/
  act2 : G → Q2 → Q2
  /-- the onsite Clifford, `c g : O ↦ U_g† O U_g` -/
  c : G → Cliff1
  /-- the generators of `ℋ` -/
  h : T → Pauli Q1
  /-- the right action on the generators of `ℋ` -/
  actT : T → G → T
  /-- the generators of `ℱ` -/
  f : S → Pauli Q2
  /-- the left action on the generators of `ℱ` -/
  actS : G → S → S
  /-- the Pauli type of each `f_s` -/
  τ : S → PauliType
  /-- qubit representatives `q̃₂` -/
  rep2 : Q2 → Q2
  /-- `g_{q₂}` with `q₂ = g_{q₂} · q̃₂` -/
  elt2 : Q2 → G
  /-- stabilizer representatives `f̃` -/
  repS : S → S
  /-- `g_f` with `f = 𝒰_{g_f}(f̃)` -/
  eltS : S → G
  /-- the index sets `ℰ^{(f̃)}` of the excitations -/
  E : S → Type
  /-- the excitations `e(f̃)` -/
  e : (s : S) → E s → Pauli Q1
  /-- the auxiliary systems `Q^{(f̃)}` -/
  Qa : S → Type
  /-- the algebra-preserving maps `Γ^{(f̃)}` on the generators `h_t` (left) and `e(f̃)` (right) -/
  Γ : (s : S) → T ⊕ E s → Pauli (Qa s)
  /-- the stabilizers of `ℱ` containing a qubit -/
  nbr : Q2 → Finset S

namespace BCLData

variable {Q1 Q2 T S : Type} (D : BCLData G Q1 Q2 T S)

/-- The hypotheses of Sec. VII (pp. 24–25): actions (right on `ℋ`, left on `ℱ`) that are free on the
qubits and on the stabilizers of `ℱ`, a common onsite Clifford with `U_g U_h = U_{gh}`, commuting
generators of `ℋ` and of `ℱ` that are permuted by the total actions (`h_{t·g} = 𝒰_g(h_t)`,
`f_{g·s} = 𝒰_g(f_s)`), pure Pauli types for `ℱ`, valid choices of representatives, and, for every
representative `f̃`: excitations of type `τ(f̃)` forming an `IsExcFamily`, and a
commutation-preserving `Γ^{(f̃)}`. `nbr q` lists the stabilizers containing `q`. -/
def IsValid : Prop :=
  IsRightAction D.act1 ∧ IsLeftAction D.act2 ∧ IsRightAction D.actT ∧ IsLeftAction D.actS ∧
  IsCliffRep D.c ∧ IsFreeRight D.act1 ∧ IsFreeLeft D.act2 ∧ IsFreeLeft D.actS ∧
  PairwiseCommute D.h ∧ PairwiseCommute D.f ∧
  (∀ t g, D.h (D.actT t g) = actR D.act1 D.c g (D.h t)) ∧
  (∀ g s, D.f (D.actS g s) = actL D.act2 D.c g (D.f s)) ∧
  (∀ s, IsPureType (D.τ s) (D.f s)) ∧
  IsLeftSection D.act2 D.rep2 D.elt2 ∧ IsLeftSection D.actS D.repS D.eltS ∧
  (∀ q s, s ∈ D.nbr q ↔ q ∈ (D.f s).support) ∧
  ∀ s, D.repS s = s →
    (∀ i, IsPureType (D.τ s) (D.e s i)) ∧ IsExcFamily D.act1 (D.e s) ∧
      IsCommPreserving (Sum.elim D.h (D.e s)) (D.Γ s)

/-- The total Hilbert space `(Q₁ ⊗ (G\Q₂)) ⊕ (⊕_{f̃} Q^{(f̃)})` (p. 25); only the layers labelled by
representatives `q̃₂` and the auxiliary systems of representatives `f̃` are used. -/
abbrev Qubit : Type := (Q1 × Q2) ⊕ (Σ s, D.Qa s)

/-- The layer embedding `Q₁ ⊗ Q₂ → Qubit`. -/
def layerEmb (P : Pauli (Q1 × Q2)) : Pauli D.Qubit := relabel Sum.inl P

/-- An operator on `Q^{(s)}` in the auxiliary system of `s`. -/
def aux (s : S) (P : Pauli (D.Qa s)) : Pauli D.Qubit := relabel (fun x => Sum.inr ⟨s, x⟩) P

/-- The stacked group `𝒮₀ = ⟨h_t^{(q̃₂)}, Γ^{(f̃)}(h_t)⟩` (p. 25). -/
def S0 : Submodule (ZMod 2) (Pauli D.Qubit) :=
  Submodule.span (ZMod 2)
    ({P | ∃ t q, D.rep2 q = q ∧ P = D.layerEmb (layerAt q (D.h t))} ∪
      {P | ∃ s t, D.repS s = s ∧ P = D.aux s (D.Γ s (Sum.inl t))})

/-- The code-switching term `A(e, f̃) := Γ^{(f̃)}(e) ∏_{q₂ ∈ f̃} 𝒰_{g_{q₂}}(e^{(q̃₂)})` (Eq. (11), p. 25). -/
def A (s : S) (i : D.E s) : Pauli D.Qubit :=
  D.aux s (D.Γ s (Sum.inr i)) + D.layerEmb (layerA D.act1 D.c D.rep2 D.elt2 (D.e s i) (D.f s))

/-- The kept term `B(h_t, q̃₂) := h_t^{(q̃₂)} ∏_{f ∋ q̃₂} Γ^{(f̃)}(𝒰_{g_f}(h_t))` (p. 25), where the product
runs over all stabilizers `f` of `ℱ` containing `q̃₂`, `f̃` is the representative of `f`, and
`𝒰_{g_f}(h_t) = h_{t·g_f}`. -/
def B (t : T) (q : Q2) : Pauli D.Qubit :=
  D.layerEmb (layerAt q (D.h t)) +
    ∑ s ∈ D.nbr q, D.aux (D.repS s) (D.Γ (D.repS s) (Sum.inl (D.actT t (D.eltS s))))

/-- The code-switching terms `A(e, f̃)` over all representatives `f̃` and `e ∈ ℰ^{(f̃)}`. -/
def ASet : Set (Pauli D.Qubit) := {P | ∃ s i, D.repS s = s ∧ P = D.A s i}

/-- The kept terms `B(h_t, q̃₂)` over all `t` and qubit representatives `q̃₂`. -/
def BSet : Set (Pauli D.Qubit) := {P | ∃ t q, D.rep2 q = q ∧ P = D.B t q}

/-- The stabilizer group after code switching from `𝒮₀` with the terms `A(e, f̃)`. -/
def switched : Submodule (ZMod 2) (Pauli D.Qubit) := codeSwitch D.S0 D.ASet

/-- The stabilizer group of the balanced coupled-layer code, `⟨A(e, f̃), B(h_t, q̃)⟩` (p. 25). -/
def group : Submodule (ZMod 2) (Pauli D.Qubit) := Submodule.span (ZMod 2) (D.ASet ∪ D.BSet)

end BCLData

/-! ### The e − m balanced product as a balanced coupled-layer code (Sec. VII, p. 26) -/

section EmInstance

variable {C1 C2 : Type}

/-- The Pauli type of a stabilizer cell of `CSS₂` (X for X-stabilizers, Z otherwise). -/
def cellType (K : CellCx C2) (s : C2) : PauliType := if K.deg s = -1 then .X else .Z

/-- The balanced coupled-layer data of p. 26: `ℋ = CSS₁`, `ℱ = CSS₂` (generators labelled by the
cells, the identity on qubit cells), the actions of an e − m symmetry with `U_g = h^{γ(g)}`, one set
of representatives `(rep₂, elt₂)` for the qubits and stabilizers of `CSS₂`, single-Pauli
excitations `e(f̃) = {P_{q₁}}` of the type of `f̃`, and for every `f̃` the gauging map on the auxiliary
qubits labelled by the cells of `CSS₁`: for an X-type `f̃`, `Γ(X_{q₁}) = ∏_{b₁ ∋ q₁} X_{b₁}`,
`Γ(b₁) = Z_{b₁}`, `Γ(a₁) = 1`; for a Z-type `f̃`, `Γ(Z_{q₁}) = ∏_{a₁ ∋ q₁} Z_{a₁}`, `Γ(a₁) = X_{a₁}`,
`Γ(b₁) = 1`. -/
def emToBCL (K1 : CellCx C1) (K2 : CellCx C2) (act1 : C1 → G → C1) (act2 : G → C2 → C2)
    (γ : G →* Multiplicative (ZMod 2)) (rep2 : C2 → C2) (elt2 : C2 → G) :
    BCLData G C1 C2 C1 C2 where
  act1 := act1
  act2 := act2
  c := emCliff γ
  h := K1.stab
  actT := act1
  f := K2.stab
  actS := act2
  τ := cellType K2
  rep2 := rep2
  elt2 := elt2
  repS := rep2
  eltS := elt2
  E _ := C1
  e s q1 := pauliAt (cellType K2 s) q1
  Qa _ := C1
  Γ s x :=
    if K2.deg s = -1 then
      match x with
      | .inl t => if K1.deg t = 1 then pauliAt .Z t else 0
      | .inr q1 => Xop (K1.cob q1)
    else
      match x with
      | .inl t => if K1.deg t = -1 then pauliAt .X t else 0
      | .inr q1 => Zop (K1.bd q1)
  nbr q := if K2.deg q = 0 then (K2.cob q).support ∪ (K2.bd q).support else ∅

/-- The identification of the qubits `(C₁ × C₂) ⊕ (⊕_{f̃} C₁)` of the balanced coupled-layer code with
the qubits `C₁ × C₂` of the coupled-layer construction of Sec. VI A (an auxiliary qubit `x` of
`f̃` is the qubit `x ⊗ f̃`). -/
def emBCLQubitMap (K1 : CellCx C1) (K2 : CellCx C2) (act1 : C1 → G → C1) (act2 : G → C2 → C2)
    (γ : G →* Multiplicative (ZMod 2)) (rep2 : C2 → C2) (elt2 : C2 → G) :
    (emToBCL K1 K2 act1 act2 γ rep2 elt2).Qubit → C1 × C2
  | .inl p => p
  | .inr ⟨s, x⟩ => (x, s)

end EmInstance

end CoupledLayerCodes

end


