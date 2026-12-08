-- Prove2me | Definitions.hex_bb.hex_f4.Def_CoupledLayerCodes_Cells
-- name    : CoupledLayerCodes_Cells
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:39:51.936554+00:00
-- url     : https://prove2.me/theorems/bbf4f0b1-f057-588a-a3d5-b0f7bea6e940
-- title:
--   CSS codes as cell complexes, e − m symmetries, the e − m balanced product, symplectic doubling and the lattice examples
-- statement:
--   A CSS code is presented by its **cells**: X-stabilizers (degree $-1$), qubits ($0$) and Z-stabilizers ($+1$), with coboundary ($\delta(a)$, $d^T(q)$) and boundary ($d(b)$, $\delta^T(q)$); the stabilizer of a cell is $X(\delta(a))$ or $Z(d(b))$. The **tensor product** has cells $C_1\times C_2$, degree $\deg x+\deg y$ and $\delta(x\otimes y)=\delta x\otimes y+x\otimes\delta y$ (p. 2); the **dual** $\mathrm{CSS}^\vee$ reverses degrees; the **symplectic double** $\omega(\mathrm{CSS})$ (p. 34, (B3)) has cells $C\times\mathbb Z_2$, copy $0$ being $\mathrm{CSS}$ and copy $1$ being $\mathrm{CSS}^\vee$. A right (left) **e − m symmetry** (pp. 17–18) is a free action on the cells with $U_g=h^{\gamma(g)}$, degrees kept or reversed according to $\gamma(g)$, and stabilizers permuted by the total action. The induced action on the tensor product is $(x\otimes y)\cdot g=x\cdot g\otimes g^{-1}\cdot y$, with representatives built from those of $\mathrm{CSS}_2$; the **e − m balanced product** $\mathrm{CSS}_1\boxtimes_{e-m}\mathrm{CSS}_2$ is the quotient (Eq. (10)) of the tensor product stabilizers. Sec. VI A: the terms $\alpha(q_1,\tilde s_a)$, $\beta(q_1,\tilde s_b)$, $\xi(a_1,\tilde q_2)$, $\zeta(b_1,\tilde q_2)$ and $\mathcal S_0$ of p. 18. Appendix B: $\omega_X(s)=\prod_{q\in s_X}X_{q(0)}\prod_{q\in s_Z}X_{q(1)}$, $\omega_Z(s)=\prod_{q\in s_X}Z_{q(1)}\prod_{q\in s_Z}Z_{q(0)}$, the induced action $q(a)\cdot g=(q\cdot g)(a+\gamma(g))$ and its representatives, isomorphisms of codes (bijections of qubits and stabilizers carrying stabilizers to stabilizers), direct sums and doubled families.
--
--   Lattice examples: the 2D **toric code** in doubled coordinates on $\mathbb Z^2$ with its e − m duality (translation by $(1,-1)$ followed by $h$) and representatives along the x-axis, and $Y_iY_{i+1}$ (pp. 17–18); the **rotated slanted toric code** $s_{(w,z)}$ on the vertices of $\mathbb Z^2$ (Z-type for $w$ even, X-type for $w$ odd, support $(w-1,z),(w,z),(w,z+1),(w+1,z+1)$) with the translation $w\mapsto w+1$ and representatives $(0,z)$, and the terms $\beta$, $\xi$, $\zeta$ of the **3D fermionic toric code** on the cubic lattice, transcribed from the pictures on p. 19; the Ising chains $\mathrm{Ising}(2;X)$, $\mathrm{Ising}(n+1;Z)$ and $\mathrm{TC}^{(n)}=\mathrm{Ising}(2;X)\otimes\mathrm{Ising}(n+1;Z)$ with the generator of its e − m symmetry (pp. 21–22).
--
--   **Formalization Note** `CellCx` (data; `IsValid` separate), `stab`, `dual`, `tensor`, `sum`, `double`, `Iso`, `IsEmSymR`, `IsEmSymL`, `prodAct`, `prodRep`, `prodElt`, `emBal`, `emAlpha`, `emBeta`, `emXi`, `emZeta`, `emS0`, `omegaX`, `omegaZ`, `dblAct`, `dblRep`, `CodeIso`, `quotFamily`, `doubledFamily`, `toricCode`, `tcAct`, `yyStab`, `slantTC`, `fermBeta`, `fermXi`, `fermZeta`, `fermionicTC`, `tcN`, `tcNGen`. Lattices with $G=\mathbb Z$ are infinite.
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Secs. V-VI pp. 17-22, Appendix B pp. 33-37

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient

/-!
CSS codes as graded cell complexes (X-checks in degree `−1`, qubits in degree `0`, Z-checks in
degree `1`), their tensor products, duals and symplectic doubles, e − m symmetries, the e − m
balanced product (Sec. VI) and its coupled-layer construction (Sec. VI A), the symplectic double
of Pauli operators and its induced action (Appendix B), isomorphisms of codes, and the lattice
examples: the 2D toric code with its e − m duality (Sec. V), the rotated slanted toric code and
the 3D fermionic toric code (Sec. VI B 1), and `TC^{(n)}` (Sec. VI C)
(Zhang, Wei, Tantivasadakarn, *Coupled-Layer Codes: Beyond Quantum Product Constructions*,
arXiv:2608.10069v1, pp. 17–22, 33–37).
-/

noncomputable section

open Classical

namespace CoupledLayerCodes

/-! ### Graded cell complexes -/

/-- A CSS code presented by its cells (p. 2): a cell `c` is an X-stabilizer (`deg c = −1`), a qubit
(`deg c = 0`) or a Z-stabilizer (`deg c = 1`); `cob c` is the coboundary (`δ(a)` for an
X-stabilizer `a`, `dᵀ(q)` for a qubit `q`) and `bd c` the boundary (`d(b)` for a Z-stabilizer `b`,
`δᵀ(q)` for a qubit `q`). Tensor products have cells in degrees `−2, …, 2`; only degrees `−1, 0, 1`
enter the code. Validity is `CellCx.IsValid`. -/
structure CellCx (C : Type*) where
  /-- the degree of a cell -/
  deg : C → ℤ
  /-- the coboundary -/
  cob : C → C →₀ ZMod 2
  /-- the boundary -/
  bd : C → C →₀ ZMod 2

namespace CellCx

variable {C C1 C2 : Type*}

/-- Validity of a CSS code given by cells: degrees lie in `{−1, 0, 1}`, `bd` is the transpose of
`cob`, `cob` raises the degree by one, and `cob ∘ cob = 0` (the stabilizers commute). -/
def IsValid (K : CellCx C) : Prop :=
  (∀ c, K.deg c = -1 ∨ K.deg c = 0 ∨ K.deg c = 1) ∧ (∀ c c', K.bd c c' = K.cob c' c) ∧
    (∀ c c', K.cob c c' ≠ 0 → K.deg c' = K.deg c + 1) ∧ ∀ c, lin K.cob (K.cob c) = 0

/-- The stabilizer attached to a cell: `∏_{q ∈ δ(a)} X_q` for an X-stabilizer cell, `∏_{q ∈ d(b)} Z_q`
for a Z-stabilizer cell, the identity otherwise. -/
def stab (K : CellCx C) (c : C) : Pauli C :=
  if K.deg c = -1 then Xop (K.cob c) else if K.deg c = 1 then Zop (K.bd c) else 0

/-- The stabilizer group of the code. -/
def stabGroup (K : CellCx C) : Submodule (ZMod 2) (Pauli C) :=
  Submodule.span (ZMod 2) (Set.range K.stab)

/-- The dual code `CSS^∨ = (B → Q → A)` (Appendix B, p. 34): degrees reversed, `cob ↔ bd`. -/
def dual (K : CellCx C) : CellCx C := ⟨fun c => -K.deg c, K.bd, K.cob⟩

/-- The tensor product `CSS₁ ⊗ CSS₂` (p. 2): cells `C₁ × C₂`, `deg (x, y) = deg x + deg y`,
`δ(x ⊗ y) = δx ⊗ y + x ⊗ δy` (and likewise for the boundary). -/
def tensor (K1 : CellCx C1) (K2 : CellCx C2) : CellCx (C1 × C2) where
  deg p := K1.deg p.1 + K2.deg p.2
  cob p := Finsupp.mapDomain (fun x => (x, p.2)) (K1.cob p.1) +
    Finsupp.mapDomain (fun y => (p.1, y)) (K2.cob p.2)
  bd p := Finsupp.mapDomain (fun x => (x, p.2)) (K1.bd p.1) +
    Finsupp.mapDomain (fun y => (p.1, y)) (K2.bd p.2)

/-- The direct sum of two codes. -/
def sum (K1 : CellCx C1) (K2 : CellCx C2) : CellCx (C1 ⊕ C2) where
  deg := Sum.elim K1.deg K2.deg
  cob := Sum.elim (fun x => Finsupp.mapDomain Sum.inl (K1.cob x))
    (fun y => Finsupp.mapDomain Sum.inr (K2.cob y))
  bd := Sum.elim (fun x => Finsupp.mapDomain Sum.inl (K1.bd x))
    (fun y => Finsupp.mapDomain Sum.inr (K2.bd y))

/-- The symplectic double `ω(CSS)` of a CSS code as a CSS code (Appendix B, p. 34, Eq. (B3)): its
cells are `C × ℤ₂`; the copy `0` is `CSS` (cells `q(0)`, `ω_X(a)`, `ω_Z(b)`) and the copy `1` is
`CSS^∨` (cells `q(1)`, `ω_X(b)`, `ω_Z(a)`). -/
def double (K : CellCx C) : CellCx (C × ZMod 2) where
  deg p := if p.2 = 0 then K.deg p.1 else -K.deg p.1
  cob p := Finsupp.mapDomain (fun x => (x, p.2)) (if p.2 = 0 then K.cob p.1 else K.bd p.1)
  bd p := Finsupp.mapDomain (fun x => (x, p.2)) (if p.2 = 0 then K.bd p.1 else K.cob p.1)

/-- An isomorphism of CSS codes given by cells (a bijection of cells preserving degrees and
intertwining the coboundary and boundary maps). -/
def Iso {C' : Type*} (K : CellCx C) (K' : CellCx C') (φ : C ≃ C') : Prop :=
  ∀ c, K'.deg (φ c) = K.deg c ∧ K'.cob (φ c) = Finsupp.mapDomain φ (K.cob c) ∧
    K'.bd (φ c) = Finsupp.mapDomain φ (K.bd c)

end CellCx

/-! ### e − m symmetries and the e − m balanced product (Secs. V–VI) -/

variable {G : Type*} [Group G]

/-- The parity `γ(g) ∈ ℤ₂` of an e − m symmetry (`U_g = h^{γ(g)}`), as an element of `ℤ₂`. -/
def gpar (γ : G →* Multiplicative (ZMod 2)) (g : G) : ZMod 2 := Multiplicative.toAdd (γ g)

/-- A right e − m symmetry of a CSS code (Sec. V p. 17, Sec. VI p. 18): `G` acts freely on the right
on the cells, `U_g = h^{γ(g)}` (identity or Hadamard), cells keep their degree when `U_g = id` and
X- and Z-stabilizers are exchanged when `U_g = h`, and the total action `𝒰_g` permutes the
stabilizers: `stab (c · g) = 𝒰_g(stab c)` with `(𝒰_g(O))_{q·g} = U_g† O_q U_g`. -/
def IsEmSymR {C : Type*} (K : CellCx C) (act : C → G → C) (γ : G →* Multiplicative (ZMod 2)) :
    Prop :=
  IsRightAction act ∧ IsFreeRight act ∧
    (∀ c g, K.deg (act c g) = if gpar γ g = 0 then K.deg c else -K.deg c) ∧
    ∀ c g, K.stab (act c g) = actR act (emCliff γ) g (K.stab c)

/-- A left e − m symmetry of a CSS code (p. 18): as `IsEmSymR` for a left action, with
`(𝒰_g(f))_{g·q} = U_g f_q U_g†`. -/
def IsEmSymL {C : Type*} (K : CellCx C) (act : G → C → C) (γ : G →* Multiplicative (ZMod 2)) :
    Prop :=
  IsLeftAction act ∧ IsFreeLeft act ∧
    (∀ g c, K.deg (act g c) = if gpar γ g = 0 then K.deg c else -K.deg c) ∧
    ∀ g c, K.stab (act g c) = actL act (emCliff γ) g (K.stab c)

/-- The induced action on the tensor product (p. 18): `(x ⊗ y) · g = x · g ⊗ g⁻¹ · y`. -/
def prodAct {C1 C2 : Type*} (act1 : C1 → G → C1) (act2 : G → C2 → C2) :
    C1 × C2 → G → C1 × C2 :=
  fun p g => (act1 p.1 g, act2 g⁻¹ p.2)

/-- Orbit representatives of the induced action built from representatives `(rep₂, elt₂)` of the
left action on `CSS₂` (`y = elt₂ y · rep₂ y`): `x ⊗ y = (x · g_y ⊗ ỹ) · g_y⁻¹`. -/
def prodRep {C1 C2 : Type*} (act1 : C1 → G → C1) (rep2 : C2 → C2) (elt2 : C2 → G) :
    C1 × C2 → C1 × C2 :=
  fun p => (act1 p.1 (elt2 p.2), rep2 p.2)

/-- The group elements `g` with `p = prodRep p · g`. -/
def prodElt {C1 C2 : Type*} (elt2 : C2 → G) : C1 × C2 → G := fun p => (elt2 p.2)⁻¹

/-- The e − m balanced product `CSS₁ ⊠_{e−m} CSS₂` (Sec. VI, p. 18): the e − m quotient (Eq. (10))
of `CSS₁ ⊗ CSS₂` by the induced action, with the representatives `prodRep`. Its stabilizers are
the quotients of the stabilizers of the representative cells. -/
def emBal {C1 C2 : Type*} (K1 : CellCx C1) (K2 : CellCx C2) (act1 : C1 → G → C1)
    (γ : G →* Multiplicative (ZMod 2)) (rep2 : C2 → C2) (elt2 : C2 → G) (j : C1 × C2) :
    Pauli (C1 × C2) :=
  quotOp (emCliff γ) (prodRep act1 rep2 elt2) (prodElt elt2) ((K1.tensor K2).stab j)

/-! ### The coupled-layer construction of the e − m balanced product (Sec. VI A, p. 18) -/

section EmCL

variable {C1 C2 : Type*} (K1 : CellCx C1) (K2 : CellCx C2) (act1 : C1 → G → C1)
  (γ : G →* Multiplicative (ZMod 2)) (rep2 : C2 → C2) (elt2 : C2 → G)

/-- `U_g† P U_g` for a single-qubit Pauli `P`, `U_g = h^{γ(g)}`. -/
def emConj (g : G) (P : PauliType) : Pauli1 := emCliff γ g P.vec

/-- The layer copy `P^{(q̃₂)}` of an operator on `CSS₁`. -/
def emLay (q2 : C2) (P : Pauli C1) : Pauli (C1 × C2) := relabel (fun x => (x, q2)) P

/-- `α(q₁, s̃_a) = ∏_{b₁ ∋ q₁} X_{b₁,s̃_a} ∏_{q₂ ∈ s̃_a} U†_{g_{q₂}} X_{q₁·g_{q₂}, q̃₂} U_{g_{q₂}}` (p. 18),
for an X-type representative `s̃_a` of `CSS₂`. -/
def emAlpha (q1 : C1) (sa : C2) : Pauli (C1 × C2) :=
  ∑ b1 ∈ (K1.cob q1).support, pauliAt .X (b1, sa) +
    ∑ q2 ∈ (K2.cob sa).support, single (act1 q1 (elt2 q2), rep2 q2) (emConj γ (elt2 q2) .X)

/-- `β(q₁, s̃_b) = ∏_{a₁ ∋ q₁} Z_{a₁,s̃_b} ∏_{q₂ ∈ s̃_b} U†_{g_{q₂}} Z_{q₁·g_{q₂}, q̃₂} U_{g_{q₂}}` (p. 18). -/
def emBeta (q1 : C1) (sb : C2) : Pauli (C1 × C2) :=
  ∑ a1 ∈ (K1.bd q1).support, pauliAt .Z (a1, sb) +
    ∑ q2 ∈ (K2.bd sb).support, single (act1 q1 (elt2 q2), rep2 q2) (emConj γ (elt2 q2) .Z)

/-- `ξ(a₁, q̃₂) = a₁^{(q̃₂)} ∏_{b₂ ∋ q̃₂} U†_{g_{b₂}} X_{a₁·g_{b₂}, b̃₂} U_{g_{b₂}}` (p. 18). -/
def emXi (a1 : C1) (q2 : C2) : Pauli (C1 × C2) :=
  emLay q2 (Xop (K1.cob a1)) +
    ∑ b2 ∈ (K2.cob q2).support, single (act1 a1 (elt2 b2), rep2 b2) (emConj γ (elt2 b2) .X)

/-- `ζ(b₁, q̃₂) = b₁^{(q̃₂)} ∏_{a₂ ∋ q̃₂} U†_{g_{a₂}} Z_{b₁·g_{a₂}, ã₂} U_{g_{a₂}}` (p. 18). -/
def emZeta (b1 : C1) (q2 : C2) : Pauli (C1 × C2) :=
  emLay q2 (Zop (K1.bd b1)) +
    ∑ a2 ∈ (K2.bd q2).support, single (act1 b1 (elt2 a2), rep2 a2) (emConj γ (elt2 a2) .Z)

/-- The stacked group `𝒮₀ = ⟨a₁^{(q̃₂)}, b₁^{(q̃₂)}, X_{a₁,s̃_b}, Z_{b₁,s̃_a}⟩` (p. 18), over the qubit
representatives `q̃₂` and the stabilizer representatives `s̃_a` (X-type), `s̃_b` (Z-type). -/
def emS0 : Submodule (ZMod 2) (Pauli (C1 × C2)) :=
  Submodule.span (ZMod 2)
    ({P | ∃ c1 q2, (K1.deg c1 = -1 ∨ K1.deg c1 = 1) ∧ K2.deg q2 = 0 ∧ rep2 q2 = q2 ∧
        P = emLay q2 (K1.stab c1)} ∪
      {P | ∃ a1 sb, K1.deg a1 = -1 ∧ K2.deg sb = 1 ∧ rep2 sb = sb ∧ P = pauliAt .X (a1, sb)} ∪
      {P | ∃ b1 sa, K1.deg b1 = 1 ∧ K2.deg sa = -1 ∧ rep2 sa = sa ∧ P = pauliAt .Z (b1, sa)})

/-- The code-switching terms `α(q₁, s̃_a)`, `β(q₁, s̃_b)` (p. 18). -/
def emSwitchSet : Set (Pauli (C1 × C2)) :=
  {P | ∃ q1 s, K1.deg q1 = 0 ∧ rep2 s = s ∧
    ((K2.deg s = -1 ∧ P = emAlpha K1 K2 act1 γ rep2 elt2 q1 s) ∨
      (K2.deg s = 1 ∧ P = emBeta K1 K2 act1 γ rep2 elt2 q1 s))}

/-- The kept terms `ξ(a₁, q̃₂)`, `ζ(b₁, q̃₂)` (p. 18). -/
def emKeptSet : Set (Pauli (C1 × C2)) :=
  {P | ∃ c1 q2, K2.deg q2 = 0 ∧ rep2 q2 = q2 ∧
    ((K1.deg c1 = -1 ∧ P = emXi K1 K2 act1 γ rep2 elt2 c1 q2) ∨
      (K1.deg c1 = 1 ∧ P = emZeta K1 K2 act1 γ rep2 elt2 c1 q2))}

end EmCL

/-! ### Symplectic doubling (Appendix B) -/

/-- `ω_X(s) = ∏_{q ∈ s_X} X_{q(0)} ∏_{q ∈ s_Z} X_{q(1)}` (p. 33), where `s_X` (`s_Z`) is the set of
qubits on which `s` has an `X` (`Z`) component (a `Y` counts in both). -/
def omegaX {Q : Type*} (P : Pauli Q) : Pauli (Q × ZMod 2) :=
  ∑ q ∈ P.support, ((P q).1 • pauliAt .X (q, 0) + (P q).2 • pauliAt .X (q, 1))

/-- `ω_Z(s) = ∏_{q ∈ s_X} Z_{q(1)} ∏_{q ∈ s_Z} Z_{q(0)}` (p. 33). -/
def omegaZ {Q : Type*} (P : Pauli Q) : Pauli (Q × ZMod 2) :=
  ∑ q ∈ P.support, ((P q).1 • pauliAt .Z (q, 1) + (P q).2 • pauliAt .Z (q, 0))

/-- The induced pure-permutation action on the doubled qubits (p. 34):
`q(a) · g = (q · g)(a + γ(g))`. -/
def dblAct {Q : Type*} (act : Q → G → Q) (γ : G →* Multiplicative (ZMod 2)) :
    Q × ZMod 2 → G → Q × ZMod 2 :=
  fun p g => (act p.1 g, p.2 + gpar γ g)

/-- The induced left action on the doubled cells of the second code. -/
def dblActL {Q : Type*} (act : G → Q → Q) (γ : G →* Multiplicative (ZMod 2)) :
    G → Q × ZMod 2 → Q × ZMod 2 :=
  fun g p => (act g p.1, p.2 + gpar γ g)

/-- Representatives of the doubled (right) action induced by representatives `q = q̃ · g_q`:
`q(a) = q̃(a + γ(g_q)) · g_q` (p. 34). -/
def dblRep {Q : Type*} (rep : Q → Q) (elt : Q → G) (γ : G →* Multiplicative (ZMod 2)) :
    Q × ZMod 2 → Q × ZMod 2 :=
  fun p => (rep p.1, p.2 + gpar γ (elt p.1))

/-- Representatives of the doubled left action: `y(a) = g_y · ỹ(a + γ(g_y))`. -/
def dblRepL {Q : Type*} (rep : Q → Q) (elt : Q → G) (γ : G →* Multiplicative (ZMod 2)) :
    Q × ZMod 2 → Q × ZMod 2 :=
  fun p => (rep p.1, p.2 + gpar γ (elt p.1))

/-- The trivial onsite unitary (a pure permutation action). -/
def idCliff (_ : G) : Cliff1 := LinearEquiv.refl (ZMod 2) Pauli1

/-- An isomorphism of stabilizer codes (used for the `=` of Appendix B): bijections between the
qubit sets `Q₀ ≃ Q₀'` and the stabilizer index sets `J ≃ J'` carrying each stabilizer to the
corresponding one, where every stabilizer acts only on its code's qubit set. -/
def CodeIso {Ω Ω' J J' : Type*} (Q0 : Set Ω) (s : J → Pauli Ω) (Q0' : Set Ω')
    (s' : J' → Pauli Ω') : Prop :=
  (∀ j q, q ∉ Q0 → s j q = 0) ∧ (∀ j q, q ∉ Q0' → s' j q = 0) ∧
    ∃ (φ : Q0 ≃ Q0') (ψ : J ≃ J'), ∀ j (q : Q0), s' (ψ j) (φ q) = s j q

/-- The representative qubits of a quotient of a code given by cells: cells of degree `0` that are
their own representative. -/
def repQubits {Ω : Type*} (K : CellCx Ω) (rep : Ω → Ω) : Set Ω := {p | rep p = p ∧ K.deg p = 0}

/-- The representative stabilizer cells (degree `±1`) of a quotient. -/
def repChecks {Ω : Type*} (K : CellCx Ω) (rep : Ω → Ω) : Set Ω :=
  {j | rep j = j ∧ (K.deg j = -1 ∨ K.deg j = 1)}

/-- The stabilizers `s̃_G` (Eq. (10)) of the quotient of the code `K`, indexed by the representative
stabilizer cells `s̃`. -/
def quotFamily {Ω : Type*} (c : G → Cliff1) (rep : Ω → Ω) (elt : Ω → G) (K : CellCx Ω) :
    repChecks K rep → Pauli Ω :=
  fun j => quotOp c rep elt (K.stab j)

/-- The symplectic double `ω(S) = ⟨ω_X(s), ω_Z(s)⟩` of a family of stabilizers (p. 33): the index
`(j, 0)` gives `ω_X(s_j)` and `(j, 1)` gives `ω_Z(s_j)`. -/
def doubledFamily {Ω J : Type*} (s : J → Pauli Ω) : J × ZMod 2 → Pauli (Ω × ZMod 2) :=
  fun x => if x.2 = 0 then omegaX (s x.1) else omegaZ (s x.1)

/-- The direct sum of two stabilizer codes. -/
def sumFamily {Ω Ω' J J' : Type*} (s : J → Pauli Ω) (s' : J' → Pauli Ω') :
    J ⊕ J' → Pauli (Ω ⊕ Ω') :=
  Sum.elim (fun j => relabel Sum.inl (s j)) (fun j => relabel Sum.inr (s' j))

/-- The doubled qubit set `{q(a) | q ∈ Q₀, a ∈ ℤ₂}`. -/
def dblSet {Ω : Type*} (Q0 : Set Ω) : Set (Ω × ZMod 2) := {x | x.1 ∈ Q0}

/-- The qubit set of a direct sum. -/
def sumSet {Ω Ω' : Type*} (Q0 : Set Ω) (Q0' : Set Ω') : Set (Ω ⊕ Ω') :=
  Sum.inl '' Q0 ∪ Sum.inr '' Q0'

/-! ### The 2D toric code and its e − m duality (Sec. V, p. 17) -/

/-- The parity homomorphism `ℤ → ℤ₂` (`U_n = h^n`). -/
def zpar : Multiplicative ℤ →* Multiplicative (ZMod 2) :=
  AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))

/-- The four lattice neighbours of a point of `ℤ²`. -/
def nbrs (p : ℤ × ℤ) : ℤ × ℤ →₀ ZMod 2 :=
  Finsupp.single (p.1 + 1, p.2) 1 + Finsupp.single (p.1 - 1, p.2) 1 +
    Finsupp.single (p.1, p.2 + 1) 1 + Finsupp.single (p.1, p.2 - 1) 1

/-- The 2D toric code on the square lattice in doubled coordinates (p. 17, p. 19): `(i, j)` with
`i, j` even is a vertex (X-stabilizer `a_v`), with `i, j` odd a plaquette (Z-stabilizer `b_p`), and
otherwise an edge (qubit; horizontal if `i` is odd). -/
def toricCode : CellCx (ℤ × ℤ) where
  deg p := if Even p.1 ∧ Even p.2 then -1 else if Odd p.1 ∧ Odd p.2 then 1 else 0
  cob p :=
    if Even p.1 ∧ Even p.2 then nbrs p
    else if Odd p.1 ∧ Even p.2 then
      Finsupp.single (p.1, p.2 + 1) 1 + Finsupp.single (p.1, p.2 - 1) 1
    else if Even p.1 ∧ Odd p.2 then
      Finsupp.single (p.1 + 1, p.2) 1 + Finsupp.single (p.1 - 1, p.2) 1
    else 0
  bd p :=
    if Odd p.1 ∧ Odd p.2 then nbrs p
    else if Odd p.1 ∧ Even p.2 then
      Finsupp.single (p.1 + 1, p.2) 1 + Finsupp.single (p.1 - 1, p.2) 1
    else if Even p.1 ∧ Odd p.2 then
      Finsupp.single (p.1, p.2 + 1) 1 + Finsupp.single (p.1, p.2 - 1) 1
    else 0

/-- The e − m duality of the toric code as a right `ℤ`-action (pp. 17, 19): the generator
translates by half a lattice spacing along `(1, −1)` (edges to edges, vertices to plaquettes),
followed by a global Hadamard (`U_n = h^n`). -/
def tcAct (p : ℤ × ℤ) (g : Multiplicative ℤ) : ℤ × ℤ :=
  (p.1 + Multiplicative.toAdd g, p.2 - Multiplicative.toAdd g)

/-- Representatives along the x-axis (p. 18): the orbit of `(i, j)` is represented by `(i + j, 0)`. -/
def tcRep (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + p.2, 0)

/-- `g_p` with `p = tcRep p · g_p`. -/
def tcElt (p : ℤ × ℤ) : Multiplicative ℤ := Multiplicative.ofAdd (-p.2)

/-- The repetition code in the Y basis on the representative qubits `(2i+1, 0)` (the horizontal
edges along the x-axis): the stabilizer `Y_i Y_{i+1}`. -/
def yyStab (i : ℤ) : Pauli (ℤ × ℤ) :=
  pauliAt .Y (2 * i + 1, 0) + pauliAt .Y (2 * i + 3, 0)

/-! ### The 3D fermionic toric code from e − m balancing (Sec. VI B 1, p. 19) -/

/-- The support `{(w−1, z), (w, z), (w, z+1), (w+1, z+1)}` of the stabilizer `s_{(w,z)}` of the
rotated slanted toric code (drawn on p. 19). -/
def slantSupp (s : ℤ × ℤ) : ℤ × ℤ →₀ ZMod 2 :=
  Finsupp.single (s.1 - 1, s.2) 1 + Finsupp.single s 1 + Finsupp.single (s.1, s.2 + 1) 1 +
    Finsupp.single (s.1 + 1, s.2 + 1) 1

/-- The stabilizers `s_{(w,z)}` containing the qubit `q = (a, b)`: `(a+1, b)`, `(a, b)`,
`(a, b−1)`, `(a−1, b−1)`. -/
def slantStabsAt (q : ℤ × ℤ) : List (ℤ × ℤ) :=
  [(q.1 + 1, q.2), q, (q.1, q.2 - 1), (q.1 - 1, q.2 - 1)]

/-- The rotated and slanted toric code `CSS₂ = ⟨s_{(w,z)}⟩` (p. 19): qubits on the vertices
`inl (w, z)` of the square lattice, stabilizers `inr (w, z)`; `s_{(w,z)}` is `Z⊗4` for `w` even and
`X⊗4` for `w` odd on `slantSupp (w, z)`. -/
def slantTC : CellCx ((ℤ × ℤ) ⊕ (ℤ × ℤ)) where
  deg
    | .inl _ => 0
    | .inr s => if Even s.1 then 1 else -1
  cob
    | .inl q => ((slantStabsAt q).filter (fun s => Even s.1)).foldr
        (fun s acc => Finsupp.single (Sum.inr s) 1 + acc) 0
    | .inr s => if Even s.1 then 0 else Finsupp.mapDomain Sum.inl (slantSupp s)
  bd
    | .inl q => ((slantStabsAt q).filter (fun s => ¬ Even s.1)).foldr
        (fun s acc => Finsupp.single (Sum.inr s) 1 + acc) 0
    | .inr s => if Even s.1 then Finsupp.mapDomain Sum.inl (slantSupp s) else 0

/-- The left `ℤ`-action on `CSS₂` (p. 19): the generator translates `(w, z) ↦ (w + 1, z)` (on qubits
and stabilizers), with `U_even = id`, `U_odd = h`. -/
def slantAct (g : Multiplicative ℤ) : (ℤ × ℤ) ⊕ (ℤ × ℤ) → (ℤ × ℤ) ⊕ (ℤ × ℤ)
  | .inl q => .inl (q.1 + Multiplicative.toAdd g, q.2)
  | .inr s => .inr (s.1 + Multiplicative.toAdd g, s.2)

/-- The representatives of `CSS₂/ℤ` (p. 19): qubits `(0, z)` and stabilizers `s_{(0,z)}`. -/
def slantRep : (ℤ × ℤ) ⊕ (ℤ × ℤ) → (ℤ × ℤ) ⊕ (ℤ × ℤ)
  | .inl q => .inl (0, q.2)
  | .inr s => .inr (0, s.2)

/-- `g` with `y = g · slantRep y`: the `w`-coordinate. -/
def slantElt : (ℤ × ℤ) ⊕ (ℤ × ℤ) → Multiplicative ℤ
  | .inl q => Multiplicative.ofAdd q.1
  | .inr s => Multiplicative.ofAdd s.1

/-- The edges of the 3D cubic lattice: `inl (e, z)` is the edge `e` of the square lattice (doubled
coordinates) in the horizontal layer `z`, `inr (v, z)` is the vertical edge from `(v, z)` to
`(v, z+1)` (`v` a vertex in doubled coordinates). -/
abbrev CubicEdge : Type := ((ℤ × ℤ) × ℤ) ⊕ ((ℤ × ℤ) × ℤ)

/-- The half-step translation `(1, −1)` in doubled coordinates. -/
def diag : ℤ × ℤ := (1, -1)

/-- The term `β(e, s_{(0,z)})` of the 3D fermionic toric code (drawn on p. 19), for an edge `e` of
the square lattice: `Z` on `e` in the layers `z` and `z+1`, `X` on the horizontal edges `e − (1,−1)`
in layer `z` and `e + (1,−1)` in layer `z+1`, and `Z` on the vertical edges at the two endpoints of
`e` (between `z` and `z+1`). -/
def fermBeta (e : ℤ × ℤ) (z : ℤ) : Pauli CubicEdge :=
  pauliAt .Z (Sum.inl (e, z)) + pauliAt .Z (Sum.inl (e, z + 1)) +
    pauliAt .X (Sum.inl (e - diag, z)) + pauliAt .X (Sum.inl (e + diag, z + 1)) +
    ∑ u ∈ (toricCode.bd e).support, pauliAt .Z (Sum.inr (u, z))

/-- The term `ξ(a_v, z)` (drawn on p. 19): `X` on the four edges at `v` in layer `z` and on the two
vertical edges at `v` above and below layer `z`. -/
def fermXi (v : ℤ × ℤ) (z : ℤ) : Pauli CubicEdge :=
  ∑ e ∈ (nbrs v).support, pauliAt .X (Sum.inl (e, z)) +
    pauliAt .X (Sum.inr (v, z)) + pauliAt .X (Sum.inr (v, z - 1))

/-- The term `ζ(b_p, z)` (drawn on p. 19): `Z` on the four edges of the plaquette `p` in layer `z`,
`X` on the vertical edge above layer `z` at the corner `p + (1,−1)` and on the vertical edge below
layer `z` at the opposite corner `p − (1,−1)`. -/
def fermZeta (p : ℤ × ℤ) (z : ℤ) : Pauli CubicEdge :=
  ∑ e ∈ (nbrs p).support, pauliAt .Z (Sum.inl (e, z)) +
    pauliAt .X (Sum.inr (p + diag, z)) + pauliAt .X (Sum.inr (p - diag, z - 1))

/-- The stabilizer group of the 3D fermionic toric code [32], generated by the terms drawn on
p. 19: `β` for every edge and layer, `ξ` for every vertex and layer, `ζ` for every plaquette and
layer. -/
def fermionicTC : Submodule (ZMod 2) (Pauli CubicEdge) :=
  Submodule.span (ZMod 2)
    ({P | ∃ e z, toricCode.deg e = 0 ∧ P = fermBeta e z} ∪
      {P | ∃ v z, toricCode.deg v = -1 ∧ P = fermXi v z} ∪
      {P | ∃ p z, toricCode.deg p = 1 ∧ P = fermZeta p z})

/-- The placement of the coupled-layer qubits on the cubic lattice (p. 19): the qubit `e ⊗ q̃₂` with
`q̃₂ = (0, z)` is the edge `e` in layer `z`; the X-ancilla `v ⊗ s_{(0,z)}` is the vertical edge at `v`
from `z` to `z + 1`. -/
def fermEdgeMap : (ℤ × ℤ) × ((ℤ × ℤ) ⊕ (ℤ × ℤ)) → CubicEdge
  | (x, .inl q) => .inl (x, q.2)
  | (x, .inr s) => .inr (x, s.2)

/-! ### The generalized toric codes `TC^{(n)}` (Sec. VI C, p. 21) -/

/-- The Ising chain in the X basis, `Ising(2; X) = ⟨X_i X_{i+1}⟩` (p. 21), as cells: `inl e` is the
X-check on the edge `e` (bits `e`, `e+1`), `inr v` is the bit `v`. -/
def ising2X : CellCx (ℤ ⊕ ℤ) where
  deg
    | .inl _ => -1
    | .inr _ => 0
  cob
    | .inl e => Finsupp.single (Sum.inr e) 1 + Finsupp.single (Sum.inr (e + 1)) 1
    | .inr _ => 0
  bd
    | .inl _ => 0
    | .inr v => Finsupp.single (Sum.inl v) 1 + Finsupp.single (Sum.inl (v - 1)) 1

/-- The multi-spin Ising chain in the Z basis, `Ising(n+1; Z) = ⟨∏_{j=0}^{n} Z_{i+j}⟩` (p. 21), as
cells: `inl v` is the bit `v`, `inr k` the Z-check on the bits `k, …, k+n`. -/
def isingZ (n : ℕ) : CellCx (ℤ ⊕ ℤ) where
  deg
    | .inl _ => 0
    | .inr _ => 1
  cob
    | .inl v => ∑ j ∈ Finset.range (n + 1), Finsupp.single (Sum.inr (v - j)) 1
    | .inr _ => 0
  bd
    | .inl _ => 0
    | .inr k => ∑ j ∈ Finset.range (n + 1), Finsupp.single (Sum.inl (k + j)) 1

/-- The generalized toric code `TC^{(n)} = Ising(2; X) ⊗ Ising(n+1; Z)` (p. 21). -/
def tcN (n : ℕ) : CellCx ((ℤ ⊕ ℤ) × (ℤ ⊕ ℤ)) := ising2X.tensor (isingZ n)

/-- The generator of the e − m symmetry of `TC^{(n)}` (p. 22): a translation exchanging the two
qubit types and the two stabilizer types (`v₁ ⊗ v₂ ↦ e₁ ⊗ e₂` with `e₁ = v₁`, `e₂ = v₂`;
`e₁ ⊗ e₂ ↦ v₁ ⊗ v₂` with `v₁ = e₁ + 1`, `v₂ = e₂ + n`), so that two steps translate by `(1, n)`; it is
followed by a global Hadamard. -/
def tcNGen (n : ℕ) : (ℤ ⊕ ℤ) × (ℤ ⊕ ℤ) → (ℤ ⊕ ℤ) × (ℤ ⊕ ℤ)
  | (.inr v1, .inl v2) => (.inl v1, .inr v2)
  | (.inl e1, .inr e2) => (.inr (e1 + 1), .inl (e2 + n))
  | (.inl e1, .inl v2) => (.inr (e1 + 1), .inr v2)
  | (.inr v1, .inr e2) => (.inl v1, .inl (e2 + n))

end CoupledLayerCodes

end


