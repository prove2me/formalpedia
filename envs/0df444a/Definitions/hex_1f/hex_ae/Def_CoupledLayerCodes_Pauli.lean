-- Prove2me | Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
-- name    : CoupledLayerCodes_Pauli
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:32.66963+00:00
-- url     : https://prove2.me/theorems/1faef1c8-efbd-5af0-b41e-67773cb5cbcc
-- title:
--   Pauli operators modulo phase, single-qubit Cliffords, group actions, commutation-preserving maps and code switching
-- statement:
--   **Pauli operators modulo phase** on an arbitrary (possibly infinite) qubit set $\Omega$ are finitely supported maps $P:\Omega\to\mathbb F_2^2$, the value $(x,z)$ at $q$ standing for $X_q^xZ_q^z$ ($(1,0)=X$, $(1,1)=Y$, $(0,1)=Z$). Products of operators are sums; a stabilizer group modulo phase is an $\mathbb F_2$-subspace. Two operators commute iff the symplectic form $\omega(P,P')=\sum_q (x_qz'_q+z_qx'_q)$ vanishes. $X(v)$, $Y(v)$, $Z(v)$ are the pure-type operators on a finite set $v$; an operator has **pure type** $\tau\in\{X,Y,Z\}$ if it acts by $\tau$ or trivially on every qubit.
--
--   A **single-qubit Clifford modulo phase** is recorded by its conjugation action $O\mapsto U^\dagger OU$ on $\mathbb F_2^2$ (an invertible linear map; $\mathrm{Sp}(2,\mathbb F_2)\cong S_3$); the Hadamard $h$ swaps $X$ and $Z$. Group actions are given by functions $x\cdot g$ (right) or $g\cdot x$ (left) satisfying the action laws; an action is **free** if $x\cdot g=x$ only for $g=1$. A family $c(g)$ of conjugation maps with $U_gU_h=U_{gh}$ satisfies $c(gh)=c(h)\circ c(g)$. The total right action on operators is $(\mathcal U_g(O))_{q\cdot g}=U_g^\dagger O_qU_g$ and the total left action $(\mathcal U_g(f))_{g\cdot q}=U_gf_qU_g^\dagger$ (pp. 17, 24); an e − m symmetry has $U_g=h^{\gamma(g)}$ for a homomorphism $\gamma:G\to\mathbb Z_2$. **Orbit representatives** are a map $q\mapsto\tilde q$, constant on orbits, with elements $g_q$ such that $q=\tilde q\cdot g_q$ (right) or $q=g_q\cdot\tilde q$ (left).
--
--   An **algebra-preserving (commutation-preserving) map** is given on the generators $x_i$ of an excitation algebra: it sends each generator to a Pauli operator $\Gamma_i$ on an auxiliary system with $\omega(\Gamma_i,\Gamma_j)=\omega(x_i,x_j)$; it need not be defined on products (p. 6). **Code switching** from a stabilizer group $\mathcal S_0$ by enforcing commuting operators $M$ gives $\langle M\rangle+\{s\in\mathcal S_0: \omega(s,m)=0\ \forall m\in M\}$ (pp. 3, 8).
--
--   **Formalization Note** `Pauli Ω := Ω →₀ ZMod 2 × ZMod 2`; `symp`; `Cliff1 := (ZMod 2 × ZMod 2) ≃ₗ[ZMod 2] (ZMod 2 × ZMod 2)`; `actR`, `actL`, `emCliff`, `IsRightSection`, `IsLeftSection`, `IsCommPreserving`, `codeSwitch` (commutant taken inside $\mathcal S_0$).
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Sec. II A p. 2, Sec. II C p. 6, Sec. IV p. 13, Sec. V p. 17, Sec. VII p. 24

import Mathlib

/-!
Pauli operators modulo phase on an arbitrary (possibly infinite) qubit set, the symplectic
(commutation) form, pure Pauli types, single-qubit Cliffords modulo phase and their transversal
action combined with a permutation of qubits, group actions given by functions, free actions,
orbit sections (`q = q̃ · g_q`), commutation-preserving maps and code switching
(Zhang, Wei, Tantivasadakarn, *Coupled-Layer Codes: Beyond Quantum Product Constructions*,
arXiv:2608.10069v1, Sec. II A p. 2, Sec. II C p. 6, Sec. IV p. 13, Sec. V p. 17, Sec. VII p. 24).
-/

noncomputable section

namespace CoupledLayerCodes

/-- A single-qubit Pauli operator modulo phase: `(x, z)` stands for `X^x Z^z`
(`(1,0) = X`, `(1,1) = Y`, `(0,1) = Z`, `(0,0) = 1`). -/
abbrev Pauli1 := ZMod 2 × ZMod 2

/-- Pauli operators modulo phase on the qubit set `Ω` (arXiv:2608.10069v1, pp. 17, 25: phases
and orderings are irrelevant for commutation): a finitely supported assignment of a single-qubit
Pauli to every qubit. The product of operators is the sum, so a stabilizer group modulo phase is
an `𝔽₂`-subspace. `Ω` may be infinite (the paper's `G = ℤ` examples); every operator has finite
support. -/
abbrev Pauli (Ω : Type*) := Ω →₀ Pauli1

/-- The single-qubit commutation form: `0` iff the two single-qubit Paulis commute. -/
def sym1 (a b : Pauli1) : ZMod 2 := a.1 * b.2 + a.2 * b.1

/-- The symplectic form: `symp P P' = 0` exactly when the Pauli operators `P` and `P'` commute. -/
def symp {Ω : Type*} (P P' : Pauli Ω) : ZMod 2 :=
  P.sum (fun q a => sym1 a (P' q))

/-- The support of a Pauli operator: the qubits on which it acts nontrivially. -/
abbrev supp {Ω : Type*} (P : Pauli Ω) : Finset Ω := P.support

/-- The three Pauli types. -/
inductive PauliType
  | X
  | Y
  | Z
  deriving DecidableEq

/-- The single-qubit Pauli of a given type. -/
def PauliType.vec : PauliType → Pauli1
  | .X => (1, 0)
  | .Y => (1, 1)
  | .Z => (0, 1)

/-- The pure-type operator `∏_q P_q^{v_q}` of type `τ` with support pattern `v`. -/
def ofType {Ω : Type*} (τ : PauliType) (v : Ω →₀ ZMod 2) : Pauli Ω :=
  Finsupp.mapRange (fun a => a • τ.vec) (zero_smul _ _) v

/-- `X(v) = ∏_{q ∈ v} X_q`. -/
def Xop {Ω : Type*} (v : Ω →₀ ZMod 2) : Pauli Ω := ofType .X v

/-- `Z(v) = ∏_{q ∈ v} Z_q`. -/
def Zop {Ω : Type*} (v : Ω →₀ ZMod 2) : Pauli Ω := ofType .Z v

/-- `Y(v) = ∏_{q ∈ v} Y_q`. -/
def Yop {Ω : Type*} (v : Ω →₀ ZMod 2) : Pauli Ω := ofType .Y v

/-- A single Pauli `p` acting on the qubit `q`. -/
def single {Ω : Type*} (q : Ω) (p : Pauli1) : Pauli Ω := Finsupp.single q p

/-- The single-qubit operator `σ` (`X`, `Y` or `Z`) on the qubit `x`. -/
def pauliAt {Ω : Type*} (τ : PauliType) (x : Ω) : Pauli Ω := single x τ.vec

/-- `P` is of pure Pauli type `τ`: on every qubit it acts by `τ` or trivially. -/
def IsPureType {Ω : Type*} (τ : PauliType) (P : Pauli Ω) : Prop :=
  ∃ v : Ω →₀ ZMod 2, P = ofType τ v

/-- A single-qubit Clifford unitary modulo phase and Paulis, recorded by its conjugation action
`O ↦ U† O U` on single-qubit Paulis modulo phase: an invertible `𝔽₂`-linear map of `𝔽₂²`
(every such map preserves `sym1`; this group is `Sp(2, 𝔽₂) ≅ S₃`). -/
abbrev Cliff1 := Pauli1 ≃ₗ[ZMod 2] Pauli1

/-- The Hadamard gate `h` modulo phase: it exchanges `X` and `Z` (and fixes `Y`). -/
def hadamard : Cliff1 := LinearEquiv.prodComm (ZMod 2) (ZMod 2) (ZMod 2)

/-- `h^k` for `k ∈ 𝔽₂`: the identity for `k = 0`, the Hadamard for `k = 1`. -/
def hadPow (k : ZMod 2) : Cliff1 := if k = 0 then LinearEquiv.refl (ZMod 2) Pauli1 else hadamard

/-- Permute the qubits by `σ` after applying the single-qubit Clifford conjugation `u` on every
qubit: the result acts at `σ q` by `u (P q)`. -/
def permute {X Y : Type*} (σ : X → Y) (u : Cliff1) (P : Pauli X) : Pauli Y :=
  Finsupp.mapDomain σ (Finsupp.mapRange u u.map_zero P)

/-- Relabel qubits along `σ` (no Clifford). -/
def relabel {X Y : Type*} (σ : X → Y) (P : Pauli X) : Pauli Y := Finsupp.mapDomain σ P

/-! ### Group actions given by functions -/

/-- `act : X → G → X` is a right action, written `x · g`. -/
def IsRightAction {G X : Type*} [Group G] (act : X → G → X) : Prop :=
  (∀ x, act x 1 = x) ∧ ∀ x g h, act (act x g) h = act x (g * h)

/-- `act : G → X → X` is a left action, written `g · x`. -/
def IsLeftAction {G X : Type*} [Group G] (act : G → X → X) : Prop :=
  (∀ x, act 1 x = x) ∧ ∀ g h x, act g (act h x) = act (g * h) x

/-- A right action is free. -/
def IsFreeRight {G X : Type*} [Group G] (act : X → G → X) : Prop :=
  ∀ x g, act x g = x → g = 1

/-- A left action is free. -/
def IsFreeLeft {G X : Type*} [Group G] (act : G → X → X) : Prop :=
  ∀ g x, act g x = x → g = 1

/-- The onsite Clifford part of a right action on operators, `U_g`, with conjugation maps
`c g : O ↦ U_g† O U_g`; `U_g U_h = U_{gh}` gives `c (g h) = c h ∘ c g`. -/
def IsCliffRep {G : Type*} [Group G] (c : G → Cliff1) : Prop :=
  ∀ g h, c (g * h) = (c g).trans (c h)

/-- The total right action `U_g` on operators of a code with qubit action `act` and onsite
Clifford `c` (arXiv:2608.10069v1, p. 17 and p. 24): `(U_g(O))_{q·g} = U_g† O_q U_g`. -/
def actR {G X : Type*} (act : X → G → X) (c : G → Cliff1) (g : G) (P : Pauli X) : Pauli X :=
  permute (fun x => act x g) (c g) P

/-- The total left action on operators of the second code (arXiv:2608.10069v1, p. 24):
`f ↦ Ū_g f Ū_g†`, i.e. `(U_g(f))_{g·q} = U_g f_q U_g†`. -/
def actL {G X : Type*} (act : G → X → X) (c : G → Cliff1) (g : G) (P : Pauli X) : Pauli X :=
  permute (act g) (c g).symm P

/-- The onsite unitary of an `e − m` symmetry (arXiv:2608.10069v1, p. 17, p. 34):
`U_g = h^{γ(g)}` for a homomorphism `γ : G → ℤ₂`. -/
def emCliff {G : Type*} [Group G] (γ : G →* Multiplicative (ZMod 2)) (g : G) : Cliff1 :=
  hadPow (Multiplicative.toAdd (γ g))

/-- `(rep, elt)` is a choice of orbit representatives for a right action, with `q = q̃ · g_q`
where `q̃ = rep q` and `g_q = elt q`; `rep` is constant on orbits. -/
def IsRightSection {G X : Type*} [Group G] (act : X → G → X) (rep : X → X) (elt : X → G) :
    Prop :=
  (∀ x, act (rep x) (elt x) = x) ∧ ∀ x g, rep (act x g) = rep x

/-- `(rep, elt)` is a choice of orbit representatives for a left action, with `q = g_q · q̃`. -/
def IsLeftSection {G X : Type*} [Group G] (act : G → X → X) (rep : X → X) (elt : X → G) :
    Prop :=
  (∀ x, act (elt x) (rep x) = x) ∧ ∀ g x, rep (act g x) = rep x

/-! ### Commutation-preserving maps and code switching -/

/-- An algebra-preserving map (arXiv:2608.10069v1, p. 6, p. 13): given on the generators `gen i`
of an excitation algebra, it sends each generator to a Pauli operator `Γ i` on an auxiliary
system and preserves all commutation relations between generators. It is not required to be
well defined on products. -/
def IsCommPreserving {I Ω Ω' : Type*} (gen : I → Pauli Ω) (Γ : I → Pauli Ω') : Prop :=
  ∀ i j, symp (Γ i) (Γ j) = symp (gen i) (gen j)

/-- A family of operators pairwise commutes. -/
def PairwiseCommute {I Ω : Type*} (F : I → Pauli Ω) : Prop := ∀ i j, symp (F i) (F j) = 0

/-- Every qubit lies in the support of finitely many members of the family (local finiteness). -/
def IsLocallyFinite {I Ω : Type*} (F : I → Pauli Ω) : Prop :=
  ∀ q, {i | q ∈ (F i).support}.Finite

/-- Every pair of elements of the subspace commutes (a stabilizer group modulo phase). -/
def IsIsotropic {Ω : Type*} (S : Submodule (ZMod 2) (Pauli Ω)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, symp x y = 0

/-- The elements of `S0` commuting with every element of `M`. -/
def commutantIn {Ω : Type*} (S0 : Submodule (ZMod 2) (Pauli Ω)) (M : Set (Pauli Ω)) :
    Set (Pauli Ω) :=
  {s | s ∈ S0 ∧ ∀ m ∈ M, symp s m = 0}

/-- **Code switching** (arXiv:2608.10069v1, p. 3, p. 8): starting from the stabilizer group `S0`
and enforcing the mutually commuting operators `M`, the resulting stabilizer group (modulo phase)
is generated by `M` together with the elements of `S0` that commute with every element of `M`. -/
def codeSwitch {Ω : Type*} (S0 : Submodule (ZMod 2) (Pauli Ω)) (M : Set (Pauli Ω)) :
    Submodule (ZMod 2) (Pauli Ω) :=
  Submodule.span (ZMod 2) (M ∪ commutantIn S0 M)

end CoupledLayerCodes

end


