-- Prove2me | Definitions.hex_b6.hex_4d.Def_AdvFTQC_LargeAlphabet_Qudits
-- name    : AdvFTQC_LargeAlphabet_Qudits
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T08:59:42.271023+00:00
-- url     : https://prove2.me/theorems/b64d2b5b-2de1-59fc-8a6b-a198f3e43772
-- title:
--   Qudits over $\mathbb F_q$: operators, superoperators, supports, Pauli operators and superoperators, the gate set
-- statement:
--   Let $\mathbb F_q$ be a finite field, $q=p^e$, $p$ its characteristic. A set of qudits is a finite set $X$; the $q^{|X|}$-dimensional space $\mathbb C^{\mathbb F_q^X}$ has basis $|x\rangle$, $x\in\mathbb F_q^X$.
--
--   * **Operators** are matrices $A\in\mathbb C^{\mathbb F_q^X\times\mathbb F_q^X}$; a **superoperator** is a $\mathbb C$-linear map $\mathbb C^{\mathbb F_q^X\times\mathbb F_q^X}\to\mathbb C^{\mathbb F_q^Y\times\mathbb F_q^Y}$ (Section 3.1).
--   * Tensor products of operators and superoperators on disjoint qudit sets ($X\sqcup Y$, $\bigsqcup_i X_i$), and $O\otimes I_L$.
--   * **Support** (p. 19): $\mathrm{supp}(A)$ is the minimal $S\subseteq X$ with $A=A_S\otimes I_{X\setminus S}$; for a superoperator $O$ on $X$, the minimal $S$ with $O=O_S\otimes I_{X\setminus S}$.
--   * **Pauli operators** (Definition 3.16): $X^aZ^b=\bigotimes_iX^{a_i}Z^{b_i}$, $X^aZ^b|x\rangle=e^{2\pi i\,\mathrm{tr}_{\mathbb F_q/\mathbb F_p}(b\cdot x)/p}|x+a\rangle$; a **Pauli superoperator** is $\rho\mapsto P\rho P'$ for Paulis $P,P'$.
--   * **Gates** (Definitions 3.12-3.13): a gate is a quantum channel (CPTP map, in Kraus form); unitary gates $\rho\mapsto U\rho U^\dagger$; $H|x\rangle=q^{-1/2}\sum_z e^{2\pi i\,\mathrm{tr}(xz)/p}|z\rangle$ and its tensor powers; $X^a$, $Z^a$, $CX^a|x_1,x_2\rangle=|x_1,ax_1+x_2\rangle$, $CCX^a|x_1,x_2,x_3\rangle=|x_1,x_2,ax_1x_2+x_3\rangle$; $\mathrm{Init}_X$, $\mathrm{Init}_Z$; the $\zeta$-postselected classical function gates $CF^\zeta_{Z,f}(\rho)=\sum_x\zeta_x\langle x|\rho|x\rangle\,|f(x|_{[m_1]}),0^{m-m_2}\rangle\langle f(x|_{[m_1]}),0^{m-m_2}|$ and $CF^\zeta_{X,f}=H^{\otimes m}CF^\zeta_{Z,f}((H^\dagger)^{\otimes m}\,\cdot\,H^{\otimes m})(H^\dagger)^{\otimes m}$, with $CF_{\alpha,f}=CF^{\vec 1}_{\alpha,f}$.
--
--   **Formalization Note** Qudit sets are finite types; operators are `Matrix (X → F) (X → F) ℂ`. Tensor products of superoperators are defined through the Liouville matrix $((y,y'),(x,x'))\mapsto O(|x\rangle\langle x'|)_{y,y'}$. The support is the intersection of all admissible $S$ (that family is closed under intersection, so this is the minimal one); for superoperators $O=O_S\otimes I$ is tested on product operators $A_S\otimes B$, which span. $\mathrm{Init}_Z(\rho)=|0\rangle\langle0|$ is the linear map $\rho\mapsto\mathrm{tr}(\rho)|0\rangle\langle0|$ (same on density operators), similarly $\mathrm{Init}_X$. The trace character uses `Algebra.trace (ZMod p) F` with $p=$ `ringChar F`; $\mathbb F_q$ is not replaced by $\mathbb Z/q$. The notion "Q uses a gate set G" of Definition 3.18 is the separate item `AdvFTQC.LargeAlphabet.GateSet`.
--
--   This definition item repeats `AdvFTQC.Gadgets.Qudits` of mission I (a draft) declaration for declaration, under the same short names (as does mission III's `AdvFTQC.ErrorCorrection.Qudits`), because drafts cannot import drafts; the consolidation step is expected to merge the two copies.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Section 3.1, pp. 18-19; Definitions 3.12-3.13, pp. 23-24; Definition 3.16, p. 25

import Mathlib

open scoped BigOperators Matrix

namespace AdvFTQC.LargeAlphabet

/-!
# Qudits over `F_q`, operators, superoperators, supports, Paulis and the gate set

This module repeats `AdvFTQC.Gadgets` (`Definitions.Def_AdvFTQC_Gadgets_Qudits`, mission I) declaration
for declaration, under the same short names: mission I is a draft and drafts cannot import drafts.

N. P. Breuckmann, L. Golowich, U. Vazirani, *Fault-Tolerant Quantum Computation with Adversarial
Errors*, arXiv:2608.16857v2: Section 3.1 (pp. 18-19), Definitions 3.12, 3.13 (pp. 23-24) and
Definition 3.16 (p. 25).

**Formalization Note.**
* `F` is a finite field (the paper's `F_q`, `q = p^e = card F`, `p = ringChar F`). A set of qudits
  is a finite type `X`; the Hilbert space `C^{F_q^X}` has the computational basis `|x⟩`,
  `x : X → F`. Operators are complex matrices indexed by `X → F` (`Op F X`); a superoperator is a
  `ℂ`-linear map between operator spaces (`SupOp F X Y`). The paper's `[n]` is any finite type.
* Tensor products of operators and superoperators on disjoint qudit sets are indexed by sum and
  sigma types (`X ⊕ Y`, `Σ i, X i`). A superoperator is determined by its Liouville matrix
  `((y, y'), (x, x')) ↦ O(|x⟩⟨x'|)_{y,y'}`; tensor products of superoperators are defined through
  it (`ofLiouville`), which involves no choice.
* `supp(A)` (p. 19) is the minimal `S` with `A = A_S ⊗ I`; it is defined as the intersection of
  all `S` with this property (the family is closed under intersection, so the intersection is the
  minimum). For a superoperator, `O = O_S ⊗ I` is stated on product operators `A_S ⊗ B`, which span
  the operator space.
* `Init_X(ρ) = |+⟩⟨+|`, `Init_Z(ρ) = |0⟩⟨0|` (p. 24) are the linear maps `ρ ↦ tr(ρ)|+⟩⟨+|`,
  `ρ ↦ tr(ρ)|0⟩⟨0|` (superoperators are linear; the two agree on density operators).
* A quantum channel (CPTP map) is a map with a finite Kraus representation `ρ ↦ Σ K ρ K†`,
  `Σ K†K = 1` (Choi–Kraus; the same class in finite dimension).
-/

section Operators

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

/-- Operators on the qudits `X`: matrices in `C^{F_q^X × F_q^X}` (Section 3.1, p. 19). -/
abbrev Op (X : Type) : Type := Matrix (X → F) (X → F) ℂ

/-- Superoperators: `ℂ`-linear maps `C^{F^X × F^X} → C^{F^Y × F^Y}` (Section 3.1, p. 19). -/
abbrev SupOp (X Y : Type) : Type := Op F X →ₗ[ℂ] Op F Y

variable {F}

/-- The Liouville matrix of a superoperator: entry `((y, y'), (x, x'))` is `O(|x⟩⟨x'|)_{y,y'}`. -/
noncomputable def liouville {X Y : Type} [Fintype X] [DecidableEq X] (O : SupOp F X Y) :
    Matrix ((Y → F) × (Y → F)) ((X → F) × (X → F)) ℂ :=
  fun yy xx => O (Matrix.single xx.1 xx.2 1) yy.1 yy.2

/-- The superoperator with a given Liouville matrix:
`O(ρ)_{y,y'} = Σ_{x,x'} L((y,y'),(x,x')) ρ_{x,x'}`. -/
noncomputable def ofLiouville {X Y : Type} [Fintype X] [DecidableEq X]
    (L : Matrix ((Y → F) × (Y → F)) ((X → F) × (X → F)) ℂ) : SupOp F X Y where
  toFun ρ := Matrix.of fun y y' => ∑ x, ∑ x', L (y, y') (x, x') * ρ x x'
  map_add' ρ σ := by
    ext y y'
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c ρ := by
    ext y y'
    simp [Finset.mul_sum, mul_left_comm]

/-- Tensor product `A ⊗ B ∈ C^{F^{X ⊔ Y} × F^{X ⊔ Y}}` of operators on disjoint qudit sets. -/
def opSum {X Y : Type} (A : Op F X) (B : Op F Y) : Op F (X ⊕ Y) :=
  Matrix.of fun x y => A (x ∘ Sum.inl) (y ∘ Sum.inl) * B (x ∘ Sum.inr) (y ∘ Sum.inr)

/-- Tensor product `⊗_i A_i` of operators on the disjoint qudit sets `X i`. -/
def opPi {ι : Type} [Fintype ι] {X : ι → Type} (A : ∀ i, Op F (X i)) : Op F (Σ i, X i) :=
  Matrix.of fun x y => ∏ i, A i (fun a => x ⟨i, a⟩) (fun a => y ⟨i, a⟩)

/-- Tensor product `O₁ ⊗ O₂` of superoperators on disjoint qudit sets. -/
noncomputable def supSum {X₁ Y₁ X₂ Y₂ : Type} [Fintype X₁] [DecidableEq X₁] [Fintype X₂]
    [DecidableEq X₂] (O₁ : SupOp F X₁ Y₁) (O₂ : SupOp F X₂ Y₂) : SupOp F (X₁ ⊕ X₂) (Y₁ ⊕ Y₂) :=
  ofLiouville fun yy xx =>
    liouville O₁ (yy.1 ∘ Sum.inl, yy.2 ∘ Sum.inl) (xx.1 ∘ Sum.inl, xx.2 ∘ Sum.inl) *
      liouville O₂ (yy.1 ∘ Sum.inr, yy.2 ∘ Sum.inr) (xx.1 ∘ Sum.inr, xx.2 ∘ Sum.inr)

/-- `O ⊗ I_L`: a superoperator tensored with the identity superoperator on the qudits `L`
(e.g. the external system `[ℓ]` of Definition 3.27). -/
noncomputable def tensorId {X Y : Type} [Fintype X] [DecidableEq X] (O : SupOp F X Y)
    (L : Type) [Fintype L] [DecidableEq L] : SupOp F (X ⊕ L) (Y ⊕ L) :=
  supSum O (LinearMap.id : SupOp F L L)

/-- Tensor product `⊗_i O_i` of superoperators on the disjoint qudit sets `X i`. -/
noncomputable def supPi {ι : Type} [Fintype ι] [DecidableEq ι] {X Y : ι → Type} [∀ i, Fintype (X i)]
    [∀ i, DecidableEq (X i)] (O : ∀ i, SupOp F (X i) (Y i)) : SupOp F (Σ i, X i) (Σ i, Y i) :=
  ofLiouville fun yy xx => ∏ i,
    liouville (O i) ((fun a => yy.1 ⟨i, a⟩), (fun a => yy.2 ⟨i, a⟩))
      ((fun a => xx.1 ⟨i, a⟩), (fun a => xx.2 ⟨i, a⟩))

/-- The conjugation superoperator `ρ ↦ U ρ V`. -/
noncomputable def sandwich {X : Type} [Fintype X] [DecidableEq X] (U V : Op F X) : SupOp F X X :=
  LinearMap.mulLeft ℂ U ∘ₗ LinearMap.mulRight ℂ V

end Operators

section Support

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {X : Type} [Fintype X] [DecidableEq X]

/-- `A_S ⊗ B` for an operator `A_S` on the qudits of `S ⊆ X` and `B` on the qudits `X \ S`. -/
def splitOp (S : Finset X) (A : Op F ↥S) (B : Op F {x // x ∉ S}) : Op F X :=
  Matrix.of fun y y' =>
    A (fun s => y s) (fun s => y' s) * B (fun s => y s) (fun s => y' s)

/-- `A = A_S ⊗ I_{X \ S}` for some operator `A_S` on the qudits of `S` (Section 3.1, p. 19). -/
def OpSuppIn (A : Op F X) (S : Finset X) : Prop :=
  ∃ AS : Op F ↥S, A = splitOp S AS 1

/-- `O = O_S ⊗ I_{X \ S}` for some superoperator `O_S` on the qudits of `S` (Section 3.1, p. 19),
tested on the product operators `A_S ⊗ B`, which span all operators. -/
def SupSuppIn (O : SupOp F X X) (S : Finset X) : Prop :=
  ∃ OS : SupOp F ↥S ↥S, ∀ (A : Op F ↥S) (B : Op F {x // x ∉ S}),
    O (splitOp S A B) = splitOp S (OS A) B

open Classical in
/-- The support `supp(A)` of an operator: the minimal `S` with `A = A_S ⊗ I_{X \ S}` (p. 19),
written as the intersection of all such `S`. -/
noncomputable def opSupp (A : Op F X) : Finset X :=
  Finset.univ.filter fun x => ∀ S : Finset X, OpSuppIn A S → x ∈ S

open Classical in
/-- The support `supp(O)` of a superoperator `O` on the qudits `X`: the minimal `S` with
`O = O_S ⊗ I_{X \ S}` (p. 19), written as the intersection of all such `S`. -/
noncomputable def supSupp (O : SupOp F X X) : Finset X :=
  Finset.univ.filter fun x => ∀ S : Finset X, SupSuppIn O S → x ∈ S

end Support

section Pauli

variable (F : Type) [Field F] [Fintype F] [DecidableEq F]

/-- The additive character `x ↦ e^{2πi tr_{F_q/F_p}(x)/p}` of `F_q`, `p = char F_q`
(Definition 3.13, p. 23-24). -/
noncomputable def traceChar (x : F) : ℂ :=
  letI := ZMod.algebra F (ringChar F)
  Complex.exp (2 * Real.pi * Complex.I *
    ((Algebra.trace (ZMod (ringChar F)) F x).val : ℂ) / (ringChar F : ℂ))

variable {F}
variable {X : Type} [Fintype X] [DecidableEq X]

/-- The **`n`-qudit Pauli operator** `X^a Z^b = ⊗_i X^{a_i} Z^{b_i}` (Definition 3.16, p. 25):
`X^a Z^b |x⟩ = e^{2πi tr(b·x)/p} |x + a⟩`. -/
noncomputable def pauli (a b : X → F) : Op F X :=
  Matrix.of fun y x => if y = x + a then traceChar F (b ⬝ᵥ x) else 0

/-- The **Pauli superoperator** `ρ ↦ P ρ P'` with `P = X^a Z^b`, `P' = X^{a'} Z^{b'}`
(Definition 3.16, p. 25). -/
noncomputable def pauliSup (a b a' b' : X → F) : SupOp F X X :=
  sandwich (pauli a b) (pauli a' b')

/-- `O` is a Pauli superoperator `ρ ↦ P ρ P'` for `n`-qudit Paulis `P, P'` (Definition 3.16). -/
def IsPauliSup (O : SupOp F X X) : Prop :=
  ∃ a b a' b' : X → F, O = pauliSup a b a' b'

end Pauli

section Gates

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- A **quantum channel**: a completely positive trace-preserving superoperator, in Kraus form
`O(ρ) = Σ_j K_j ρ K_j†` with `Σ_j K_j† K_j = I` (Section 3.1, p. 19). -/
def IsChannel {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (O : SupOp F X Y) : Prop :=
  ∃ (r : ℕ) (K : Fin r → Matrix (Y → F) (X → F) ℂ),
    ∑ j, (K j)ᴴ * K j = 1 ∧ ∀ ρ, O ρ = ∑ j, K j * ρ * (K j)ᴴ

/-- A **gate** on the qudits `X`: a quantum channel `C^{F^X × F^X} → C^{F^X × F^X}`
(Definition 3.12, p. 23). -/
def IsGate {X : Type} [Fintype X] [DecidableEq X] (G : SupOp F X X) : Prop := IsChannel G

/-- A **unitary gate** `G(ρ) = U ρ U†` (Definition 3.12, p. 23). -/
def IsUnitaryGate {X : Type} [Fintype X] [DecidableEq X] (G : SupOp F X X) : Prop :=
  ∃ U ∈ Matrix.unitaryGroup (X → F) ℂ, ∀ ρ, G ρ = U * ρ * Uᴴ

/-- The `|X|`-fold tensor power `H^{⊗X}` of the **Hadamard gate**
`H|x⟩ = q^{-1/2} Σ_z e^{2πi tr(xz)/p} |z⟩` (Definition 3.13, p. 23): entry `(z, x)` is
`q^{-|X|/2} e^{2πi tr(x·z)/p}`. The single-qudit `H` is `hadamardPow (X := Unit)`. -/
noncomputable def hadamardPow {X : Type} [Fintype X] : Op F X :=
  Matrix.of fun z x =>
    traceChar F (x ⬝ᵥ z) / (Real.sqrt (Fintype.card F) : ℂ) ^ Fintype.card X

/-- The single-qudit **Hadamard gate** `H` (Definition 3.13, p. 23); `H⁻¹ = H†`. -/
noncomputable def hadamard : Op F Unit := hadamardPow

/-- The single-qudit **Pauli gate** `X^a|x⟩ = |x + a⟩` (Definition 3.13, p. 24). -/
noncomputable def gateX (a : F) : Op F Unit :=
  Matrix.of fun y x => if y () = x () + a then 1 else 0

/-- The single-qudit **Pauli gate** `Z^a|x⟩ = e^{2πi tr(ax)/p}|x⟩` (Definition 3.13, p. 24). -/
noncomputable def gateZ (a : F) : Op F Unit :=
  Matrix.of fun y x => if y = x then traceChar F (a * x ()) else 0

/-- The two-qudit gate `CX^a|x₁, x₂⟩ = |x₁, a x₁ + x₂⟩` (Definition 3.13, p. 24); qudit `0` is
the control and qudit `1` the target. -/
noncomputable def gateCX (a : F) : Op F (Fin 2) :=
  Matrix.of fun y x => if y 0 = x 0 ∧ y 1 = a * x 0 + x 1 then 1 else 0

/-- The three-qudit gate `CCX^a|x₁, x₂, x₃⟩ = |x₁, x₂, a x₁ x₂ + x₃⟩` (Definition 3.13, p. 24). -/
noncomputable def gateCCX (a : F) : Op F (Fin 3) :=
  Matrix.of fun y x =>
    if y 0 = x 0 ∧ y 1 = x 1 ∧ y 2 = a * x 0 * x 1 + x 2 then 1 else 0

/-- The **initialization gate** `Init_Z(ρ) = |0⟩⟨0|` (Definition 3.13, p. 24), as the linear map
`ρ ↦ tr(ρ) |0⟩⟨0|`, on any set `X` of qudits at once (`Init_Z^{⊗X}`). -/
noncomputable def initZ (X : Type) [Fintype X] [DecidableEq X] : SupOp F X X :=
  ofLiouville fun yy xx => if yy.1 = 0 ∧ yy.2 = 0 ∧ xx.1 = xx.2 then 1 else 0

/-- The **initialization gate** `Init_X(ρ) = |+⟩⟨+|` (Definition 3.13, p. 24), as the linear map
`ρ ↦ tr(ρ) |+⟩⟨+|` with `|+⟩ = q^{-1/2} Σ_x |x⟩`, on any set `X` of qudits at once. -/
noncomputable def initX (X : Type) [Fintype X] [DecidableEq X] : SupOp F X X :=
  ofLiouville fun _ xx =>
    if xx.1 = xx.2 then ((Fintype.card F : ℂ) ^ Fintype.card X)⁻¹ else 0

/-- The single-qudit state `|ψ_α⟩⟨ψ_α|` prepared by `Init_α`: `α = true` is `Init_X` (`|+⟩`),
`α = false` is `Init_Z` (`|0⟩`), and its tensor product over a set of qudits with choices `α`. -/
noncomputable def initState {X : Type} [Fintype X] (α : X → Bool) : Op F X :=
  Matrix.of fun y y' => ∏ v, if α v then ((Fintype.card F : ℂ))⁻¹
    else (if y v = 0 ∧ y' v = 0 then 1 else 0)

/-- The output register word `(f(x|_{[m₁]}), 0^{m-m₂}) ∈ F^m`, `m = max{m₁, m₂}`, of a classical
function gate (Definition 3.13, p. 24). -/
def cfWord {m₁ m₂ : ℕ} (f : (Fin m₁ → F) → (Fin m₂ → F)) (x : Fin (max m₁ m₂) → F) :
    Fin (max m₁ m₂) → F :=
  fun j => if h : j.val < m₂ then f (fun i => x ⟨i.val, lt_of_lt_of_le i.2 (le_max_left _ _)⟩)
    ⟨j.val, h⟩ else 0

/-- The **`ζ`-postselected classical function gate** `CF^ζ_{Z,f}` (Definition 3.13, p. 24):
`ρ ↦ Σ_{x ∈ F^m} ζ_x ⟨x|ρ|x⟩ |f(x|_{[m₁]}), 0^{m-m₂}⟩⟨f(x|_{[m₁]}), 0^{m-m₂}|`. -/
noncomputable def gateCFZ {m₁ m₂ : ℕ} (f : (Fin m₁ → F) → (Fin m₂ → F))
    (ζ : (Fin (max m₁ m₂) → F) → ℂ) : SupOp F (Fin (max m₁ m₂)) (Fin (max m₁ m₂)) :=
  ofLiouville fun yy xx =>
    if xx.1 = xx.2 ∧ yy.1 = cfWord f xx.1 ∧ yy.2 = cfWord f xx.1 then ζ xx.1 else 0

/-- The **`ζ`-postselected classical function gate** `CF^ζ_{X,f}(ρ) =
H^{⊗m} CF^ζ_{Z,f}((H†)^{⊗m} ρ H^{⊗m}) (H†)^{⊗m}` (Definition 3.13, p. 24). -/
noncomputable def gateCFX {m₁ m₂ : ℕ} (f : (Fin m₁ → F) → (Fin m₂ → F))
    (ζ : (Fin (max m₁ m₂) → F) → ℂ) : SupOp F (Fin (max m₁ m₂)) (Fin (max m₁ m₂)) :=
  sandwich hadamardPow (hadamardPow)ᴴ ∘ₗ gateCFZ f ζ ∘ₗ sandwich (hadamardPow)ᴴ hadamardPow

/-- The (unpostselected) classical function gate `CF_{Z,f} = CF^{1⃗}_{Z,f}` (Definition 3.13). -/
noncomputable def gateCFZ₁ {m₁ m₂ : ℕ} (f : (Fin m₁ → F) → (Fin m₂ → F)) :
    SupOp F (Fin (max m₁ m₂)) (Fin (max m₁ m₂)) := gateCFZ f (fun _ => 1)

/-- The (unpostselected) classical function gate `CF_{X,f} = CF^{1⃗}_{X,f}` (Definition 3.13). -/
noncomputable def gateCFX₁ {m₁ m₂ : ℕ} (f : (Fin m₁ → F) → (Fin m₂ → F)) :
    SupOp F (Fin (max m₁ m₂)) (Fin (max m₁ m₂)) := gateCFX f (fun _ => 1)

end Gates

end AdvFTQC.LargeAlphabet


