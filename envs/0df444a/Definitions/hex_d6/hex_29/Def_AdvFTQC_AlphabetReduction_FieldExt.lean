-- Prove2me | Definitions.hex_d6.hex_29.Def_AdvFTQC_AlphabetReduction_FieldExt
-- name    : AdvFTQC_AlphabetReduction_FieldExt
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T09:01:53.437064+00:00
-- url     : https://prove2.me/theorems/d629c967-8e26-5784-85fd-a780ea04a635
-- title:
--   Definition 7.3 — the isomorphisms $\phi_{q,q'}:\mathbb F_q^\kappa\cong\mathbb F_{q'}$ on labels and operators; the gates of Lemma 7.4 over $\mathbb F_{q'}$; postselected runs
-- statement:
--   Let $q$ be a prime power, $\kappa\in\mathbb N$ and $q'=q^\kappa$, so that $\mathbb F_q\subseteq\mathbb F_{q'}$ (Definition 7.3, p. 85).
--
--   * $\phi=\phi_{q,q'}:\mathbb F_q^\kappa\to\mathbb F_{q'}$ is a fixed $\mathbb F_q$-linear isomorphism. On computational-basis labels of $X$ blocks of $\kappa$ qudits, $\phi^{\sqcup X}:(\mathbb F_q^\kappa)^X\to\mathbb F_{q'}^X$ applies $\phi$ blockwise. On operators, $\phi(|y\rangle\langle y'|)=|\phi(y)\rangle\langle\phi(y')|$.
--   * For a superoperator $O'$ over $\mathbb F_{q'}$, $(\phi^{-1})^{\sqcup Y}\circ O'\circ\phi^{\sqcup X}$ is the corresponding superoperator over $\mathbb F_q$.
--   * The gates $\{H_*,X_*,Z_*,CX_*,CCX_*,\mathrm{Init}_*\}$ of Lemma 7.4 over $\mathbb F_{q'}$, each as a superoperator on its $\bar b\in[3]$ qudits.
--   * The gate sets $\{H_*,X_*,Z_*,CX_*,CCX_*,\mathrm{Init}_*\}$ (Lemma 7.4), $\{CX_*,CCX_*,\mathrm{Init}_*\}$ (Claim 7.5), the full set $\mathcal G$, and $\mathcal G$ without $CF_{X,*}$.
--   * $\mathcal Q[\zeta](\cdot)$: the superoperator of a $\zeta$-postselected circuit without faults (Definition 3.18).
--   * The basis maps $|x,x'\rangle\mapsto|x,x'+A(x)\rangle$ and $|x_1,x_2,x'\rangle\mapsto|x_1,x_2,x'+B(x_1,x_2)\rangle$ of Claim 7.5.
--
--   **Formalization Note** $\mathbb F_q\subseteq\mathbb F_{q'}$ is `[Algebra F F']` with $|F'|=|F|^\kappa$. The paper fixes an isomorphism $K\cong[\kappa]$ for the logical qudits $K$ of $D_\alpha$ and composes it with $\phi_{q,q'}$; here $\phi$ is a linear equivalence `(K → F) ≃ₗ[F] F'` for a finite type `K` of size $\kappa$, which merges the two. Definition 7.3 prints $\phi(|x\rangle\langle x'|)=|\phi(x)\rangle\langle\phi(y)|$; $\langle\phi(y)|$ is read as $\langle\phi(x')|$, a typo. `postRun` repeats mission V's `Circuit.postRun`, and `IsGateG` repeats mission V's definition of the same name.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Definition 7.3, p. 85; Lemma 7.4 and Claim 7.5, pp. 85-86; Definition 3.18, p. 26

import Mathlib
import Definitions.hex_90.hex_d1.Def_AdvFTQC_AlphabetReduction_LogicalOps
import Definitions.hex_8e.hex_ef.Def_AdvFTQC_ErrorCorrection_LogicalOps

open scoped BigOperators Matrix

namespace AdvFTQC.AlphabetReduction

/-!
# Field extensions `F_q ⊆ F_{q'}`, the isomorphisms `ϕ_{q,q'}`, gates over `F_{q'}` and runs

N. P. Breuckmann, L. Golowich, U. Vazirani, *Fault-Tolerant Quantum Computation with Adversarial
Errors*, arXiv:2608.16857v2: Definition 7.3 (p. 85), Lemma 7.4 and Claim 7.5 (pp. 85-86),
Definition 3.18 (`Q[ζ](·)`, p. 26).

**Formalization Note.**
* `F` is `F_q` and `F'` is `F_{q'}`, `q' = q^κ`: finite fields with `[Algebra F F']` (the
  `F_q`-linear structure of `F_{q'}`) and `card F' = (card F)^κ`. The fixed `F_q`-linear
  isomorphism `ϕ_{q,q'} : F_q^κ ≅ F_{q'}` is a linear equivalence `φ : (K → F) ≃ₗ[F] F'` for a
  finite type `K` of size `κ` (the paper fixes `K ≅ [κ]` and composes; here the two are merged).
* `ϕ^{⊔X}` on basis labels is `phiLabels φ : ((Σ _ : X, K) → F) ≃ (X → F')`,
  `y ↦ (x ↦ φ(y(x, ·)))`, and `phiLabelsProd φ` is the same for `X × K`. On operators,
  `ϕ(|y⟩⟨y'|) = |ϕ(y)⟩⟨ϕ(y')|` is the reindexing `phiOp e` along such an equivalence `e`
  (Definition 7.3 prints `|ϕ(x)⟩⟨ϕ(y)|`, a typo for `|ϕ(x)⟩⟨ϕ(x')|`).
* `(ϕ^{-1})^{⊔Y} ∘ O' ∘ ϕ^{⊔X}` for a superoperator `O'` over `F'` is `conjOp e e' O'`.
* `SimGate F'` lists the gates `{H*, X*, Z*, CX*, CCX*, Init*}` of Lemma 7.4 over `F_{q'}`
  (`H*` is `H` and `H†`); `SimGate.sup g` is the gate as a superoperator on `Fin (arity g)` qudits,
  the `b̄`-qudit gate of Lemma 7.4.
* `Q.postRun ζ` is `Q[ζ](·)` (no fault), as in mission V.
-/

section Labels

variable {F F' : Type} [Field F] [Field F'] [Algebra F F']

/-- `ϕ^{⊔X}` on computational-basis labels (Definition 7.3): `y ↦ (x ↦ φ(y(x, ·)))`, for the
`F_q`-linear isomorphism `φ : F_q^K ≅ F_{q'}`. -/
def phiLabels {K : Type} (X : Type) (φ : (K → F) ≃ₗ[F] F') : ((Σ _ : X, K) → F) ≃ (X → F') :=
  (Equiv.piCurry fun (_ : X) (_ : K) => F).trans (Equiv.piCongrRight fun _ => φ.toEquiv)

/-- `ϕ^{⊔X}` on labels for the product `X × K` (the logical register `(F_q^κ)^{k'}` of the
concatenated code, Definition 7.13). -/
def phiLabelsProd {K : Type} (X : Type) (φ : (K → F) ≃ₗ[F] F') : ((X × K) → F) ≃ (X → F') :=
  (Equiv.curry X K F).trans (Equiv.piCongrRight fun _ => φ.toEquiv)

end Labels

section Operators

variable {F F' : Type} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F']
  [DecidableEq F']

/-- `ϕ` on operators along an equivalence of basis labels `e`: `|y⟩⟨y'| ↦ |e(y)⟩⟨e(y')|`
(Definition 7.3). -/
noncomputable def phiOp {A X : Type} [Fintype A] [DecidableEq A] [Fintype X] [DecidableEq X]
    (e : (A → F) ≃ (X → F')) : AdvFTQC.Gadgets.Op F A →ₗ[ℂ] AdvFTQC.Gadgets.Op F' X :=
  (Matrix.reindexLinearEquiv ℂ ℂ e e).toLinearMap

/-- `(ϕ^{-1})^{⊔Y} ∘ O' ∘ ϕ^{⊔X}`: a superoperator `O'` over `F_{q'}` conjugated to `F_q`-qudits
(Lemma 7.9, Definition 7.8, Lemma 7.15). -/
noncomputable def conjOp {A B X Y : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : (A → F) ≃ (X → F')) (e' : (B → F) ≃ (Y → F')) (O' : AdvFTQC.Gadgets.SupOp F' X Y) : AdvFTQC.Gadgets.SupOp F A B :=
  (Matrix.reindexLinearEquiv ℂ ℂ e' e').symm.toLinearMap ∘ₗ O' ∘ₗ phiOp e

end Operators

section SimGates

variable (F' : Type) [Field F'] [Fintype F'] [DecidableEq F']

/-- The gates `G = {H*, X*, Z*, CX*, CCX*, Init*}` of Lemma 7.4 over `F_{q'}`:
`had false` is `H`, `had true` is `H†`; `pauliX a`, `pauliZ a` are `X^a`, `Z^a`; `cx a`, `ccx a`
are `CX^a`, `CCX^a`; `init true`, `init false` are `Init_X`, `Init_Z` (Definition 3.13). -/
inductive SimGate : Type
  | had (dagger : Bool)
  | pauliX (a : F')
  | pauliZ (a : F')
  | cx (a : F')
  | ccx (a : F')
  | init (α : Bool)

variable {F'}

/-- The number `b̄` of qudits a gate of `SimGate` acts on. -/
def SimGate.arity : SimGate F' → ℕ
  | SimGate.had _ => 1
  | SimGate.pauliX _ => 1
  | SimGate.pauliZ _ => 1
  | SimGate.cx _ => 2
  | SimGate.ccx _ => 3
  | SimGate.init _ => 1

/-- The gate as a superoperator on its `b̄` qudits `Fin b̄` (Definition 3.13): a unitary `U` acts as
`ρ ↦ U ρ U†`; `Init_X`, `Init_Z` as in mission I. -/
noncomputable def SimGate.sup : (g : SimGate F') → AdvFTQC.Gadgets.SupOp F' (Fin g.arity) (Fin g.arity)
  | SimGate.had false => placeSup (unitEmb (0 : Fin 1)) (AdvFTQC.Gadgets.sandwich AdvFTQC.Gadgets.hadamard (AdvFTQC.Gadgets.hadamard)ᴴ)
  | SimGate.had true => placeSup (unitEmb (0 : Fin 1)) (AdvFTQC.Gadgets.sandwich (AdvFTQC.Gadgets.hadamard)ᴴ AdvFTQC.Gadgets.hadamard)
  | SimGate.pauliX a => placeSup (unitEmb (0 : Fin 1)) (AdvFTQC.Gadgets.sandwich (AdvFTQC.Gadgets.gateX a) (AdvFTQC.Gadgets.gateX a)ᴴ)
  | SimGate.pauliZ a => placeSup (unitEmb (0 : Fin 1)) (AdvFTQC.Gadgets.sandwich (AdvFTQC.Gadgets.gateZ a) (AdvFTQC.Gadgets.gateZ a)ᴴ)
  | SimGate.cx a => AdvFTQC.Gadgets.sandwich (AdvFTQC.Gadgets.gateCX a) (AdvFTQC.Gadgets.gateCX a)ᴴ
  | SimGate.ccx a => AdvFTQC.Gadgets.sandwich (AdvFTQC.Gadgets.gateCCX a) (AdvFTQC.Gadgets.gateCCX a)ᴴ
  | SimGate.init true => placeSup (unitEmb (0 : Fin 1)) (AdvFTQC.Gadgets.initX Unit)
  | SimGate.init false => placeSup (unitEmb (0 : Fin 1)) (AdvFTQC.Gadgets.initZ Unit)

end SimGates

section GateSets

variable {F : Type} [Field F] [Fintype F] [DecidableEq F] {N M : Type}

/-- The full gate set `G = {H*, X*, Z*, CX*, CCX*, Init*, CF*}` (as in mission V). -/
def IsGateG (_ : Gate F N M) : Prop := True

/-- The gate set `{H*, X*, Z*, CX*, CCX*, Init*}` of Lemma 7.4 (no classical function gates). -/
def IsGateNoCF : Gate F N M → Prop
  | Gate.cf _ _ _ _ _ _ => False
  | _ => True

/-- The gate set `{CX*, CCX*, Init*}` of Claim 7.5 (bilinear maps). -/
def IsCXCCXInit : Gate F N M → Prop
  | Gate.cx _ _ => True
  | Gate.ccx _ _ => True
  | Gate.init _ _ => True
  | _ => False

/-- The gate set `{H*, X*, Z*, CX*, CCX*, Init*, CF_{Z,*}}` (Definition 7.6, the circuit `Q''` of the
proof of Lemma 7.15): no `CF_{X,*}` gates. -/
def IsGateNoCFX : Gate F N M → Prop
  | Gate.cf true _ _ _ _ _ => False
  | _ => True

end GateSets

section Runs

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {N I O M : Type} {T : ℕ} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O]

/-- The superoperator `Q[ζ](·)` of the `ζ`-postselected circuit without faults (Definition 3.18,
p. 26): `ρ ↦ tr_{N∖N_out}((Q_T[ζ] ∘ ⋯ ∘ Q_1[ζ])(ρ ⊗ |0⟩⟨0|_{N∖N_in}))`, through its action on the
matrix units `|x⟩⟨x'|` (as in mission V). -/
noncomputable def Circuit.postRun (Q : Circuit F N I O M T) (ζ : M → ℂ) : AdvFTQC.Gadgets.SupOp F I O :=
  AdvFTQC.Gadgets.ofLiouville fun aa xx =>
    ptraceTo Q.outE ((List.finRange T).foldl (fun X t => Q.step t ζ X)
      (embedZero Q.inE (Matrix.single xx.1 xx.2 1))) aa.1 aa.2

end Runs

section LinearMaps

variable {F : Type} [Field F]

/-- The basis map `|x, x'⟩ ↦ |x, x' + A(x)⟩` of Claim 7.5 for a linear map `A : F^m → F^n`, on the
qudits `[m] ⊔ [n]`. -/
def addLinMap {m n : ℕ} (A : (Fin m → F) →ₗ[F] (Fin n → F)) (x : (Fin m ⊕ Fin n) → F) :
    (Fin m ⊕ Fin n) → F :=
  Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr + A (x ∘ Sum.inl))

/-- The basis map `|x₁, x₂, x'⟩ ↦ |x₁, x₂, x' + B(x₁, x₂)⟩` of Claim 7.5 for a bilinear map
`B : F^{m₁} × F^{m₂} → F^n`, on the qudits `[m₁] ⊔ [m₂] ⊔ [n]`. -/
def addBilinMap {m₁ m₂ n : ℕ} (B : (Fin m₁ → F) →ₗ[F] (Fin m₂ → F) →ₗ[F] (Fin n → F))
    (x : (Fin m₁ ⊕ Fin m₂ ⊕ Fin n) → F) : (Fin m₁ ⊕ Fin m₂ ⊕ Fin n) → F :=
  Sum.elim (x ∘ Sum.inl) (Sum.elim (x ∘ Sum.inr ∘ Sum.inl)
    (x ∘ Sum.inr ∘ Sum.inr + B (x ∘ Sum.inl) (x ∘ Sum.inr ∘ Sum.inl)))

end LinearMaps

end AdvFTQC.AlphabetReduction


