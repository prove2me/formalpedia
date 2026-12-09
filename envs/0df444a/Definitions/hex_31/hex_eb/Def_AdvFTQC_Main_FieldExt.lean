-- Prove2me | Definitions.hex_31.hex_eb.Def_AdvFTQC_Main_FieldExt
-- name    : AdvFTQC_Main_FieldExt
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T09:01:17.932368+00:00
-- url     : https://prove2.me/theorems/31eb531a-a147-5f85-9ae9-907438fdde3d
-- title:
--   Definition 7.3 and Lemmas 7.2, 7.19 — the inclusion channel $\iota$, the isomorphisms $\phi_{q,q'}$, postselected runs $\mathcal Q[\zeta]$, and the codes $\tilde C=(\phi^{-1})^{\sqcup n'}(C')$
-- statement:
--   Let $\mathbb F_q\subseteq\mathbb F_{q'}$ be finite fields.
--
--   * **The channel $\iota$** (Lemma 7.2, p. 82). For the natural inclusion $\iota:\mathbb F_q\to\mathbb F_{q'}$, the channel $\iota(|x\rangle\langle y|)=|\iota(x)\rangle\langle\iota(y)|$, applied to every qudit of a set $X$ ($\iota^{\sqcup X}$).
--   * **The isomorphisms $\phi_{q,q'}$** (Definition 7.3, p. 85). For $q'=q^\kappa$, $\phi=\phi_{q,q'}:\mathbb F_q^\kappa\to\mathbb F_{q'}$ is a fixed $\mathbb F_q$-linear isomorphism. On basis labels of $X$ blocks of $\kappa$ qudits, $\phi^{\sqcup X}$ applies $\phi$ blockwise; on operators $\phi(|y\rangle\langle y'|)=|\phi(y)\rangle\langle\phi(y')|$. For a superoperator $O'$ over $\mathbb F_{q'}$, $(\phi^{-1})^{\sqcup Y}\circ O'\circ\phi^{\sqcup X}$ is the corresponding superoperator over $\mathbb F_q$.
--   * **The gates of Lemma 7.4** $\{H_*,X_*,Z_*,CX_*,CCX_*,\mathrm{Init}_*\}$ over $\mathbb F_{q'}$, each as a superoperator on its $\bar b\in[3]$ qudits; the gate sets $\mathcal G$ and $\{H_*,X_*,Z_*,CX_*,CCX_*,\mathrm{Init}_*\}$.
--   * **Postselected runs** (Definition 3.18, p. 26). $\mathcal Q[\zeta](\cdot)$ is the superoperator of the $\zeta$-postselected circuit without faults, and $\mathcal Q[*](\cdot)=\{\mathcal Q[\zeta](\cdot):\zeta\}$.
--   * **The codes of Lemma 7.19** (p. 110). For a code $C'$ over $\mathbb F_{q'}$ on $n'$ qudits with $k'$ logical qudits (no gauge qudits) and $\phi=\phi_{r,q'}$, the code $\tilde C=(\phi^{-1})^{\sqcup n'}(C')$ on $n'\kappa$ qudits over $\mathbb F_r$, with $k'\kappa$ logical qudits and encoding map $\widetilde{\mathrm{Enc}}=(\phi^{-1})^{\sqcup n'}\circ\mathrm{Enc}'\circ\phi^{\sqcup k'}$.
--
--   **Formalization Note** $\mathbb F_q\subseteq\mathbb F_{q'}$ is `[Algebra F F']` and $\iota$ is `algebraMap F F'`. $\phi$ is a linear equivalence `(Fin κ → F) ≃ₗ[F] F'`; the $q'$-dimensional qudit $x$ of $X$ is the block $\{x\}\times[\kappa]$ of `X × Fin κ` (block index first). Definition 7.3 prints $\phi(|x\rangle\langle x'|)=|\phi(x)\rangle\langle\phi(y)|$; $\langle\phi(y)|$ is read as $\langle\phi(x')|$, a typo. The qudit map $(\phi^{-1})^{\sqcup n'}$ sends the coset state of $c+(C'_Z\cap C'^\perp_X)$ to that of $\phi^{-1}(c)+\phi^{-1}(C'_Z\cap C'^\perp_X)$, so "$(\phi^{-1})^{\sqcup n'}(C')$" is read as $\tilde C_Z=\phi^{-1}(C'_Z)$ and $\tilde C_X^\perp=\phi^{-1}(C'^\perp_X)$, i.e. $\tilde C_X=(\phi^{-1}(C'^\perp_X))^\perp$. This is the reading under which $\widetilde{\mathrm{Enc}}$ is a CSS encoding map of $\tilde C$, as Lemma 7.19 states; unless the standard dot product on blocks is $\mathrm{tr}(\mu\,\phi(x)\phi(y))$ for some $\mu$, $\phi^{-1}(C'_X)$ itself is in general a different space (e.g. $\mathbb F_3\subset\mathbb F_9$, $\phi(a,b)=a+bi$, $C'_X=\mathrm{span}\{(1,i)\}$). `SimGate`, `phiLabelsProd`, `phiOp`, `conjOp`, `postRun`, `IsGateG` and `IsGateNoCF` repeat mission VI's declarations of the same names (mission VI indexes blocks by $\Sigma$-types for `phiLabels`; here only the product form is used). Drafts cannot import drafts.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Lemma 7.2, p. 82; Definition 7.3, p. 85; Lemma 7.4, p. 85; Lemma 7.19, p. 110; Definition 3.18, p. 26

import Mathlib
import Definitions.hex_bd.hex_66.Def_AdvFTQC_Main_GateSet

open scoped BigOperators Matrix

namespace AdvFTQC.Main

/-!
# Field extensions: the inclusion `ι`, the isomorphisms `ϕ_{q,q'}`, postselected runs, and the
# codes `C̃ = (ϕ^{-1})^{⊔n}(C')`

N. P. Breuckmann, L. Golowich, U. Vazirani, *Fault-Tolerant Quantum Computation with Adversarial
Errors*, arXiv:2608.16857v2: Definition 3.18 (`Q[ζ](·)`, `Q[∗](·)`, p. 26), Lemma 7.2 (the channel
`ι`, p. 82), Definition 7.3 (p. 85), Lemma 7.4 (the gates `{H*, X*, Z*, CX*, CCX*, Init*}`, p. 85) and
Lemma 7.19 (the codes `C̃_α` and encoding maps `Ẽnc_α`, p. 110).

**Formalization Note.**
* `F` is `F_q` and `F'` an extension field `F_{q'}` (`[Algebra F F']`). The inclusion
  `ι : F_q → F_{q'}` is `algebraMap F F'`; the channel `ι(|x⟩⟨y|) = |ι(x)⟩⟨ι(y)|` of Lemma 7.2 on a
  set `X` of qudits is `iotaOp X` (`pushOp` along the injective label map `x ↦ ι ∘ x`).
* For `q' = q^κ` the fixed `F_q`-linear isomorphism `ϕ_{q,q'} : F_q^κ ≅ F_{q'}` of Definition 7.3 is a
  linear equivalence `φ : (Fin κ → F) ≃ₗ[F] F'`. On computational-basis labels, `ϕ^{⊔X}` is
  `phiLabelsProd X φ : ((X × Fin κ) → F) ≃ (X → F')`: the `q'`-dimensional qudit `x ∈ X` is the
  block `{x} × [κ]` of `q`-dimensional qudits (block index first). On operators
  `ϕ(|y⟩⟨y'|) = |ϕ(y)⟩⟨ϕ(y')|` is the reindexing `phiOp` (Definition 7.3 prints `|ϕ(x)⟩⟨ϕ(y)|` for
  `ϕ(|x⟩⟨x'|)`, a typo). `(ϕ^{-1})^{⊔Y} ∘ O' ∘ ϕ^{⊔X}` is `conjOp`.
* `Q.postRun ζ` is the superoperator `Q[ζ](·)` (no fault) of Definition 3.18, as in mission V;
  `Q[∗](·) = {Q[ζ](·) : ζ}`.
* **The codes of Lemma 7.19.** `C̃ = (ϕ^{-1})^{⊔n'}(C')` is `phiCode φ C'`: the qudit map
  `(ϕ^{-1})^{⊔n'}` sends the coset state `|c + (C'_Z ∩ C'^⊥_X)⟩` to the coset state of
  `ϕ^{-1}(c) + ϕ^{-1}(C'_Z ∩ C'^⊥_X)`, so it is applied to the code `C'_Z` and to the stabilizer
  space `C'^⊥_X`: `C̃_Z = ϕ^{-1}(C'_Z)` and `C̃_X = (ϕ^{-1}(C'^⊥_X))^⊥`. The encoding map is
  `Ẽnc = (ϕ^{-1})^{⊔n'} ∘ Enc' ∘ ϕ^{⊔k'}` on linear lifts, with logical register `K' × [κ]`. (Unless the
  standard dot product on blocks is `tr(μ ϕ(x) ϕ(y))` for some `μ`, `ϕ^{-1}(C'_X)` is in general not
  `(ϕ^{-1}(C'^⊥_X))^⊥`, e.g. for `F_3 ⊂ F_9`, `ϕ(a, b) = a + b i`, `C'_X = span{(1, i)}`; the reading above is the one
  for which `Ẽnc` is a CSS encoding map of `C̃`, as Lemma 7.19 states.)
-/

section Labels

variable {F F' : Type} [Field F] [Field F'] [Algebra F F']

/-- `ϕ^{⊔X}` on computational-basis labels (Definition 7.3): `y ↦ (x ↦ φ(y(x, ·)))`, for the
`F_q`-linear isomorphism `φ : F_q^K ≅ F_{q'}`; the qudit `x` of `X` is the block `{x} × K`. -/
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
(Lemma 7.19, Corollary 7.18). -/
noncomputable def conjOp {A B X Y : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (e : (A → F) ≃ (X → F')) (e' : (B → F) ≃ (Y → F')) (O' : AdvFTQC.Gadgets.SupOp F' X Y) : AdvFTQC.Gadgets.SupOp F A B :=
  (Matrix.reindexLinearEquiv ℂ ℂ e' e').symm.toLinearMap ∘ₗ O' ∘ₗ phiOp e

/-- The map of operators induced by a map of basis labels `g`:
`|x⟩⟨x'| ↦ |g(x)⟩⟨g(x')|`, i.e. `(Pρ)_{y,y'} = Σ_{g(x) = y, g(x') = y'} ρ_{x,x'}`. -/
noncomputable def pushOp {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (g : (X → F) → (Y → F')) : AdvFTQC.Gadgets.Op F X →ₗ[ℂ] AdvFTQC.Gadgets.Op F' Y where
  toFun ρ := Matrix.of fun y y' => ∑ x, ∑ x', if g x = y ∧ g x' = y' then ρ x x' else 0
  map_add' ρ σ := by
    ext y y'
    simp only [Matrix.of_apply, Matrix.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x' _ => ?_
    split_ifs <;> simp
  map_smul' c ρ := by
    ext y y'
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    split_ifs <;> simp

variable [Algebra F F']

/-- **The channel `ι^{⊔X}`** of Lemma 7.2 (p. 82): `ι(|x⟩⟨y|) = |ι(x)⟩⟨ι(y)|` on every qudit of `X`,
for the natural inclusion `ι : F_q → F_{q'}`. -/
noncomputable def iotaOp (X : Type) [Fintype X] [DecidableEq X] : AdvFTQC.Gadgets.Op F X →ₗ[ℂ] AdvFTQC.Gadgets.Op F' X :=
  pushOp fun x => fun v => algebraMap F F' (x v)

end Operators

section SimGates

variable (F' : Type) [Field F'] [Fintype F'] [DecidableEq F']

/-- The gates `{H*, X*, Z*, CX*, CCX*, Init*}` of Lemma 7.4 over `F_{q'}` (as in mission VI):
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

/-- The full gate set `G = {H*, X*, Z*, CX*, CCX*, Init*, CF*}` (every gate of `Gate`). -/
def IsGateG (_ : Gate F N M) : Prop := True

/-- The gate set `{H*, X*, Z*, CX*, CCX*, Init*}` of Lemma 7.4 (no classical function gates). -/
def IsGateNoCF : Gate F N M → Prop
  | Gate.cf _ _ _ _ _ _ => False
  | _ => True

end GateSets

section Runs

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {N I O M : Type} {T : ℕ} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
  [Fintype O] [DecidableEq O]

/-- The superoperator `Q[ζ](·)` of the `ζ`-postselected circuit without faults (Definition 3.18,
p. 26): `ρ ↦ tr_{N∖N_out}((Q_T[ζ] ∘ ⋯ ∘ Q_1[ζ])(ρ ⊗ |0⟩⟨0|_{N∖N_in}))`, through its action on the
matrix units `|x⟩⟨x'|` (as in missions V and VI). -/
noncomputable def Circuit.postRun (Q : Circuit F N I O M T) (ζ : M → ℂ) : AdvFTQC.Gadgets.SupOp F I O :=
  AdvFTQC.Gadgets.ofLiouville fun aa xx =>
    ptraceTo Q.outE ((List.finRange T).foldl (fun X t => Q.step t ζ X)
      (embedZero Q.inE (Matrix.single xx.1 xx.2 1))) aa.1 aa.2

/-- The set `Q[∗](·) = {Q[ζ](·) : ζ ∈ C^M}` of the superoperators of all postselections of `Q`
(Definition 3.18; Theorems 6.1 and 7.1). -/
def Circuit.postRuns (Q : Circuit F N I O M T) : Set (AdvFTQC.Gadgets.SupOp F I O) :=
  {O' | ∃ ζ : M → ℂ, O' = Q.postRun ζ}

end Runs

section Curry

variable {R : Type} [Semiring R] {X Y : Type}

/-- `(X × Y → R) → (X → Y → R)` as a linear map. -/
def curryLin : ((X × Y) → R) →ₗ[R] (X → Y → R) :=
  LinearMap.pi fun x => LinearMap.pi fun y => LinearMap.proj (x, y)

/-- `(X → Y → R) → (X × Y → R)` as a linear map. -/
def uncurryLin : (X → Y → R) →ₗ[R] ((X × Y) → R) :=
  LinearMap.pi fun p => LinearMap.proj p.2 ∘ₗ LinearMap.proj p.1

end Curry

section PhiCode

variable {F F' : Type} [Field F] [Fintype F] [DecidableEq F] [Field F'] [Fintype F']
  [DecidableEq F'] [Algebra F F']
variable {κ : ℕ} {V' K' : Type} [Fintype V'] [DecidableEq V'] [Fintype K'] [DecidableEq K']

/-- `(ϕ^{-1})^{⊔V'}` on vectors: `w ∈ F_{q'}^{V'} ↦ ((v, j) ↦ φ^{-1}(w(v))(j)) ∈ F_q^{V' × [κ]}`. -/
def phiInvLin (φ : (Fin κ → F) ≃ₗ[F] F') : (V' → F') →ₗ[F] ((V' × Fin κ) → F) :=
  uncurryLin ∘ₗ LinearMap.compLeft φ.symm.toLinearMap V'

/-- `ϕ^{⊔K'}` on logical inputs (empty gauge register):
`x ∈ F_q^{K' × [κ]} ↦ (k ↦ φ(x(k, ·))) ∈ F_{q'}^{K'}`. -/
def phiInLin (φ : (Fin κ → F) ≃ₗ[F] F') : (((K' × Fin κ) ⊕ Empty) → F) →ₗ[F] ((K' ⊕ Empty) → F') :=
  LinearMap.funLeft F F' (Sum.elim id Empty.elim) ∘ₗ LinearMap.compLeft φ.toLinearMap K' ∘ₗ
    curryLin ∘ₗ LinearMap.funLeft F F Sum.inl

/-- **The code `C̃ = (ϕ^{-1}_{r,q'})^{⊔n'}(C')` with encoding map
`Ẽnc = (ϕ^{-1}_{r,q'})^{⊔n'} ∘ Enc' ∘ ϕ^{⊔k'}_{r,q'}`** (Lemma 7.19, p. 110), for a code `C'` over
`F_{q'}` on the qudits `V'` with logical qudits `K'` and empty gauge register: qudits `V' × [κ]`,
logical qudits `K' × [κ]`, `C̃_Z = ϕ^{-1}(C'_Z)`, `C̃_X = (ϕ^{-1}(C'^⊥_X))^⊥` (see the module note). -/
def phiCode (φ : (Fin κ → F) ≃ₗ[F] F') (C' : EncodedCode F' V' K' Empty) :
    EncodedCode F (V' × Fin κ) (K' × Fin κ) Empty where
  CX := AdvFTQC.ErrorCorrection.dual (((AdvFTQC.ErrorCorrection.dual C'.CX).restrictScalars F).map (phiInvLin φ))
  CZ := (C'.CZ.restrictScalars F).map (phiInvLin φ)
  enc := phiInvLin φ ∘ₗ C'.enc.restrictScalars F ∘ₗ phiInLin φ

end PhiCode

end AdvFTQC.Main


