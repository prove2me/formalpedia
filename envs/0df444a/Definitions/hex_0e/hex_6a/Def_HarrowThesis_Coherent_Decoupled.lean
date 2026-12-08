-- Prove2me | Definitions.hex_0e.hex_6a.Def_HarrowThesis_Coherent_Decoupled
-- name    : HarrowThesis_Coherent_Decoupled
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:39:08.249809+00:00
-- url     : https://prove2.me/theorems/0e6a877e-e130-5dcf-9ac0-7a58bb7518ab
-- title:
--   Incoherent and coherent decoupling (Definitions 1.12–1.14), decoupled resource inequalities (Definition 1.21), and pure resources
-- statement:
--   The **decoupling defect** of a state $\sigma^{ZQ}$ is $\|\sigma^{ZQ}-\sigma^Z\otimes\sigma^Q\|_1$ (Eq. (1.9)). An input of a protocol is an **extension** $\Upsilon^{RA'B'}\supseteq\Omega$ of its test state on a reference system $R$ of any finite dimension.
--
--   * **$\varepsilon$-incoherent decoupling** (Definition 1.12, p. 34), `Protocol.IsIncDecoupled`: in the QQ formalism, for every extension $\Upsilon$ the final state $\sigma^{ZRAB}$ of the protocol that retains the copies $Z$ of the classical resource's variables satisfies $\|\sigma^{ZRAB}-\sigma^Z\otimes\sigma^{RAB}\|_1\le\varepsilon$.
--   * **$\varepsilon$-coherent decoupling of input resources** (Definition 1.13, p. 34), `Protocol.IsCohDecoupledIn`: in the QP formalism (all channels and local operations isometrically extended), there are local isometries $W_A(z)$ of Alice and $W_B(z)$ of Bob on their junk, conditioned on the classical message $z$ (and fixed independently of the input), such that for every extension $\Upsilon$ the corrected final state satisfies $\|\sigma^{ZRABE}-\sigma^Z\otimes\sigma^{RABE}\|_1\le\varepsilon$; here $A$, $B$ comprise the outputs and the junk of Alice and Bob, $E$ the environments of the channels.
--   * **$\varepsilon$-coherent decoupling of output resources** (Definition 1.14, p. 35), `Protocol.IsCohDecoupledOut`: the protocol outputs $(\mathcal P_2\otimes\mathcal P_1:\Omega_2\otimes\Omega_1)$, a quantum resource $\mathcal P_2$ and a classical resource $\mathcal P_1$. $Z$ consists of a copy of the classical input $A_1$ of $\mathcal P_1$, fed with the uniformly distributed message, of the classical outputs of $\mathcal P_1$ (Bob's $B_1$), and of the side outputs of the resource used. There are message-controlled local isometries on the junk such that, for every extension $\Upsilon\supseteq\Omega_2$, the corrected final state satisfies $\|\sigma^{ZQ}-\sigma^Z\otimes\sigma^Q\|_1\le\varepsilon$, $Q$ comprising the reference, the quantum outputs, the junk and the environments.
--
--   **Decoupled resource inequalities** (Definition 1.21, p. 37): `IncDecGeIn α γ β` ($\alpha+\gamma\ge\beta$ with the classical $\gamma$ incoherently decoupled) and `CohDecGeIn α γ β` (coherently decoupled) hold if for any $\delta>0$ there is an integer $k\ge1$ such that for any $\varepsilon>0$ and all sufficiently large $n$ there is an $\varepsilon$-valid protocol $\mathbf P^{(n)}$ on $((\alpha+\gamma)_{\lfloor n/k\rfloor})^{\times k}$ with $\|\mathbf P^{(n)}[\cdot]-\mathbf S[\beta_{\lfloor(1-\delta)n\rfloor}]\|\le\varepsilon$ (Definition 1.16) for which the entries of $\gamma$ are $\varepsilon$-(coherently) decoupled. `CohDecGeOut α β γ` ($\alpha\ge\beta+\gamma$ with the classical output $\gamma$ coherently decoupled) is the same with protocols on $(\alpha_{\lfloor n/k\rfloor})^{\times k}$ that come $\varepsilon$-close to $\mathbf S[\beta_m]\otimes\mathbf S[\gamma_m]$, $m=\lfloor(1-\delta)n\rfloor$, with $\gamma_m$ $\varepsilon$-coherently decoupled (Definition 1.14).
--
--   A resource $\beta$ is **pure** (pp. 35, 43; "pure resources (i.e. isometries)") if every finite resource of every $\beta_n$ is an isometry (a pure state, for a static resource).
--
--   **Formalization Note** Definitions 1.12–1.14 are informal about which systems are compared; the reading here follows §1.1.1 and the proofs of Rules I and O (§§3.5.1–3.5.2). $Z$ holds the copies of the classical variables; everything else is quantum. Since Alice and Bob know the classical message, the junk in their laboratories may be reset or rotated by local operations conditioned on it (p. 23: a measured subsystem "may be set to a standard state |0⟩ … by a local unitary conditional upon the measurement outcome"; p. 87: "Bob performs some unitary $U_x$ on his part of $Q$"). These corrections act only on the junk, not on the outputs, the reference or the channel environments. In Definition 1.13 the printed "copies of all the classical variables associated with the resource $(\mathcal N:\omega)^{\ell'}$" is read as the classical resource $(\overline{\mathcal N}:\overline\omega)^{\ell}$, which is the resource being decoupled. Definition 1.14 does not say with which input the classical resource is tested; the uniform message is the one used in the proof of Rule O (p. 89) and in the discussion on p. 81 ("the classical message be (almost) uniformly random"). The output $\mathbf S[(\beta+\gamma)_m]$ of Definition 1.16 is written as $\mathbf S[\beta_m]\otimes\mathbf S[\gamma_m]$, the form $(\mathcal P_2\otimes\mathcal P_1)$ of Definition 1.14: the two are the same finite resource up to a regrouping of Alice's and of Bob's subsystems. The isometry condition $W^\dagger W=1$ uses classical decidable equality on the junk types.
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Definitions 1.12–1.14, pp. 34–35, and Definition 1.21, p. 37

import Mathlib
import Definitions.hex_91.hex_01.Def_HarrowThesis_Coherent_QPEval

/-!
# Incoherent and coherent decoupling, and decoupled resource inequalities
(Harrow, Definitions 1.12–1.14 and 1.21)

Harrow, *Applications of coherent classical communication and the Schur transform to quantum
information theory*, arXiv:quant-ph/0512255v1, Definitions 1.12, 1.13, 1.14 (pp. 34–35) and 1.21
(p. 37); the conventions of §1.1.1 (pp. 21–24) and the proofs of Rules I and O (§§3.5.1–3.5.2,
pp. 87–90) fix the reading of the informal parts:

* `Z` holds copies of all the classical variables of the classical resource; every other system
  (the reference `R` of the input, the outputs, and in the QP formalism the environments of the
  channels and the junk of Alice's and Bob's isometrically extended local operations) is quantum;
* in the QP formalism Alice and Bob know the classical messages, so the junk in their laboratories
  may be corrected by local isometries conditioned on the message (p. 23: "the leftover state of
  such a subsystem may be set to a standard state |0⟩ (and hence decoupled from the rest of the
  system) by a local unitary conditional upon the measurement outcome"; p. 87: "Bob performs some
  unitary `U_x` on his part of `Q`, almost decoupling it from `x`").
-/

open scoped Matrix ComplexOrder MatrixMap

set_option warn.classDefReducibility false

namespace HarrowThesis.Coherent

/-- The **decoupling defect** `‖σ^{ZQ} − σ^Z ⊗ σ^Q‖₁` of a state on `Z Q` (Eq. (1.9)). -/
noncomputable def decGap {Z Q : Type} [Fintype Z] [Fintype Q] [DecidableEq Z] [DecidableEq Q]
    (σ : Matrix (Z × Q) (Z × Q) ℂ) : ℝ :=
  HarrowThesis.Resources.traceNorm (σ - Matrix.kroneckerMap (· * ·) (HarrowThesis.Resources.ptraceSnd σ) (HarrowThesis.Resources.ptraceFst σ))

/-- `ζ` is an **extension** `ζ^{R A′B′} ⊇ Ω` of the test state of the slot `t` on a reference
system `R = Fin k` (p. 23, Definition 1.12: `Υ^{RA′A*B*} ⊇ Ω^{A*B*}`): a state whose restriction to
the relative inputs `A^rel B^rel` is `Ω`. -/
def IsInputExtension (t : Slot) {k : ℕ} (ζ : Matrix (Fin k × t.In) (Fin k × t.In) ℂ) : Prop :=
  HarrowThesis.Resources.IsDensity ζ ∧ t.relPart (HarrowThesis.Resources.ptraceFst ζ) = t.ω

/-- The **message-controlled local correction** `Σ_z |z⟩⟨z|^Z ⊗ W_A(z) ⊗ W_B(z)` acting on the
junk `J_A` of Alice and `J_B` of Bob, as a matrix on `Z (R ((Q_A J_A)(Q_B J_B)) E)` (identity on
`Z`, on the reference `R`, on the outputs `Q_A`, `Q_B` and on the channel environments `E`). -/
def corrMat {R QA QB JA JB JA' JB' E Z : Type} [DecidableEq R] [DecidableEq QA] [DecidableEq QB]
    [DecidableEq E] [DecidableEq Z] (WA : Z → Matrix JA' JA ℂ) (WB : Z → Matrix JB' JB ℂ) :
    Matrix (Z × (R × (((QA × JA') × (QB × JB')) × E)))
      (Z × (R × (((QA × JA) × (QB × JB)) × E))) ℂ :=
  fun p q =>
    if p.1 = q.1 ∧ p.2.1 = q.2.1 ∧ p.2.2.1.1.1 = q.2.2.1.1.1 ∧ p.2.2.1.2.1 = q.2.2.1.2.1 ∧
        p.2.2.2 = q.2.2.2 then
      WA q.1 p.2.2.1.1.2 q.2.2.1.1.2 * WB q.1 p.2.2.1.2.2 q.2.2.1.2.2
    else 0

/-- `σ^{Z R (Q_A J_A)(Q_B J_B) E}` is **`ε`-decoupled after local corrections** `W_A`, `W_B`:
`‖σ′^{ZQ} − σ′^Z ⊗ σ′^Q‖₁ ≤ ε` for the corrected state `σ′ = C σ C†`, `C = corrMat W_A W_B`,
with `Q = R (Q_A J′_A)(Q_B J′_B) E`. -/
def CorrectedDecoupled {R QA QB JA JB JA' JB' E Z : Type} [Fintype R] [Fintype QA] [Fintype QB]
    [Fintype JA] [Fintype JB] [Fintype JA'] [Fintype JB'] [Fintype E] [Fintype Z]
    [DecidableEq R] [DecidableEq QA] [DecidableEq QB] [DecidableEq JA'] [DecidableEq JB']
    [DecidableEq E] [DecidableEq Z]
    (WA : Z → Matrix JA' JA ℂ) (WB : Z → Matrix JB' JB ℂ)
    (σ : Matrix (Z × (R × (((QA × JA) × (QB × JB)) × E)))
      (Z × (R × (((QA × JA) × (QB × JB)) × E))) ℂ) (ε : ℝ) : Prop :=
  decGap (corrMat (R := R) (QA := QA) (QB := QB) (E := E) WA WB * σ *
    (corrMat (R := R) (QA := QA) (QB := QB) (E := E) WA WB)ᴴ) ≤ ε

/-- **`ε`-incoherent decoupling** (Definition 1.12, p. 34) of the classical entries (side outputs
`Z`) of the resource used by the protocol `P`, in the QQ formalism: for every extension
`Υ^{RA′B′} ⊇ Ω` of the protocol's test state (every finite reference system `R = Fin k`), the final
state `σ^{ZRAB}` of the modified protocol `P′` that retains the copies `Z` satisfies
`‖σ^{ZRAB} − σ^Z ⊗ σ^{RAB}‖₁ ≤ ε` (Eq. (1.9)). -/
def Protocol.IsIncDecoupled {L : List Slot} {t : Slot} {E Z : Type} [Fintype E] [DecidableEq E]
    [Fintype Z] [DecidableEq Z] (P : Protocol L t) (ops : OpListS L E Z) (ε : ℝ) : Prop :=
  ∀ (k : ℕ) (ζ : Matrix (Fin k × t.In) (Fin k × t.In) ℂ), IsInputExtension t ζ →
    decGap (((MatrixMap.id (Fin k) ℂ ⊗ₖₘ P.evalQQ ops) ζ).submatrix
        (fun p : Z × (Fin k × ((t.Aout × t.Bout) × E)) => (p.2.1, (p.2.2.1, (p.2.2.2, p.1))))
        (fun p : Z × (Fin k × ((t.Aout × t.Bout) × E)) => (p.2.1, (p.2.2.1, (p.2.2.2, p.1)))))
      ≤ ε

open Classical in
/-- **`ε`-coherent decoupling of input resources** (Definition 1.13, p. 34) of the classical
entries (side outputs `Z`) of the resource used by the protocol `P`, in the QP formalism (all
channels and all local operations isometrically extended, `Protocol.evalQP`): there are local
isometries `W_A(z) : J_A → J′_A` of Alice and `W_B(z) : J_B → J′_B` of Bob, conditioned on the
classical message `z`, such that for every extension `Υ^{RA′B′} ⊇ Ω` of the protocol's test state
the corrected final state satisfies `‖σ^{ZRABE} − σ^Z ⊗ σ^{RABE}‖₁ ≤ ε`, where `A`, `B` comprise
the outputs and the junk of Alice and Bob and `E` the environments of the channels. -/
def Protocol.IsCohDecoupledIn {L : List Slot} {t : Slot} {E Z : Type} [Fintype E] [DecidableEq E]
    [Fintype Z] [DecidableEq Z] (P : Protocol L t) (ops : OpListS L E Z) (ε : ℝ) : Prop :=
  ∃ (JA' JB' : Type) (_ : Fintype JA') (_ : DecidableEq JA') (_ : Fintype JB')
    (_ : DecidableEq JB') (WA : Z → Matrix JA' P.JunkA ℂ) (WB : Z → Matrix JB' P.JunkB ℂ),
    (∀ z, (WA z)ᴴ * WA z = 1) ∧ (∀ z, (WB z)ᴴ * WB z = 1) ∧
    ∀ (k : ℕ) (ζ : Matrix (Fin k × t.In) (Fin k × t.In) ℂ), IsInputExtension t ζ →
      CorrectedDecoupled (R := Fin k) (QA := t.Aout) (QB := t.Bout) WA WB
        (((MatrixMap.id (Fin k) ℂ ⊗ₖₘ P.evalQP ops) ζ).submatrix
          (fun p : Z × (Fin k × (((t.Aout × P.JunkA) × (t.Bout × P.JunkB)) × E)) =>
            (p.2.1, (p.2.2.1, (p.2.2.2, p.1))))
          (fun p : Z × (Fin k × (((t.Aout × P.JunkA) × (t.Bout × P.JunkB)) × E)) =>
            (p.2.1, (p.2.2.1, (p.2.2.2, p.1))))) ε

/-- The classical input state used to test decoupling of an output resource: the uniformly
distributed classical message on the input `X` of the classical resource, together with its copy
`Z_in`, `|X|⁻¹ Σ_x |x⟩⟨x|^X ⊗ |x⟩⟨x|^{Z_in}`. -/
noncomputable def uniformCopy (X : Type) [Fintype X] [DecidableEq X] :
    Matrix (X × X) (X × X) ℂ :=
  fun a b => if a.1 = a.2 ∧ b = a then ((Fintype.card X : ℂ))⁻¹ else 0

open Classical in
/-- **`ε`-coherent decoupling of output resources** (Definition 1.14, p. 35), in the QP formalism:
the protocol `P` maps the resource it uses to `(P₂ ⊗ P₁ : Ω₂ ⊗ Ω₁)`, the tensor product of a quantum
resource with slot `s₂` (first factor) and a classical resource with slot `s₁` (second factor).
`Z` consists of a copy of the classical input `A₁` of `P₁` (all of its input, uniformly
distributed; the proof of Rule O, p. 89, tests decoupling with the uniform message `D⁻¹ Σ_x`),
of its classical outputs (Bob's `B₁` and Alice's output, if any) and of the side outputs `Z₀` of
the resource used (none when it is quantum). There are message-controlled local isometries on the
junk of Alice and Bob such that, for every extension `Υ^{RA₂′B₂′} ⊇ Ω₂` of the quantum part's test
state, the corrected final state satisfies `‖σ^{ZQ} − σ^Z ⊗ σ^Q‖₁ ≤ ε`, where `Q` comprises the
reference `R`, the quantum outputs `A₂ B₂`, the junk and the channel environments `E`. -/
def Protocol.IsCohDecoupledOut {L : List Slot} {s₂ s₁ : Slot} {E Z₀ : Type} [Fintype E]
    [DecidableEq E] [Fintype Z₀] [DecidableEq Z₀] (P : Protocol L (s₂.tensor s₁))
    (ops : OpListS L E Z₀) (ε : ℝ) : Prop :=
  ∃ (JA' JB' : Type) (_ : Fintype JA') (_ : DecidableEq JA') (_ : Fintype JB')
    (_ : DecidableEq JB')
    (WA : ((s₁.In × s₁.Out) × Z₀) → Matrix JA' P.JunkA ℂ)
    (WB : ((s₁.In × s₁.Out) × Z₀) → Matrix JB' P.JunkB ℂ),
    (∀ z, (WA z)ᴴ * WA z = 1) ∧ (∀ z, (WB z)ᴴ * WB z = 1) ∧
    ∀ (k : ℕ) (ζ : Matrix (Fin k × s₂.In) (Fin k × s₂.In) ℂ), IsInputExtension s₂ ζ →
      CorrectedDecoupled (R := Fin k) (QA := s₂.Aout) (QB := s₂.Bout) WA WB
        ((((MatrixMap.id (Fin k) ℂ ⊗ₖₘ P.evalQP ops) ⊗ₖₘ MatrixMap.id s₁.In ℂ)
            ((Matrix.kroneckerMap (· * ·) ζ (uniformCopy s₁.In)).submatrix
              (fun p : (Fin k × (s₂.tensor s₁).In) × s₁.In =>
                ((p.1.1, ((s₂.tensorInEquiv s₁) p.1.2).1), (((s₂.tensorInEquiv s₁) p.1.2).2, p.2)))
              (fun p : (Fin k × (s₂.tensor s₁).In) × s₁.In =>
                ((p.1.1, ((s₂.tensorInEquiv s₁) p.1.2).1),
                  (((s₂.tensorInEquiv s₁) p.1.2).2, p.2))))).submatrix
          (fun p : ((s₁.In × s₁.Out) × Z₀) ×
              (Fin k × (((s₂.Aout × P.JunkA) × (s₂.Bout × P.JunkB)) × E)) =>
            ((p.2.1, ((((p.2.2.1.1.1, p.1.1.2.1), p.2.2.1.1.2),
              ((p.2.2.1.2.1, p.1.1.2.2), p.2.2.1.2.2)), (p.2.2.2, p.1.2))), p.1.1.1))
          (fun p : ((s₁.In × s₁.Out) × Z₀) ×
              (Fin k × (((s₂.Aout × P.JunkA) × (s₂.Bout × P.JunkB)) × E)) =>
            ((p.2.1, ((((p.2.2.1.1.1, p.1.1.2.1), p.2.2.1.1.2),
              ((p.2.2.1.2.1, p.1.1.2.2), p.2.2.1.2.2)), (p.2.2.2, p.1.2))), p.1.1.1))) ε

/-! ## Decoupled asymptotic resource inequalities (Definition 1.21) -/

/-- `α + γ ≥ β` **with the classical resource `γ` incoherently decoupled** (Definitions 1.12, 1.16
and 1.21, pp. 34–37): the resource inequality `α + γ ≥ β` of Definition 1.16 holds through
protocols `P^{(n)}` on `((α + γ)_{⌊n/k⌋})^{×k}` for which, in addition, the copies of `γ`'s
classical systems are `ε`-incoherently decoupled. The entries of `α` are tagged quantum and those
of `γ` classical; the protocol may use the entries in any order. -/
def IncDecGeIn (α γ β : AsymRes) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, 1 ≤ k ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    ∃ (L' : List TRes) (_ : L'.Perm (tTimes (tagList (α.seq (n / k)) (γ.seq (n / k))) k))
      (P : Protocol ((L'.map Prod.fst).map FinRes.slot)
        (standardProtocol (β.seq ⌊(1 - δ) * (n : ℝ)⌋₊)).slot),
      P.IsValid ε (OpList.ofRes (L'.map Prod.fst)) ∧
      (standardProtocol (β.seq ⌊(1 - δ) * (n : ℝ)⌋₊)).slot.dist
          (P.eval (OpList.ofRes (L'.map Prod.fst)))
          (standardProtocol (β.seq ⌊(1 - δ) * (n : ℝ)⌋₊)).op ≤ ENNReal.ofReal ε ∧
      P.IsIncDecoupled (opsQQ L') ε

/-- `α + γ ≥ β` **with the classical resource `γ` coherently decoupled** (Definitions 1.13, 1.16
and 1.21): as `IncDecGeIn`, with `ε`-coherent decoupling of the input resource `γ`
(Definition 1.13, QP formalism) in place of incoherent decoupling. -/
def CohDecGeIn (α γ β : AsymRes) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, 1 ≤ k ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    ∃ (L' : List TRes) (_ : L'.Perm (tTimes (tagList (α.seq (n / k)) (γ.seq (n / k))) k))
      (P : Protocol ((L'.map Prod.fst).map FinRes.slot)
        (standardProtocol (β.seq ⌊(1 - δ) * (n : ℝ)⌋₊)).slot),
      P.IsValid ε (OpList.ofRes (L'.map Prod.fst)) ∧
      (standardProtocol (β.seq ⌊(1 - δ) * (n : ℝ)⌋₊)).slot.dist
          (P.eval (OpList.ofRes (L'.map Prod.fst)))
          (standardProtocol (β.seq ⌊(1 - δ) * (n : ℝ)⌋₊)).op ≤ ENNReal.ofReal ε ∧
      P.IsCohDecoupledIn (opsQP L') ε

/-- `α ≥ β + γ` **with the classical output resource `γ` coherently decoupled** (Definitions 1.14,
1.16 and 1.21): for any `δ > 0` there is an integer `k ≥ 1` such that for any `ε > 0` and all
sufficiently large `n` there is an `ε`-valid protocol `P^{(n)}` on `(α_{⌊n/k⌋})^{×k}` with
`‖P^{(n)}[(α_{⌊n/k⌋})^{×k}] − S[β_m] ⊗ S[γ_m]‖ ≤ ε`, `m = ⌊(1−δ)n⌋`, for which `γ_m` is
`ε`-coherently decoupled (Definition 1.14). The output is written, as in Definition 1.14, as the
tensor product `(P₂ ⊗ P₁ : Ω₂ ⊗ Ω₁)` of the quantum part `S[β_m]` and the classical part `S[γ_m]`;
it is `S[(β + γ)_m]` with Alice's and Bob's subsystems regrouped. -/
def CohDecGeOut (α β γ : AsymRes) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, 1 ≤ k ∧ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N,
    ∃ (L' : List TRes) (_ : L'.Perm (tTimes (tagList (α.seq (n / k)) []) k))
      (P : Protocol ((L'.map Prod.fst).map FinRes.slot)
        ((standardProtocol (β.seq ⌊(1 - δ) * (n : ℝ)⌋₊)).tensor
          (standardProtocol (γ.seq ⌊(1 - δ) * (n : ℝ)⌋₊))).slot),
      P.IsValid ε (OpList.ofRes (L'.map Prod.fst)) ∧
      ((standardProtocol (β.seq ⌊(1 - δ) * (n : ℝ)⌋₊)).tensor
          (standardProtocol (γ.seq ⌊(1 - δ) * (n : ℝ)⌋₊))).slot.dist
          (P.eval (OpList.ofRes (L'.map Prod.fst)))
          ((standardProtocol (β.seq ⌊(1 - δ) * (n : ℝ)⌋₊)).tensor
            (standardProtocol (γ.seq ⌊(1 - δ) * (n : ℝ)⌋₊))).op ≤ ENNReal.ofReal ε ∧
      P.IsCohDecoupledOut (opsQP L') ε

/-- A **pure** resource (p. 35: "pure resources (i.e. isometries)"; p. 43): every finite resource of
every `β_n` is an isometry `ρ ↦ VρV†` (for a static resource, a pure state `A_{|ψ⟩⟨ψ|}`). -/
def AsymRes.IsPure (β : AsymRes) : Prop :=
  ∀ n, ∀ r ∈ β.seq n, IsIsometryMap r.op

end HarrowThesis.Coherent


