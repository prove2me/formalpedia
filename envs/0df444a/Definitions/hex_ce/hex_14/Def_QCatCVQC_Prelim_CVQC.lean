-- Prove2me | Definitions.hex_ce.hex_14.Def_QCatCVQC_Prelim_CVQC
-- name    : QCatCVQC_Prelim_CVQC
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:10.303312+00:00
-- url     : https://prove2.me/theorems/ce14acef-f191-51f1-94f8-b1a02f3a9bd3
-- title:
--   CVQC, testable soundness, arguments of knowledge, gentle and witness-preserving protocols (Definitions 5-9, 12, 13)
-- statement:
--   Fix a set of allowed $(\lambda,n)$ (Section 3.4: $n\le q(\lambda)$ for a fixed polynomial $q$).
--
--   **Definition 5.** Completeness $c$: for every allowed $x\in\mathcal L_{yes}$ and every single witness $|w\rangle$ with $\Pr[V_{\mathsf{QMA},x}(|w\rangle)=1]\ge a$, $\Pr[(P(|w\rangle),V)(1^\lambda,x)=1]\ge c(\lambda,|x|)$. Computational soundness $s$: every QPT cheating prover is accepted on allowed $x\in\mathcal L_{no}$, from every initial state, with probability at most $s(\lambda,|x|)$ plus a negligible function of $\lambda$ that may depend on the prover. Efficiency: PPT verifier, uniformly generated honest prover with expected polynomial running time.
--
--   **Definition 6.** $\eta$-argument of knowledge for a relation $\mathcal R$: one QPT extractor such that for every QPT prover there is a negligible $\nu$, uniform over allowed instances and advice states, with $p_{\mathrm{ext}}\ge\eta\,p_{\mathrm{acc}}-\nu$.
--
--   **Definitions 7, 8.** The verifier's first coin chooses the test algorithm $V_T$ or the check algorithm $V_C$. $(\eta,s)$-testable soundness: $\Pr[V_T\text{ accepts}]\ge1-\eta$ implies $\Pr[V_C\text{ accepts}]\le s$ on NO instances; $(d,s,\delta)$-testable argument of knowledge: $\Pr[V_T]\ge1-1/(|x|^d\lambda^d)$ and $\Pr[V_C]\ge s$ imply that the extractor's output is accepted by $\mathcal R$ with probability $\ge\delta$. Variants "for sufficiently large security parameters" and "$s+\mathrm{negl}$, $\delta-\mathrm{negl}$" are included.
--
--   **Definition 9.** A non-adaptive verifier's queries do not depend on the answers ($V=(V_1,V_2)$, $st$ = its coins).
--
--   **Definition 12.** $(P',V')$ is $(1-\Delta)$-gentle w.r.t. $(P,V)$ if for every base coin string $r$ and joint pure input $|w,0^*\rangle$ with a reference $R$,
--
--   $$\tfrac12\Big\|\sum_d(\Pi^d_r\otimes I_R)|w,0^*\rangle\langle w,0^*|(\Pi^d_r\otimes I_R)\otimes|d\rangle\langle d|-\sum_d\rho_{P',r,d}\otimes|d\rangle\langle d|\Big\|_1\le\Delta,$$
--
--   $\Pi^{acc}_r=\tilde V_r^\dagger\Pi^{Accept}\tilde V_r$ the coherent-execution projector; gentle means negligible $\Delta$.
--
--   **Definition 13.** Witness preserving: for every negligible $\mu_1$ there are negligible $\mu_2,\mu_3$ such that every joint input $|\tilde w\rangle_{A,B}$ with $\langle\tilde w|(M_x\otimes I_B)|\tilde w\rangle\ge1-\mu_1(\lambda)$ ends, conditionally on randomness and outcomes, within trace distance $\mu_3$ except with probability $\mu_2$.
--
--   **Formalization Note** The compiled verifier's first coins are the base coins (Definition 12 conditions on them). "Computational soundness $s$" carries a negligible slack per prover, as every use in the paper does.
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, pp. 17-20 (PDF 20-23), Definitions 5-9; pp. 33-36 (PDF 36-39), Definitions 12, 13

import Mathlib
import Definitions.hex_bb.hex_dd.Def_QCatCVQC_Prelim_Protocol

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-! # Classical verification of quantum computation (Definitions 5–9, 12, 13)

Kalai, Khurana, Raizes, arXiv:2602.09282v2, Section 3.4 (pp. 17–20, PDF 20–23), Definition 12
(pp. 33–34, PDF 36–37) and Definition 13 (pp. 35–36, PDF 38–39).

**Instance-length convention** (Section 3.4, p. 17): a polynomial `q` is fixed and instance
quantifiers range over `|x| ≤ q(λ)`; negligible bounds are functions of `λ`. All definitions below
take the set of allowed `(λ, |x|)` as a parameter `Al`: `Al λ n ↔ n ≤ q(λ)` for Section 3.4, and
`Al λ n ↔ λ < n ≤ q(λ)` for Theorems 11 and 14.

**Testable protocols** (Definitions 7, 8): the verifier's first coin chooses the branch, `0` = the
test algorithm `V_T`, `1` = the check algorithm `V_C`, each with probability `1/2`;
`p_T`, `p_C` are the acceptance probabilities conditioned on the branch. -/

variable {G : GateSet}

/-- A state on a memory, with a trivial reference. -/
def withUnit {ι : Type} [Fintype ι] (ρ : Matrix ι ι ℂ) : Matrix (ι × Unit) (ι × Unit) ℂ :=
  ρ ⊗ₖ (1 : Matrix Unit Unit ℂ)

/-- The first coin (the branch bit of a testable verifier); `false` if there are no coins. -/
def firstCoin {c : ℕ} (r : Bits c) : Bool := if h : 0 < c then r ⟨0, h⟩ else false

/-- Acceptance probability conditioned on the branch `b` (`false` = test, `true` = check). -/
def accBranch (V : Verifier) (l : ℕ) (x : Str) (S : Strategy G (V.sh l x)) {R : Type} [Fintype R]
    [DecidableEq R] (ρ : Matrix (Bits S.mem × R) (Bits S.mem × R) ℂ) (b : Bool) : ℝ :=
  2 * probEv V l x S ρ fun r rec _ => firstCoin r = b ∧ V.verdict l x r (allAns rec) = true

/-- `Pr[(P*(ρ), V_T)(1^λ, x) = 1]`. -/
def pT (V : Verifier) (l : ℕ) (x : Str) (S : Strategy G (V.sh l x))
    (ρ : Matrix (Bits S.mem) (Bits S.mem) ℂ) : ℝ := accBranch V l x S (withUnit ρ) false

/-- `Pr[(P*(ρ), V_C)(1^λ, x) = 1]`. -/
def pC (V : Verifier) (l : ℕ) (x : Str) (S : Strategy G (V.sh l x))
    (ρ : Matrix (Bits S.mem) (Bits S.mem) ℂ) : ℝ := accBranch V l x S (withUnit ρ) true

/-- **The verifier is classical PPT** (Definition 5, Efficiency): its next-message function is
polynomial-time computable and its rounds, message lengths and number of coins are polynomially
bounded in `(λ, |x|)`. -/
def VerifierPPT (V : Verifier) : Prop :=
  PolyTimeComputable V.vf ∧ PolyBounded2 (fun l n => (V.shape l n).rounds) ∧
    PolyBounded2 (fun l n => (V.shape l n).qlen) ∧ PolyBounded2 (fun l n => (V.shape l n).alen) ∧
    PolyBounded2 (fun l n => (V.shape l n).coins)

/-- The honest prover is generated uniformly: one polynomial-time classical algorithm maps
`(1^λ, x)` to the description of the strategy and of its input format; the memory holds the input
region. -/
def ProverUniform (Pc : Protocol G) : Prop :=
  IsUniform (fun s : Str => s)
    (fun s => tup [(Pc.P (unaryVal (comp s 0)) (comp s 1)).enc,
      encNat (Pc.inLen (unaryVal (comp s 0)) (comp s 1)),
      encNat (Pc.wOff (unaryVal (comp s 0)) (comp s 1))]) ∧
  ∀ l x, (Pc.V.sh l x).inBase + Pc.inLen l x ≤ (Pc.P l x).mem

/-- **Strict polynomial-time honest prover in the form of Section 6.1**: uniform, no loops (each
round is a unitary `P_i(q_i)`), and a round never acts on the answer registers of earlier rounds
(the answers `a[i]` are kept, `P_i : |ψ_{τ[i−1]}⟩ ↦ Σ β_{a[i]} |a[i]⟩ ⊗ |ψ_{τ[i]}⟩`). -/
def ProverStrict (Pc : Protocol G) : Prop :=
  ProverUniform Pc ∧ ∀ l x, (Pc.P l x).IsStrict ∧
    ∀ (i : Fin (Pc.V.sh l x).rounds) (j : ℕ), j < i.val → ∀ s ∈ (Pc.P l x).prog i, ∀ gs, s = .circ gs →
      ∀ g ∈ gs, ∀ t, ∀ j' : Fin (Pc.V.sh l x).alen, (g.2 t).val ≠ (Pc.V.sh l x).aWire j j'.val

/-- **Definition 5, Completeness `c`**: for every `λ`, every `x ∈ L_yes` with `(λ, |x|)` allowed and every
(single) witness `|w⟩` with `Pr[V_{QMA,x}(|w⟩) = 1] ≥ a`, the honest execution accepts with
probability at least `c(λ, |x|)`. -/
def Complete (Pc : Protocol G) (Vq : QMAVerifier G) (L : PromiseLang) (a : ℕ → ℝ) (Al : ℕ → ℕ → Prop)
    (c : ℕ → ℕ → ℝ) : Prop :=
  ∀ l x, x ∈ L.yes → Al l x.length → ∀ w : Bits (Vq.wlen x.length) → ℂ, IsUnitVec w →
    a x.length ≤ expect (Vq.M x) w →
    c l x.length ≤ accP Pc.V l x (Pc.P l x) (Pc.initJoint l x _ (R := Unit) fun p => w p.1)

/-- **Definition 5, Efficiency of the honest prover**: uniformly generated, with expected running
time (gate count) polynomial in `(λ, |x|)` on every honest execution with a witness. -/
def ProverExpPoly (Pc : Protocol G) (Vq : QMAVerifier G) (L : PromiseLang) (a : ℕ → ℝ)
    (Al : ℕ → ℕ → Prop) : Prop :=
  ProverUniform Pc ∧ ∃ p : Polynomial ℕ, ∀ l x, x ∈ L.yes → Al l x.length →
    ∀ w : Bits (Vq.wlen x.length) → ℂ, IsUnitVec w → a x.length ≤ expect (Vq.M x) w →
      expCost Pc.V l x (Pc.P l x) (Pc.initJoint l x _ (R := Unit) fun p => w p.1) ≤
        p.eval (l + x.length)

/-- **Definition 5, Computational soundness `s`**, with a negligible slack that may depend on the
prover: for every QPT cheating prover there is a negligible `ν` such that for every `λ`, every
`x ∈ L_no` with `(λ, |x|)` allowed and every initial state `ρ`, the acceptance probability is at most
`s(λ, |x|) + ν(λ)`. "Negligible soundness error" is the case `s = 0`. -/
def SoundNegl (V : Verifier) (L : PromiseLang) (Al : ℕ → ℕ → Prop) (s : ℕ → ℕ → ℝ) : Prop :=
  ∀ Ps : (l : ℕ) → (x : Str) → Strategy G (V.sh l x), IsQPTProver V Ps →
    ∃ ν : ℕ → ℝ, Negligible ν ∧ ∀ l x, x ∈ L.no → Al l x.length →
      ∀ ρ : Matrix (Bits (Ps l x).mem) (Bits (Ps l x).mem) ℂ, IsDensity ρ →
        accP V l x (Ps l x) (withUnit ρ) ≤ s l x.length + ν l

/-- **Definition 7**, perfect completeness of `V_T`: for every `x ∈ L_yes` with `(λ, |x|)` allowed the
honest prover passes the test branch with probability `1` on every input state of its witness
register. -/
def TestPerfect (Pc : Protocol G) (k : ℕ → Str → ℕ) (L : PromiseLang) (Al : ℕ → ℕ → Prop) : Prop :=
  ∀ l x, x ∈ L.yes → Al l x.length → ∀ ρ : Matrix (Bits (k l x)) (Bits (k l x)) ℂ, IsDensity ρ →
    accBranch Pc.V l x (Pc.P l x) (Pc.initMixed l x (k l x) ρ) false = 1

/-- **Definition 7, `(η, s)`-testable soundness**: for every QPT `P*`, every `λ`, every `x ∈ L_no`
with `(λ, |x|)` allowed and every state `ρ`, if `P*` passes `V_T` with probability `≥ 1 − η(λ, |x|)` then it
passes `V_C` with probability `≤ s(λ, |x|)`. -/
def TestableSound (V : Verifier) (L : PromiseLang) (Al : ℕ → ℕ → Prop) (η s : ℕ → ℕ → ℝ) : Prop :=
  ∀ Ps : (l : ℕ) → (x : Str) → Strategy G (V.sh l x), IsQPTProver V Ps →
    ∀ l x, x ∈ L.no → Al l x.length → ∀ ρ, IsDensity ρ →
      1 - η l x.length ≤ pT V l x (Ps l x) ρ → pC V l x (Ps l x) ρ ≤ s l x.length

/-- `(η, s)`-testable soundness **for sufficiently large security parameters** (a threshold
depending on the prover). -/
def TestableSoundEv (V : Verifier) (L : PromiseLang) (Al : ℕ → ℕ → Prop) (η s : ℕ → ℕ → ℝ) : Prop :=
  ∀ Ps : (l : ℕ) → (x : Str) → Strategy G (V.sh l x), IsQPTProver V Ps →
    ∀ᶠ l in Filter.atTop, ∀ x, x ∈ L.no → Al l x.length → ∀ ρ, IsDensity ρ →
      1 - η l x.length ≤ pT V l x (Ps l x) ρ → pC V l x (Ps l x) ρ ≤ s l x.length

/-- `(η, s + negl(λ))`-testable soundness for sufficiently large security parameters: for each QPT
prover a negligible slack `ν` and a threshold. -/
def TestableSoundNegl (V : Verifier) (L : PromiseLang) (Al : ℕ → ℕ → Prop) (η s : ℕ → ℕ → ℝ) : Prop :=
  ∀ Ps : (l : ℕ) → (x : Str) → Strategy G (V.sh l x), IsQPTProver V Ps →
    ∃ ν : ℕ → ℝ, Negligible ν ∧ ∀ᶠ l in Filter.atTop, ∀ x, x ∈ L.no → Al l x.length →
      ∀ ρ, IsDensity ρ → 1 - η l x.length ≤ pT V l x (Ps l x) ρ →
        pC V l x (Ps l x) ρ ≤ s l x.length + ν l

/-- Check-round completeness `c`: Definition 5's completeness for the check branch. -/
def CheckComplete (Pc : Protocol G) (Vq : QMAVerifier G) (L : PromiseLang) (a : ℕ → ℝ)
    (Al : ℕ → ℕ → Prop) (c : ℕ → ℕ → ℝ) : Prop :=
  ∀ l x, x ∈ L.yes → Al l x.length → ∀ w : Bits (Vq.wlen x.length) → ℂ, IsUnitVec w →
    a x.length ≤ expect (Vq.M x) w →
    c l x.length ≤ accBranch Pc.V l x (Pc.P l x) (Pc.initJoint l x _ (R := Unit) fun p => w p.1) true

/-- **Definition 6, `η`-argument of (quantum) knowledge for `R`**: a single QPT extractor `E` such
that for every QPT prover `P*` there is a negligible `ν_{P*}`, uniform over the allowed instances and
initial advice states `ρ`, with `p_ext(λ, x, ρ) ≥ η(λ, n)·p_acc(λ, x, ρ) − ν_{P*}(λ)`. -/
def IsAoK (V : Verifier) (Rl : Relation) (Al : ℕ → ℕ → Prop) (η : ℕ → ℕ → ℝ) : Prop :=
  ∃ E : Extractor G, IsQPTExtractor V E ∧
    ∀ Ps : (l : ℕ) → (x : Str) → Strategy G (V.sh l x), IsQPTProver V Ps →
      ∃ ν : ℕ → ℝ, Negligible ν ∧ ∀ l x, Al l x.length →
        ∀ ρ : Matrix (Bits (Ps l x).mem) (Bits (Ps l x).mem) ℂ, IsDensity ρ →
          η l x.length * accP V l x (Ps l x) (withUnit ρ) - ν l ≤ pExt V E Rl l x (Ps l x) ρ

/-- The test threshold `1/(|x|^d λ^d)` of Definition 8. -/
def theta (d l n : ℕ) : ℝ := 1 / ((n : ℝ) ^ d * (l : ℝ) ^ d)

/-- **Definition 8, `(d, s, δ)`-testable argument of knowledge for `R`**: a QPT extractor `E` such that
for every QPT `P*`, every `λ`, every `x ∈ L_yes ∪ L_no` with `(λ, |x|)` allowed and every state `ρ`: if
`P*` passes `V_T` with probability `≥ 1 − 1/(|x|^d λ^d)` and `V_C` with probability `≥ s(λ, |x|)`,
then the extractor's output is accepted by `R` with probability `≥ δ(λ, |x|)`. -/
def IsTAoK (V : Verifier) (Rl : Relation) (L : PromiseLang) (Al : ℕ → ℕ → Prop) (d : ℕ)
    (s δ : ℕ → ℕ → ℝ) : Prop :=
  ∃ E : Extractor G, IsQPTExtractor V E ∧
    ∀ Ps : (l : ℕ) → (x : Str) → Strategy G (V.sh l x), IsQPTProver V Ps →
      ∀ l x, (x ∈ L.yes ∨ x ∈ L.no) → Al l x.length → ∀ ρ, IsDensity ρ →
        1 - theta d l x.length ≤ pT V l x (Ps l x) ρ → s l x.length ≤ pC V l x (Ps l x) ρ →
          δ l x.length ≤ pExt V E Rl l x (Ps l x) ρ

/-- `(d, s + negl(λ), δ − negl(λ))`-testable argument of knowledge for sufficiently large security
parameters (slack and threshold per prover). -/
def IsTAoKNegl (V : Verifier) (Rl : Relation) (L : PromiseLang) (Al : ℕ → ℕ → Prop) (d : ℕ)
    (s δ : ℕ → ℕ → ℝ) : Prop :=
  ∃ E : Extractor G, IsQPTExtractor V E ∧
    ∀ Ps : (l : ℕ) → (x : Str) → Strategy G (V.sh l x), IsQPTProver V Ps →
      ∃ ν : ℕ → ℝ, Negligible ν ∧ ∀ᶠ l in Filter.atTop, ∀ x, (x ∈ L.yes ∨ x ∈ L.no) →
        Al l x.length → ∀ ρ, IsDensity ρ →
          1 - theta d l x.length ≤ pT V l x (Ps l x) ρ → s l x.length + ν l ≤ pC V l x (Ps l x) ρ →
            δ l x.length - ν l ≤ pExt V E Rl l x (Ps l x) ρ

/-- **Definition 9, non-adaptive verifier**: the queries do not depend on the prover's answers, so
the verifier splits into a query sampler `V_1` (the queries as functions of the coins) and a verdict
function `V_2(st, a_1, …, a_ℓ)` with `st` = the coins. -/
def NonAdaptive (V : Verifier) : Prop :=
  ∀ l x (r : Bits (V.sh l x).coins) (i : ℕ), i < (V.sh l x).rounds → ∀ ans ans' : List Str,
    V.vf (vIn l x r i ans) = V.vf (vIn l x r i ans')

/-- The coherent execution `\tilde V_r` of a protocol with a non-adaptive verifier and fixed coins
`r`: the honest round unitaries applied with the queries of `r`, no measurement. -/
def coherentU (Pc : Protocol G) (l : ℕ) (x : Str) (r : Bits (Pc.V.sh l x).coins) :
    Matrix (Bits (Pc.P l x).mem) (Bits (Pc.P l x).mem) ℂ :=
  (List.finRange (Pc.V.sh l x).rounds).foldl
    (fun K (i : Fin (Pc.V.sh l x).rounds) => progU ((Pc.P l x).prog i) *
      xorQuery (Pc.V.sh l x) (Pc.P l x).mem i.val (Pc.V.query l x r i.val []) * K) 1

/-- `Π^{acc}_r = \tilde V_r^† Π^{Accept} \tilde V_r` (Definition 12): the projector onto the coherent
execution with coins `r` ending in a transcript that `V` accepts (`d = true`), and `Π^{rej}_r` for
`d = false`. -/
def piAcc (Pc : Protocol G) (l : ℕ) (x : Str) (r : Bits (Pc.V.sh l x).coins) (d : Bool) :
    Matrix (Bits (Pc.P l x).mem) (Bits (Pc.P l x).mem) ℂ :=
  let A := ∑ a : Fin (Pc.V.sh l x).rounds → Bits (Pc.V.sh l x).alen,
    if Pc.V.verdict l x r ((List.finRange _).map fun i => strOf (a i)) = d then
      (List.finRange (Pc.V.sh l x).rounds).foldl
        (fun K (i : Fin _) => ansProj (Pc.V.sh l x) (Pc.P l x).mem i.val (a i) * K) 1
    else 0
  (coherentU Pc l x r)ᴴ * A * coherentU Pc l x r

/-- The base coins: the first `cb` coins of the compiled verifier. -/
def prefixBits {c : ℕ} (cb : ℕ) (r : Bits c) : Bits cb :=
  fun j => if h : j.val < c then r ⟨j.val, h⟩ else false

/-- A block-diagonal operator `Σ_d X_d ⊗ |d⟩⟨d|`. -/
def blockBool {α : Type} (X : Bool → Matrix α α ℂ) : Matrix (α × Bool) (α × Bool) ℂ :=
  Matrix.of fun p p' => if p.2 = p'.2 then X p.2 p.1 p'.1 else 0

open Classical in
/-- The compiled joint output `ρ_{P',r,d}` of Definition 12: the compiled honest prover `P'` is
started with `|w, 0^*⟩` (the base prover's initial memory, joint with `R`) in its witness register;
the output is the subnormalized state of the same register and `R` on the executions whose compiled
verdict is `d` and whose first coins equal the base coins `r`, averaged over the remaining coins. -/
def gentleOut (Pc' Pb : Protocol G) (l : ℕ) (x : Str) {R : Type} [Fintype R] [DecidableEq R]
    (r : Bits (Pb.V.sh l x).coins) (ψ0 : Bits (Pb.P l x).mem × R → ℂ) (d : Bool) :
    Matrix (Bits (Pb.P l x).mem × R) (Bits (Pb.P l x).mem × R) ℂ :=
  (2 ^ (Pb.V.sh l x).coins / 2 ^ (Pc'.V.sh l x).coins : ℝ) • ∑ r' : Bits (Pc'.V.sh l x).coins,
    if prefixBits _ r' = r then
      ∑ rec ∈ recSet (Pc'.P l x),
        if Pc'.V.verdict l x r' (allAns rec) = d then
          restrictWin (Pc'.P l x).mem ((Pc'.V.sh l x).inBase + Pc'.wOff l x) (Pb.P l x).mem
            (outState Pc'.V l x (Pc'.P l x) (Pc'.initJoint l x _ ψ0) r' rec)
        else 0
    else 0

/-- **Definition 12, `(1 − Δ)`-gentle**: `(P', V')` is `(1 − Δ)`-gentle w.r.t. `(P, V)` if for all
allowed `(λ, x)`, all base coins `r`, all references `R` and all joint pure states `|w⟩` of the
base input register and `R`,
`½‖Σ_d (Π^d_r ⊗ I_R)|w,0^*⟩⟨w,0^*|(Π^d_r ⊗ I_R) ⊗ |d⟩⟨d| − Σ_d ρ_{P',r,d} ⊗ |d⟩⟨d|‖₁ ≤ Δ(λ, |x|)`.
The compiled verifier's first coins are the base coins. -/
def GentleWrt (Pc' Pb : Protocol G) (Al : ℕ → ℕ → Prop) (Δ : ℕ → ℕ → ℝ) : Prop :=
  ∀ l x, Al l x.length → (Pb.V.sh l x).coins ≤ (Pc'.V.sh l x).coins ∧
    ∀ (R : Type) [Fintype R] [DecidableEq R] (r : Bits (Pb.V.sh l x).coins)
      (w : Bits (Pb.inLen l x) × R → ℂ), IsUnitVec w →
      let J := placeEmbed (Pb.P l x).mem ((Pb.V.sh l x).inBase) (Pb.inLen l x) ⊗ₖ
        (1 : Matrix R R ℂ)
      let ψ0 := J *ᵥ w
      traceDist
        (blockBool fun d => (piAcc Pb l x r d ⊗ₖ (1 : Matrix R R ℂ)) * proj ψ0 *
          (piAcc Pb l x r d ⊗ₖ (1 : Matrix R R ℂ)))
        (blockBool fun d => gentleOut Pc' Pb l x r ψ0 d) ≤ Δ l x.length

/-- **Definition 12, gentle**: `(1 − ν)`-gentle for a negligible `ν(λ)`. -/
def Gentle (Pc' Pb : Protocol G) (Al : ℕ → ℕ → Prop) : Prop :=
  ∃ ν : ℕ → ℝ, Negligible ν ∧ GentleWrt Pc' Pb Al fun l _ => ν l

/-- **Definition 13, witness-preserving CVQC**: for every negligible `μ₁` there are negligible
`μ₂, μ₃` such that for every `λ`, every `x ∈ L_yes` with `(λ, |x|)` allowed (and `allowed λ x`) and every
normalized joint input `|w̃⟩_{A,B}` with `⟨w̃|(M_x ⊗ I_B)|w̃⟩ ≥ 1 − μ₁(λ)`, the residual joint state on
`AB`, conditioned on the protocol randomness and measurement outcomes, is within trace distance
`μ₃(λ)` of `|w̃⟩` except with probability `μ₂(λ)`; the prover acts only on `A`. -/
def WitnessPreserving (Pc : Protocol G) (Vq : QMAVerifier G) (L : PromiseLang)
    (Al : ℕ → ℕ → Prop) : Prop :=
  ∀ μ₁ : ℕ → ℝ, Negligible μ₁ → ∃ μ₂ μ₃ : ℕ → ℝ, Negligible μ₂ ∧ Negligible μ₃ ∧
    ∀ l x, x ∈ L.yes → Al l x.length →
      ∀ (R : Type) [Fintype R] [DecidableEq R] (w : Bits (Vq.wlen x.length) × R → ℂ), IsUnitVec w →
        1 - μ₁ l ≤ expect (Vq.M x ⊗ₖ (1 : Matrix R R ℂ)) w →
        1 - μ₂ l ≤ probEv Pc.V l x (Pc.P l x) (Pc.initJoint l x _ w)
          fun _ _ σ => traceDist (Pc.residual l x _ σ) (proj w) ≤ μ₃ l

end QCatCVQC


