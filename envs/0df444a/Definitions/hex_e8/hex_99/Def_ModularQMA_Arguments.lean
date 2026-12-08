-- Prove2me | Definitions.hex_e8.hex_99.Def_ModularQMA_Arguments
-- name    : ModularQMA_Arguments
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:59.651926+00:00
-- url     : https://prove2.me/theorems/e899f3d7-a7c1-5bbd-8653-4aa90644353f
-- title:
--   Classically-verifiable arguments for QMA (Definition 5), verification of quantum sampling (Definition 6), and the clauses of the compression compiler (Theorem 18)
-- statement:
--   QMA verifier families for a promise problem $L$ (published QMA). Definition 5: a classically-verifiable $(1-\mathrm{negl}(\lambda),\beta(\lambda))$ argument for $L$ has a PPT verifier, completeness $1-\mathrm{negl}(\lambda)$ for a QPT honest prover with an input state, on instances polynomially related to $\lambda$ (p. 51), and soundness error $\beta(\lambda)+\mathrm{negl}(\lambda)$ against every non-uniform QPT prover on every no-instance sequence of polynomial length; succinctness with a fixed polynomial $p$: communication $\le p(\lambda)$ and verifier run-time $\le(|x|+1)p(\lambda)$ on instances with $|x|\le q(\lambda)$, for all large $\lambda$. Definition 6: sampling circuits $Q_\lambda$, the distribution $Z[Q,p]$, and succinct classical verification of quantum sampling with completeness (TV $=\mathrm{negl}$), soundness $\le C\varepsilon+\mathrm{negl}$, communication $\le p(\lambda+1/\varepsilon)$ and run-time $\le(|Q|+1)p(\lambda+1/\varepsilon)$. Theorem 18: input protocols in normal form, compressed protocols, and their completeness (TV $=\mathrm{negl}$), soundness (simulation of the verifier's output up to $C\varepsilon+\mathrm{negl}$) and efficiency (communication $\le r\,p(\lambda+1/\varepsilon)$, run-time $\le r(|\mathrm{desc}|+1)p(\lambda+1/\varepsilon)$).
--
--   **Formalization Note** The completeness of Definition 5 is required on instances with $|x|\le q(\lambda)$ and $\lambda\le q(|x|)$ for every polynomial $q$ (p. 51: $|x|$ is polynomially related to $\lambda$); see the theorems' difference lists. A verifier given as a program is PPT when it has the same final classical-quantum state against every prover as a PPT canonical verifier.
-- source:
--   Bartusek, Liu, Malavolta, A Modular Approach to Succinct Arguments for QMA, arXiv:2606.10408v1, Definitions 5, 6, pp. 9–10; Theorem 18, p. 17; §6.5, p. 51

import Mathlib
import Definitions.hex_99.hex_f7.Def_ModularQMA_Primitives

set_option autoImplicit false

/-!
# Classically-verifiable arguments for QMA, verification of quantum sampling, compression

Bartusek–Liu–Malavolta, arXiv:2606.10408v1, §3.2 (pp. 9–10, Definitions 5, 6), Theorem 18
(p. 17: the clauses of the communication-compression compiler) and §6.5 (p. 51: "`|x|` is always
polynomially-related to the security parameter `λ`").

QMA is the published `QMAPerfectCompleteness.Main.QMA` (`QMA_{H,Λ(P)}(2/3, 1/3)`); a QMA promise
problem comes with a uniform family of QMA verifiers (`IsQMAVerifierFor`).
-/

noncomputable section

namespace ModularQMA

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str encNat PolyTimeComputable PromiseProblem)

/-! ### QMA -/

/-- `Vq` is a QMA verifier family for the promise problem `L` (p. 9): generated from `x` in
polynomial time, accepting some witness with probability `≥ 2/3` for `x ∈ L_yes` and every
witness with probability `≤ 1/3` for `x ∈ L_no`. `L ∈ QMA` (the published
`QMAPerfectCompleteness.Main.QMA`) iff such a family exists. -/
def IsQMAVerifierFor (L : PromiseProblem) (Vq : Str → Verifier gatesHP) : Prop :=
  ∃ gen : Str → Str, PolyTimeComputable gen ∧ (∀ x, gen x = (Vq x).encode) ∧
    (∀ x ∈ L.yes, (Vq x).AcceptsSomeProof (2 / 3)) ∧
    (∀ x ∈ L.no, (Vq x).AcceptsAllProofsAtMost (1 / 3))

/-! ### Definition 5 -/

/-- An honest prover `P(1^λ, |ψ⟩, x)` for instances `x`: its private register is the input
state `|ψ⟩` (on `m λ x` qubits) followed by `work λ x` qubits in `|0⟩`; it runs the circuits
`circ λ x`, which do not depend on `|ψ⟩`. -/
structure HonestProver where
  /-- Message register size. -/
  nM : ℕ → Str → ℕ
  /-- Input-state qubits. -/
  m : ℕ → Str → ℕ
  /-- Work qubits. -/
  work : ℕ → Str → ℕ
  /-- Number of moves. -/
  moves : ℕ → Str → ℕ
  /-- The circuits. -/
  circ : (lam : ℕ) → (x : Str) → Fin (moves lam x) → Circ (nM lam x + (m lam x + work lam x))

/-- The honest prover with input state `ψ`. -/
def HonestProver.server (H : HonestProver) (lam : ℕ) (x : Str)
    (ψ : Matrix (Basis (H.m lam x)) (Basis (H.m lam x)) ℂ) : Server :=
  ⟨H.nM lam x, H.m lam x + H.work lam x, tensorDM ψ (zeroDM _), H.moves lam x, H.circ lam x⟩

/-- The honest prover is QPT: qubits and gates polynomial in `λ + |x|`. -/
def HonestProver.IsQPT (H : HonestProver) : Prop :=
  ∃ P : Polynomial ℕ, ∀ lam x, H.nM lam x + H.m lam x + H.work lam x +
    ∑ j, (H.circ lam x j).length ≤ P.eval (lam + x.length)

/-- Acceptance probability (output `1` = `⊤`). -/
def acceptProbP (V : VProg Str) (S : Server) : ℝ := probOf (exec V S) fun o => o == [true]

/-- Two verifier programs have the same final classical-quantum state against every prover: for
every output, the same (summed) state of the prover's register. -/
def SameOutput (p q : VProg Str) : Prop :=
  ∀ (S : Server) (o : Str),
    ((exec p S).map fun b => if b.1 = o then b.2.2 else 0).sum =
      ((exec q S).map fun b => if b.1 = o then b.2.2 else 0).sum

/-- A verifier family given by programs is PPT: it has the behaviour of a PPT canonical verifier
family (completely classical, polynomial time in `λ + |x|`). -/
def PPTProg (V : ℕ → Str → VProg Str) : Prop :=
  ∃ W : ℕ → Str → CVer, CVer.IsPPT W ∧ ∀ lam x, SameOutput (W lam x).toProg (V lam x)

/-- **Completeness `1 − negl(λ)`** (Definition 5), on instances whose length is polynomially
related to `λ` (§6.5, p. 51): there is a QPT honest prover such that, for every polynomial `q`,
one negligible `μ` serves every `x ∈ L_yes` with `|x| ≤ q(λ)` and `λ ≤ q(|x|)`, and for each such
`x` some input state `ψ` is accepted with probability `≥ 1 − μ(λ)`. -/
def CompleteNeglP (V : ℕ → Str → VProg Str) (L : PromiseProblem) : Prop :=
  ∃ H : HonestProver, H.IsQPT ∧ ∀ q : Polynomial ℕ, ∃ μ : ℕ → ℝ, Negligible μ ∧
    ∀ lam x, x ∈ L.yes → x.length ≤ q.eval lam → lam ≤ q.eval x.length →
      ∃ ψ, IsDensity ψ ∧ 1 - μ lam ≤ acceptProbP (V lam x) (H.server lam x ψ)

/-- **Soundness error `β(λ)`** (Definition 5): for every sequence of no-instances of polynomially
bounded length and every non-uniform QPT adversary, the acceptance probability is at most
`β(λ) + negl(λ)`, the negligible function depending on the adversary. -/
def SoundWithinP (V : ℕ → Str → VProg Str) (L : PromiseProblem) (β : ℕ → ℝ) : Prop :=
  ∀ xs : ℕ → Str, (∀ lam, xs lam ∈ L.no) → PolyBound (fun lam => (xs lam).length) →
    ∀ A : ℕ → Server, IsQPTServer A →
      ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam, acceptProbP (V lam (xs lam)) (A lam) ≤ β lam + μ lam

/-- **Soundness error `β(λ)`** (Definition 5) on no-instance sequences whose length grows with
`λ` (§6.5, p. 51: "`|x|` is always polynomially-related to the security parameter `λ`"): for every
sequence of no-instances of polynomially bounded length with `|x_λ| → ∞` and every non-uniform QPT
adversary, the acceptance probability is at most `β(λ) + negl(λ)`. -/
def SoundWithinPGrow (V : ℕ → Str → VProg Str) (L : PromiseProblem) (β : ℕ → ℝ) : Prop :=
  ∀ xs : ℕ → Str, (∀ lam, xs lam ∈ L.no) → PolyBound (fun lam => (xs lam).length) →
    Filter.Tendsto (fun lam => (xs lam).length) Filter.atTop Filter.atTop →
    ∀ A : ℕ → Server, IsQPTServer A →
      ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam, acceptProbP (V lam (xs lam)) (A lam) ≤ β lam + μ lam

/-- A classically-verifiable `(1 − negl(λ), β(λ))` argument for the QMA problem `L`
(Definition 5) with verifier programs: a PPT (completely classical) verifier family on instances,
completeness `1 − negl(λ)` on instances polynomially related to `λ`, and soundness error `β(λ)`
on no-instance sequences with `|x_λ| → ∞` (`SoundWithinPGrow`). -/
def IsClassicalArgumentP (V : ℕ → Str → VProg Str) (L : PromiseProblem) (β : ℕ → ℝ) : Prop :=
  PPTProg V ∧ CompleteNeglP V L ∧ SoundWithinPGrow V L β

/-- A classically-verifiable `(1 − negl(λ), β(λ))` argument for the QMA problem `L`
(Definition 5) with a canonical verifier family: PPT, completeness `1 − negl(λ)`, soundness
error `β(λ)`. -/
def IsClassicalArgument (V : ℕ → Str → CVer) (L : PromiseProblem) (β : ℕ → ℝ) : Prop :=
  CVer.IsPPT V ∧ CompleteNeglP (fun lam x => (V lam x).toProg) L ∧
    SoundWithinP (fun lam x => (V lam x).toProg) L β

/-- **Succinctness** with the fixed polynomial `p` (Definition 5): for every polynomial `q` and
all large `λ`, on instances with `|x| ≤ q(λ)`, total communication `≤ p(λ)` and verifier
run-time `≤ (|x| + 1) · p(λ)` (the `+1` only matters at `|x| = 0`). -/
def Succinct (V : ℕ → Str → CVer) (p : Polynomial ℕ) : Prop :=
  ∀ q : Polynomial ℕ, ∃ lam₀, (∀ lam ≥ lam₀, ∀ x, x.length ≤ q.eval lam →
      (V lam x).toProg.CommWithin (p.eval lam)) ∧
    CVer.RunsWithinG (fun i : {i : ℕ × Str // lam₀ ≤ i.1 ∧ i.2.length ≤ q.eval i.1} =>
        V i.1.1 i.1.2) (fun i => i.1.1) (fun i => i.1.2)
      (fun i => (i.1.2.length + 1) * p.eval i.1.1)

/-! ### Definition 6: classical verification of quantum sampling -/

/-- A polynomial-size sampling circuit `Q_λ`: from `|0^n⟩` it applies `circ` and measures the
wires `outW`; its output is the measured string. -/
structure SampCirc where
  /-- Qubits. -/
  n : ℕ
  /-- The circuit. -/
  circ : Circ n
  /-- Output wires. -/
  outW : List (Fin n)

/-- The output distribution of `Q`. -/
def SampCirc.dist (Q : SampCirc) : Dist :=
  (allBasis Q.outW.length).map fun z =>
    (toBits z, ((outcomeProj Q.outW (toBits z) *
      conjM (circuitMatrix Q.circ) (zeroDM Q.n)).trace).re)

/-- The description `|Q|` of a sampling circuit (sizes in unary, gates, output wires). -/
def SampCirc.encode (Q : SampCirc) : Str :=
  encNat Q.n ++ encodeGates Q.circ ++ encList (Q.outW.map fun i => encNat i.val)

/-- `Z[Q, p]`: `⊥` with probability `p`, otherwise a sample `z ← Q` (outputs encoded by
`encOut`). -/
def zMix (Q : SampCirc) (p : ℝ) : Dist :=
  (encOut none, p) :: Q.dist.map fun d => (encOut (some d.1), (1 - p) * d.2)

/-- A sampling-verification protocol: verifier `V(1^λ, |Q|, ε)` (input `encNat k ++ |Q|`,
`ε = 1/k`) and honest prover `P(1^λ, |Q|, ε)`. The verifier's output decodes to
`z ∈ {0,1}^* ∪ {⊥}`. -/
structure SampProtocol where
  /-- The verifier on `(1^λ, encNat k ++ |Q|)`. -/
  V : ℕ → Str → CVer
  /-- The honest prover on `(1^λ, k, |Q|)`. -/
  P : ℕ → ℕ → Str → Server

/-- **Definition 6** (classical verification of quantum sampling with inverse-polynomial
soundness), succinct with the fixed polynomial `p`, `O(ε)` with the absolute constant `C`; for
every polynomial-size circuit family `Q`:
* the verifier is PPT and the honest prover QPT;
* completeness: for every `ε = 1/poly(λ)`, `TV(Q_λ, output) = negl(λ)`;
* soundness: for every `ε = 1/poly(λ)` and every QPT adversary there is `p(λ) ∈ [0, 1]` such that
  every QPT distinguisher distinguishes `Z[Q, p]` from the verifier's output with advantage at most
  `C·ε(λ) + negl(λ)`;
* succinctness: communication `≤ p(λ + 1/ε)` and verifier run-time `≤ (|Q| + 1)·p(λ + 1/ε)`. -/
def SampProtocol.IsSuccinctSampVerif (Pr : SampProtocol) (C : ℝ) (p : Polynomial ℕ) : Prop :=
  CVer.IsPPT Pr.V ∧
    (∃ Ph : Polynomial ℕ, ∀ lam k c, (Pr.P lam k c).size ≤ Ph.eval (lam + k + c.length) ∧
      IsDensity (Pr.P lam k c).init) ∧
    (∀ lam k c, (Pr.V lam (encNat k ++ c)).toProg.CommWithin (p.eval (lam + k))) ∧
    CVer.RunsWithinG (fun i : ℕ × ℕ × Str => Pr.V i.1 (encNat i.2.1 ++ i.2.2)) Prod.fst
      (fun i => encNat i.2.1 ++ i.2.2) (fun i => (i.2.2.length + 1) * p.eval (i.1 + i.2.1)) ∧
    ∀ Q : ℕ → SampCirc, PolyBound (fun lam => (Q lam).n + (Q lam).circ.length) →
      (∀ q : Polynomial ℕ, PosPoly q → ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam,
        tvDist ((Q lam).dist.map fun d => (encOut (some d.1), d.2))
          (outDist (fun o => encOut (decodeOut o))
            (exec (Pr.V lam (encNat (q.eval lam) ++ (Q lam).encode)).toProg
              (Pr.P lam (q.eval lam) (Q lam).encode))) ≤ μ lam) ∧
      ∀ q : Polynomial ℕ, PosPoly q → ∀ A : ℕ → Server, IsQPTServer A →
        ∃ pr : ℕ → ℝ, (∀ lam, 0 ≤ pr lam ∧ pr lam ≤ 1) ∧
          ∀ D : ℕ → QCDist 0, IsQPTQCDist D → ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam,
            |Dist.accept (D lam) (zMix (Q lam) (pr lam)) -
              accOut (D lam) (fun o => encOut (decodeOut o))
                (exec (Pr.V lam (encNat (q.eval lam) ++ (Q lam).encode)).toProg (A lam))| ≤
              C * invPoly q lam + μ lam

/-! ### Theorem 18: communication compression -/

/-- An input protocol of Theorem 18 in the normal form of §5.4: for every security parameter and
public input `χ`, a normal-form verifier with `r(λ)` prover messages and an honest prover; the
honest computations have descriptions of polynomial size and the honest prover is QPT. -/
structure InputProtocol where
  /-- Number of rounds `r(λ)`. -/
  r : ℕ → ℕ
  /-- The verifier `V(1^λ, χ)`. -/
  V : ℕ → Str → NFVer
  /-- The honest prover `P(1^λ, χ)`. -/
  P : ℕ → Str → Server
  /-- `r` rounds. -/
  rounds_eq : ∀ lam χ, (V lam χ).rounds = r lam
  /-- PPT verifier: descriptions of polynomial size. -/
  poly_desc : ∃ Pl : Polynomial ℕ, ∀ lam χ, (V lam χ).desc.length ≤ Pl.eval (lam + χ.length)
  /-- QPT prover. -/
  qpt : ∀ χ, IsQPTServer fun lam => P lam χ

/-- A compressed protocol: verifier `Ṽ(1^λ, χ, ε)` and prover `P̃(1^λ, χ, ε)` (`ε = 1/k`); the
verifier's output decodes to `z ∈ Z ∪ {⊥}`. -/
structure CompressedProtocol where
  /-- The verifier on `(λ, k, χ)`. -/
  V : ℕ → ℕ → Str → CVer
  /-- The honest prover on `(λ, k, χ)`. -/
  P : ℕ → ℕ → Str → Server

/-- **Completeness** of Theorem 18: for every `χ` and `ε = 1/poly(λ)`, the output distributions
of `⟨P, V⟩` and `⟨P̃, Ṽ⟩` are `negl(λ)`-close in total variation. -/
def CompressedProtocol.Complete (Pr : InputProtocol) (Cp : CompressedProtocol) : Prop :=
  ∀ χ : Str, ∀ q : Polynomial ℕ, PosPoly q → ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam,
    tvDist (outDist encOut (exec (Pr.V lam χ).toProg (Pr.P lam χ)))
      (outDist (fun o => encOut (decodeOut o))
        (exec (Cp.V lam (q.eval lam) χ).toProg (Cp.P lam (q.eval lam) χ))) ≤ μ lam

/-- **Soundness** of Theorem 18 with the constant `C` of `O(ε)`, for compressed verifiers given
as programs `Ṽ(1^λ, χ, ε)` with output `z ∈ Z ∪ {⊥}`: for every `χ`, `ε = 1/poly(λ)` and QPT
adversary `Ã` against `Ṽ` there is a QPT adversary `A` against `V` such that every QPT
distinguisher of the verifier's output has advantage at most `C·ε(λ) + negl(λ)`. -/
def SoundProg (Pr : InputProtocol) (Vt : ℕ → ℕ → Str → VProg (Option Str)) (C : ℝ) : Prop :=
  ∀ χ : Str, ∀ q : Polynomial ℕ, PosPoly q → ∀ At : ℕ → Server, IsQPTServer At →
    ∃ A : ℕ → Server, IsQPTServer A ∧ ∀ D : ℕ → QCDist 0, IsQPTQCDist D →
      ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam,
        |accOut (D lam) encOut (exec (Pr.V lam χ).toProg (A lam)) -
          accOut (D lam) encOut (exec (Vt lam (q.eval lam) χ) (At lam))| ≤
          C * invPoly q lam + μ lam

/-- **Soundness** of Theorem 18 for a compressed protocol. -/
def CompressedProtocol.Sound (Pr : InputProtocol) (Cp : CompressedProtocol) (C : ℝ) : Prop :=
  SoundProg Pr (fun lam k χ => (Cp.V lam k χ).toProg.map decodeOut) C

/-- **Efficiency** of Theorem 18 with the fixed polynomial `p` (in `λ + 1/ε`): communication
`≤ r · p(λ + 1/ε)`, and the verifier, generated from `(1^λ, ε)` and the description of the honest
computations determined by `χ`, runs in time `≤ r · (|desc| + 1) · p(λ + 1/ε)`; the compressed
prover is QPT. -/
def CompressedProtocol.Efficient (Pr : InputProtocol) (Cp : CompressedProtocol)
    (p : Polynomial ℕ) : Prop :=
  (∀ lam k χ, (Cp.V lam k χ).toProg.CommWithin (Pr.r lam * p.eval (lam + k))) ∧
    CVer.RunsWithinG (fun i : ℕ × ℕ × Str => Cp.V i.1 i.2.1 i.2.2) Prod.fst
      (fun i => encNat i.2.1 ++ (Pr.V i.1 i.2.2).desc)
      (fun i => Pr.r i.1 * ((Pr.V i.1 i.2.2).desc.length + 1) * p.eval (i.1 + i.2.1)) ∧
    ∀ χ, ∀ q : Polynomial ℕ, PosPoly q → IsQPTServer fun lam => Cp.P lam (q.eval lam) χ

/-- The conclusion of Theorem 18: there are an absolute constant `C` and a fixed polynomial `p`
such that every input protocol has a compressed protocol with completeness, soundness and
efficiency; with `classical = true`, the compressed verifier is moreover completely classical. -/
def CompressionExists (classical : Bool) : Prop :=
  ∃ (C : ℝ) (p : Polynomial ℕ), ∀ Pr : InputProtocol, ∃ Cp : CompressedProtocol,
    Cp.Complete Pr ∧ Cp.Sound Pr C ∧ Cp.Efficient Pr p ∧
      (classical = true → ∀ lam k χ, (Cp.V lam k χ).IsClassical)

end ModularQMA

end


