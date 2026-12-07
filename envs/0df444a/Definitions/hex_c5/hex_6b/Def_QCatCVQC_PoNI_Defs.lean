-- Prove2me | Definitions.hex_c5.hex_6b.Def_QCatCVQC_PoNI_Defs
-- name    : QCatCVQC_PoNI_Defs
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:45.655857+00:00
-- url     : https://prove2.me/theorems/c56b13d3-ed27-5252-b1f1-2ca3e417a6d1
-- title:
--   PKE with public proofs of no-intrusion, certified deletion, signatures and Construction 5 (Definitions 15, 16, 18)
-- statement:
--   Quantum algorithms with classical input, quantum input, classical output and quantum output, and classical randomized algorithms (polynomial-time functions of input and coins).
--
--   **Definition 18.** A PKE with publicly verifiable certified deletion: $\mathsf{KeyGen}$, $\mathsf{Enc}(pk,m)\to(|ct\rangle,vk)$, $\mathsf{Dec}$, $\mathsf{Del}(|ct\rangle)\to cert$, $\mathsf{Ver}(vk,cert)$, with decryption correctness, semantic security, correctness of deletion and $\tfrac12\|\mathsf{PVCD\text{-}Exp}(0)-\mathsf{PVCD\text{-}Exp}(1)\|_1=\mathrm{negl}(\lambda)$ for every QPT adversary.
--
--   **Signatures**: correctness and existential unforgeability under classical chosen-message attacks by QPT forgers.
--
--   **Definition 15.** A PKE with a public proof of no-intrusion: $\mathsf{KeyGen}$, $\mathsf{VKGen}\to(vk_p,vk_s)$, $\mathsf{Enc}(pk,m,vk_s)$, $\mathsf{Dec}$, and an interactive PoNI between a QPT prover holding the ciphertext and a PPT verifier holding $vk_p$; correctness, semantic security $(ct_0,vk_p)\approx_c(ct_1,vk_p)$, and PoNI correctness with state preservation $\Pr[b=\mathrm{Accept}\wedge\tfrac12\|\rho'-\rho_{ct}\|_1\le\mu_1]\ge1-\mu_2$.
--
--   **Definition 16.** In $\mathsf{PoNI\text{-}Enc\text{-}S}(\mathcal A)$, $\mathcal A_1(pk,ct,vk_p)$ splits into $(H,P)$, the PoNI runs with $\mathcal A_P(P)$, and $\mathcal A_H(H,sk,vk)$ guesses $m$; search security: winning probability negligible; everlasting when $\mathcal A_H$ is unbounded.
--
--   **Construction 5.** From a PKE with publicly verifiable certified deletion $\mathsf{PKE}$ and a signature scheme $\mathsf{Sig}$: $\mathsf{KeyGen}=\mathsf{PKE.KeyGen}$; $\mathsf{VKGen}$ samples $(sk_{Sig},pk_{Sig})\leftarrow\mathsf{Sig.KeyGen}$ and sets $vk_s=sk_{Sig}$, $vk_p=pk_{Sig}$; $\mathsf{Enc}(pk,m,vk_s)$ outputs $(|ct\rangle,vk',\sigma)$ with $(|ct\rangle,vk')\leftarrow\mathsf{PKE.Enc}(pk,m)$ and $\sigma\leftarrow\mathsf{Sig.Sign}(sk_{Sig},vk')$; $\mathsf{Dec}(sk,(|ct\rangle,vk',\sigma))=\mathsf{PKE.Dec}(sk,|ct\rangle)$. The PoNI verifier receives $(vk',\sigma)$, checks $\mathsf{Sig.Ver}(pk_{Sig},vk',\sigma)$ (otherwise rejects), and runs Construction 2's verifier on the 3-coloring instance obtained from $vk'$ by a Karp reduction of $L=\{vk':\exists\,cert,\ \mathsf{PKE.Ver}(vk',cert)=\mathrm{Accept}\}$; it accepts iff both accept.
--
--   Messages range over $\{0,1\}^\lambda$, the message space of the game of Definition 16.
--
--   **Formalization Note** Quantum algorithms have a fixed classical output length per classical input, so a decryption algorithm cannot be correct for messages of every length; correctness and the security games are stated for $m\in\{0,1\}^\lambda$. Construction 5's $\mathsf{Enc}$ and $\mathsf{Dec}$ are specifications of quantum algorithms (output state, resp. output distribution, pinned to the construction); $(vk',\sigma)$ is stored as the computational-basis state of the self-delimiting pair, zero-padded. The PoNI verifier's first-message length is a polynomial budget $b(\lambda)$; longer messages are rejected. Instances of $L$ carry $1^\lambda$ so that certificates have the length of $\mathsf{Del}$'s output.
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, pp. 61-65 (PDF 64-68), Definitions 15, 16, 18; pp. 65-66 (PDF 68-69), Construction 5

import Mathlib
import Definitions.hex_e6.hex_98.Def_QCatCVQC_NP_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-! # Proofs of no-intrusion (Appendix B)

Kalai, Khurana, Raizes, arXiv:2602.09282v2, Appendix B: Definitions 15, 16 (pp. 61–63, PDF 64–66),
Definition 18 (p. 64, PDF 67), Construction 5 and Theorem 16 (pp. 65–66, PDF 68–69).

Classical randomized algorithms are polynomial-time functions of their input and coins. Quantum
algorithms (`QAlg`) are uniformly generated circuits with a classical input string, a quantum input
on the first wires, a classical output read on designated wires and a quantum output register. -/

variable {G : GateSet}

/-- A quantum algorithm with classical input `s`: the circuit on `width s` wires, the quantum input
on wires `0 … qin−1` (other wires `|0⟩`), the classical output on wires `cBase … cBase+cout−1`
(measured in the computational basis) and the quantum output on wires `qBase … qBase+qout−1`. -/
structure QAlg (G : GateSet) where
  width : Str → ℕ
  circ : (s : Str) → GateSeq G (width s)
  qin : Str → ℕ
  cBase : Str → ℕ
  cout : Str → ℕ
  qBase : Str → ℕ
  qout : Str → ℕ

/-- The algorithm is QPT: one polynomial-time classical machine writes its circuit and registers. -/
def QAlg.IsQPT (A : QAlg G) : Prop :=
  IsUniform (fun s : Str => s) fun s => tup [encSeq (A.circ s), encNat (A.qin s), encNat (A.cBase s),
    encNat (A.cout s), encNat (A.qBase s), encNat (A.qout s)]

/-- The subnormalized quantum output of `A` on classical input `s` and quantum input `ρ` (any
register size `k`; the zero map unless `k = qin s`), conditioned on the classical output `z`. -/
def QAlg.run (A : QAlg G) (s : Str) {k : ℕ} (ρ : Matrix (Bits k) (Bits k) ℂ) (z : Bits (A.cout s)) :
    Matrix (Bits (A.qout s)) (Bits (A.qout s)) ℂ :=
  let J := placeEmbed (A.width s) 0 k
  let U := seqU (A.circ s)
  let Pz : Matrix (Bits (A.width s)) (Bits (A.width s)) ℂ := Matrix.diagonal fun y =>
    if ∀ t : Fin (A.cout s), ∀ u : Fin (A.width s), u.val = A.cBase s + t.val → y u = z t then 1 else 0
  if k = A.qin s then restrictWin0 (A.width s) (A.qBase s) (A.qout s) (Pz * U * J * ρ * Jᴴ * Uᴴ * Pz)
  else 0

/-- `Pr[A(s, ρ) = z]` for the classical output. -/
def QAlg.prob (A : QAlg G) (s : Str) {k : ℕ} (ρ : Matrix (Bits k) (Bits k) ℂ) (z : Bits (A.cout s)) : ℝ :=
  (A.run s ρ z).trace.re

/-- The trivial (0-qubit) quantum input. -/
def noQ : Matrix (Bits 0) (Bits 0) ℂ := 1

/-- A classical randomized algorithm: a function of the input and `coins` uniform random bits. -/
structure CAlg where
  coins : Str → ℕ
  f : (s : Str) → Bits (coins s) → Str

/-- The algorithm is PPT: polynomial-time computable on (input, coins), polynomially many coins. -/
def CAlg.IsPPT (A : CAlg) : Prop :=
  PolyTimeComputable (fun s => A.f (comp s 0) (bitsOf _ (comp s 1))) ∧
    ∃ p : Polynomial ℕ, ∀ s, A.coins s ≤ p.eval s.length

/-- `Pr[A(s) = z]`. -/
def CAlg.prob (A : CAlg) (s : Str) (z : Str) : ℝ :=
  ((Finset.univ.filter fun c => A.f s c = z).card : ℝ) / 2 ^ A.coins s

/-- Non-uniform QPT distinguishers on a quantum input of `L` qubits (with quantum advice). -/
def NUAlg.acceptQ {L : ℕ} (D : NUAlg G L) (σ : Matrix (Bits L) (Bits L) ℂ) : ℝ :=
  accProb (wireProj D.out true) (seqU D.gates * kronBits σ D.advice * (seqU D.gates)ᴴ)

/-- **Computational indistinguishability of quantum states** against QPT algorithms with quantum
advice. -/
def CompIndistQ (G : GateSet) (L : ℕ → ℕ) (σ₀ σ₁ : (κ : ℕ) → Matrix (Bits (L κ)) (Bits (L κ)) ℂ) :
    Prop :=
  ∀ D : (κ : ℕ) → NUAlg G (L κ), IsNUQPT L D →
    Negligible fun κ => |(D κ).acceptQ (σ₀ κ) - (D κ).acceptQ (σ₁ κ)|

/-- A classical string as a basis state on `L` qubits. -/
def basisSt (L : ℕ) (s : Str) : Matrix (Bits L) (Bits L) ℂ := proj (ket (bitsOf L s))

/-! ## PKE with publicly verifiable certified deletion (Definition 18) -/

/-- The algorithms of a PKE with publicly verifiable certified deletion: `KeyGen(1^λ) → (sk, pk)`
(classical, output `tup[sk, pk]`), `Enc(pk, m) → (|ct⟩, vk)` (quantum; classical output `vk`, quantum
output `|ct⟩`), `Dec(sk, |ct⟩) → m`, `Del(|ct⟩) → cert`, `Ver(vk, cert) → Accept/Reject`
(deterministic classical, output bit). Classical inputs are tuples. -/
structure PVCDPKE (G : GateSet) where
  keygen : CAlg
  enc : QAlg G
  dec : QAlg G
  del : QAlg G
  ver : Str → Str → Bool

/-- The probability of an event over `(sk, pk) ← KeyGen(1^λ)`. -/
def keyAvg (kg : CAlg) (l : ℕ) (E : Str → Str → ℝ) : ℝ :=
  ∑ c : Bits (kg.coins (unary l)), (1 / 2 ^ kg.coins (unary l) : ℝ) *
    E (comp (kg.f (unary l) c) 0) (comp (kg.f (unary l) c) 1)

/-- The average of a matrix-valued function over `(sk, pk) ← KeyGen(1^λ)`. -/
def keyAvgM (kg : CAlg) (l : ℕ) {ι : Type} [Fintype ι] (E : Str → Str → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ c : Bits (kg.coins (unary l)), (1 / 2 ^ kg.coins (unary l) : ℂ) •
    E (comp (kg.f (unary l) c) 0) (comp (kg.f (unary l) c) 1)

/-- `PVCD-Exp(b)` of Definition 18 for an adversary `A` (classical input `tup[pk, vk]`, quantum input
`|ct⟩`, classical output `cert`, quantum output `R_A`) and messages `m₀, m₁`: the subnormalized output
`(R_A, pk, sk)` when `Ver(vk, cert)` accepts, as a block indexed by `(pk, sk)` (`some`), and the
probability of `⊥` (`none`). -/
def pvcdExp (S : PVCDPKE G) (A : QAlg G) (l : ℕ) (m : Str) :
    Option (Str × Str) → (r : ℕ) → Matrix (Bits r) (Bits r) ℂ := fun o r =>
  ∑ c : Bits (S.keygen.coins (unary l)),
    let sk := comp (S.keygen.f (unary l) c) 0
    let pk := comp (S.keygen.f (unary l) c) 1
    (1 / 2 ^ S.keygen.coins (unary l) : ℂ) •
      ∑ vk : Bits (S.enc.cout (tup [pk, m])),
        let ct := S.enc.run (tup [pk, m]) noQ vk
        ∑ cert : Bits (A.cout (tup [pk, strOf vk])),
          let out := A.run (tup [pk, strOf vk]) ct cert
          if S.ver (strOf vk) (strOf cert) = true then
            (if o = some (pk, sk) ∧ r = A.qout (tup [pk, strOf vk]) then
              (if h : A.qout (tup [pk, strOf vk]) = r then h ▸ out else 0) else 0)
          else (if o = none then out.trace • proj (ket (zeros r)) else 0)

/-- The classical labels of the output of `PVCD-Exp`: `(pk, sk)` for every key pair, and `⊥`. -/
def pvcdLabels (S : PVCDPKE G) (l : ℕ) : Finset (Option (Str × Str)) :=
  (Finset.univ.image fun c : Bits (S.keygen.coins (unary l)) =>
    some (comp (S.keygen.f (unary l) c) 1, comp (S.keygen.f (unary l) c) 0)) ∪ {none}

/-- **Definition 18**: decryption correctness, semantic security, correctness of deletion and
publicly verifiable certified deletion security, for messages in `{0,1}^λ` (correctness for every
`m ∈ {0,1}^λ`; the security games for every pair `m₀(λ), m₁(λ) ∈ {0,1}^λ`):
`½‖PVCD-Exp(0) − PVCD-Exp(1)‖₁ = negl(λ)` for every QPT adversary whose register `R_A` has `r(λ)`
qubits (the trace distance of the two classical-quantum outputs is the sum over the classical
`(pk, sk)` / `⊥` labels). -/
def PVCDPKE.IsSecure (S : PVCDPKE G) : Prop :=
  S.keygen.IsPPT ∧ S.enc.IsQPT ∧ S.dec.IsQPT ∧ S.del.IsQPT ∧
    PolyTimeComputable (fun s => [S.ver (comp s 0) (comp s 1)]) ∧
  -- decryption correctness
  (∃ ν : ℕ → ℝ, Negligible ν ∧ ∀ l (m : Str), m.length = l → 1 - ν l ≤ keyAvg S.keygen l fun sk pk =>
    ∑ vk, ∑ z, if strOf z = m then S.dec.prob sk (S.enc.run (tup [pk, m]) noQ vk) z else 0) ∧
  -- semantic security: (pk, vk, |ct⟩) for m₀ vs m₁, padded to a common length
  (∀ (L : ℕ → ℕ) (m₀ m₁ : ℕ → Str), (∀ l, (m₀ l).length = l ∧ (m₁ l).length = l) →
    ∀ σ : Bool → (κ : ℕ) → Matrix (Bits (L κ)) (Bits (L κ)) ℂ,
      (∀ b κ, σ b κ = keyAvgM S.keygen κ fun _ pk =>
        ∑ vk, let ct := S.enc.run (tup [pk, if b then m₁ κ else m₀ κ]) noQ vk
          if h : (tup [pk, strOf vk]).length + S.enc.qout (tup [pk, if b then m₁ κ else m₀ κ]) = L κ then
            ((h ▸ kronBits (basisSt _ (tup [pk, strOf vk])) ct) : Matrix (Bits (L κ)) (Bits (L κ)) ℂ)
          else 0) → CompIndistQ G L (σ false) (σ true)) ∧
  -- correctness of deletion
  (∃ ν : ℕ → ℝ, Negligible ν ∧ ∀ l (m : Str), m.length = l → 1 - ν l ≤ keyAvg S.keygen l fun _ pk =>
    ∑ vk, ∑ cert, if S.ver (strOf vk) (strOf cert) = true then
      S.del.prob (unary l) (S.enc.run (tup [pk, m]) noQ vk) cert else 0) ∧
  -- publicly verifiable certified deletion security
  (∀ (A : QAlg G), A.IsQPT → ∀ (r : ℕ → ℕ) (m₀ m₁ : ℕ → Str), (∀ l, (m₀ l).length = l ∧ (m₁ l).length = l) →
    Negligible fun l => ∑ o ∈ pvcdLabels S l,
      traceDist (pvcdExp S A l (m₀ l) o (r l)) (pvcdExp S A l (m₁ l) o (r l)))

/-! ## Post-quantum signatures -/

/-- A signature scheme: `KeyGen(1^λ) → tup[sk, pk]`, `Sign(sk, m; coins)`, `Ver(pk, m, σ)`. -/
structure SigScheme where
  keygen : CAlg
  sign : CAlg
  ver : Str → Str → Str → Bool
  mlen : ℕ → ℕ
  slen : ℕ → ℕ

/-- The existential-unforgeability challenger with `Q` classical signing queries as a verifier:
round `0` sends `pk`; round `i ∈ [1, Q]` sends a signature on the `i`-th query; the final answer is the
forgery `(m*, σ*)`; it "accepts" iff `Ver(pk, m*, σ*)` and `m*` was not queried. -/
def SigScheme.eufVerifier (S : SigScheme) (Q : ℕ → ℕ) : Verifier where
  shape l _ :=
    { rounds := Q l + 1
      qlen := S.slen l + (S.keygen.f (unary l) (fun _ => false)).length
      alen := S.mlen l + S.slen l
      coins := S.keygen.coins (unary l) + Q l * S.sign.coins (unary l) }
  vf s :=
    let l := unaryVal (comp s 0)
    let r := comp s 2
    let i := unaryVal (comp s 3)
    let ans := (untup s).drop 4
    let kc := S.keygen.coins (unary l)
    let key := S.keygen.f (unary l) (bitsOf _ r)
    let sk := comp key 0
    let pk := comp key 1
    let sc := S.sign.coins (unary l)
    let msg (j : ℕ) := sub (ans.getD j []) 0 (S.mlen l)
    if i = 0 then pk
    else if i ≤ Q l then
      S.sign.f (tup [sk, msg (i - 1)]) (bitsOf _ (sub r (kc + (i - 1) * sc) sc))
    else
      let f := ans.getD (Q l) []
      [S.ver pk (sub f 0 (S.mlen l)) (sub f (S.mlen l) (S.slen l)) &&
        !((List.range (Q l)).any fun j => decide (msg j = sub f 0 (S.mlen l)))]

/-- **A post-quantum signature scheme**: PPT algorithms, correctness, and existential unforgeability
under (classical) chosen-message attacks by QPT adversaries: for every polynomial number `Q` of
signing queries, every QPT forger succeeds with negligible probability. -/
def SigScheme.IsSecure (S : SigScheme) : Prop :=
  S.keygen.IsPPT ∧ S.sign.IsPPT ∧ PolyTimeComputable (fun s => [S.ver (comp s 0) (comp s 1) (comp s 2)]) ∧
  (∀ l c (m : Str) (c' : Bits (S.sign.coins (tup [comp (S.keygen.f (unary l) c) 0, m]))),
    m.length = S.mlen l →
    S.ver (comp (S.keygen.f (unary l) c) 1) m (S.sign.f (tup [comp (S.keygen.f (unary l) c) 0, m]) c') = true) ∧
  ∀ Q : Polynomial ℕ, SoundNegl (G := G) (S.eufVerifier fun l => Q.eval l) ⟨Set.univ, Set.univ⟩
    (fun _ _ => True) (fun _ _ => 0)

/-! ## PKE with public proofs of no-intrusion (Definitions 15, 16) -/

/-- The algorithms of a PKE with a public proof of no-intrusion: `KeyGen(1^λ) → tup[pk, sk]`,
`VKGen(1^λ) → tup[vk_p, vk_s]` (classical), `Enc(pk, m, vk_s) → ct` (quantum output), `Dec(sk, ct)`,
and the PoNI protocol, whose verifier reads `vk_p` as its instance and whose honest prover's input
register is the ciphertext. -/
structure PoNIPKE (G : GateSet) where
  keygen : CAlg
  vkgen : CAlg
  enc : QAlg G
  dec : QAlg G
  poni : Protocol G

/-- Averages over `(pk, sk) ← KeyGen`, `(vk_p, vk_s) ← VKGen`. -/
def PoNIPKE.keysAvg (S : PoNIPKE G) (l : ℕ) (E : Str → Str → Str → Str → ℝ) : ℝ :=
  keyAvg S.keygen l fun pk sk => keyAvg S.vkgen l fun vkp vks => E pk sk vkp vks

/-- Matrix-valued average over both key generations. -/
def PoNIPKE.keysAvgM (S : PoNIPKE G) (l : ℕ) {ι : Type} [Fintype ι]
    (E : Str → Str → Str → Str → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  keyAvgM S.keygen l fun pk sk => keyAvgM S.vkgen l fun vkp vks => E pk sk vkp vks

/-- The honest ciphertext state `Enc(pk, m, vk_s)`. -/
def PoNIPKE.ct (S : PoNIPKE G) (pk m vks : Str) :
    Matrix (Bits (S.enc.qout (tup [pk, m, vks]))) (Bits (S.enc.qout (tup [pk, m, vks]))) ℂ :=
  ∑ z, S.enc.run (tup [pk, m, vks]) noQ z

/-- **Definition 15**, for the message space `{0,1}^λ` (the messages of the game of Definition 16):
correctness, semantic security (`(ct₀, vk_p) ≈_c (ct₁, vk_p)`), and PoNI correctness with state
preservation: negligible `μ₁, μ₂` with
`Pr[b = Accept ∧ ½‖ρ' − ρ_ct‖₁ ≤ μ₁(λ)] ≥ 1 − μ₂(λ)` over key generation, encryption and the audit,
`ρ'` the residual ciphertext conditioned on the protocol randomness and outcomes. -/
def PoNIPKE.IsPKEwithPoNI (S : PoNIPKE G) : Prop :=
  S.keygen.IsPPT ∧ S.vkgen.IsPPT ∧ S.enc.IsQPT ∧ S.dec.IsQPT ∧ VerifierPPT S.poni.V ∧
    ProverUniform S.poni ∧
  (∀ l x, S.poni.wOff l x = 0) ∧
  (∃ ν : ℕ → ℝ, Negligible ν ∧ ∀ l (m : Str), m.length = l → 1 - ν l ≤ S.keysAvg l fun pk sk _ vks =>
    ∑ z, if strOf z = m then S.dec.prob sk (S.ct pk m vks) z else 0) ∧
  (∀ (L : ℕ → ℕ) (m₀ m₁ : ℕ → Str), (∀ l, (m₀ l).length = l ∧ (m₁ l).length = l) →
    ∀ σ : Bool → (κ : ℕ) → Matrix (Bits (L κ)) (Bits (L κ)) ℂ,
      (∀ b κ, σ b κ = S.keysAvgM κ fun pk _ vkp vks =>
        let ct := S.ct pk (if b then m₁ κ else m₀ κ) vks
        if h : S.enc.qout (tup [pk, if b then m₁ κ else m₀ κ, vks]) + vkp.length = L κ then
          ((h ▸ kronBits ct (basisSt _ vkp)) : Matrix (Bits (L κ)) (Bits (L κ)) ℂ) else 0) →
      CompIndistQ G L (σ false) (σ true)) ∧
  (∃ μ₁ μ₂ : ℕ → ℝ, Negligible μ₁ ∧ Negligible μ₂ ∧ ∀ l (m : Str), m.length = l →
    1 - μ₂ l ≤ S.keysAvg l fun pk _ vkp vks =>
      let ρct := S.ct pk m vks
      probEv S.poni.V l vkp (S.poni.P l vkp) (S.poni.initMixed l vkp _ ρct)
        fun r rec σ => S.poni.V.verdict l vkp r (allAns rec) = true ∧
          traceDist (Matrix.of fun w w' => S.poni.residual l vkp _ σ (w, ()) (w', ())) ρct ≤ μ₁ l)

/-- The split of a register of `a + b` qubits into `(H, P)`: the state with `H` the first `a` wires. -/
def splitHP {a b : ℕ} (ω : Matrix (Bits (a + b)) (Bits (a + b)) ℂ) :
    Matrix (Bits b × Bits a) (Bits b × Bits a) ℂ :=
  Matrix.of fun p p' => ω ((splitBits a b).symm (p.2, p.1)) ((splitBits a b).symm (p'.2, p'.1))

/-- **The game `PoNI-Enc-S(A)` (Definition 16)** for `A = (A₁, A_P, A_H)`: `m ← {0,1}^λ`, keys, `ct`;
`A₁(pk, ct, vk_p)` outputs registers `(H, P)` (`hLen` and `pLen` qubits); the final PoNI runs with
`A_P` holding `P` (on its input wires) and `H` untouched; `A_H(H, sk, vk)` is a measurement
`{E_{m'}}` on `H`; the adversary wins iff the verifier accepts and `m' = m`. The winning probability. -/
def PoNIPKE.searchWin (S : PoNIPKE G) (A1 : QAlg G) (hLen pLen : ℕ → ℕ)
    (AP : (l : ℕ) → (x : Str) → Strategy G (S.poni.V.sh l x))
    (AH : (l : ℕ) → Str → Str → (m : Bits l) → Matrix (Bits (hLen l)) (Bits (hLen l)) ℂ) (l : ℕ) : ℝ :=
  ∑ m : Bits l, (1 / 2 ^ l : ℝ) * S.keysAvg l fun pk sk vkp vks =>
    let ω := ∑ z, A1.run (tup [pk, vkp]) (S.ct pk (strOf m) vks) z
    if h : A1.qout (tup [pk, vkp]) = hLen l + pLen l then
      let ωHP := splitHP (a := hLen l) (b := pLen l) (h ▸ ω)
      let J := placeEmbed (AP l vkp).mem (S.poni.V.sh l vkp).inBase (pLen l) ⊗ₖ
        (1 : Matrix (Bits (hLen l)) (Bits (hLen l)) ℂ)
      (1 / 2 ^ (S.poni.V.sh l vkp).coins : ℝ) * ∑ r, ∑ rec ∈ recSet (AP l vkp),
        if S.poni.V.verdict l vkp r (allAns rec) = true then
          ((ptrace1 (outState S.poni.V l vkp (AP l vkp) (J * ωHP * Jᴴ) r rec)) *
            AH l sk (tup [vkp, vks]) m).trace.re
        else 0
    else 0

/-- **Definition 16, everlasting search security**: for all QPT `A₁` and `A_P` and every (unbounded)
measurement family `A_H` (POVMs on `H` indexed by `(sk, vk)`), `Pr[1 ← PoNI-Enc-S(A)] = negl(λ)`. -/
def PoNIPKE.EverlastingSearch (S : PoNIPKE G) : Prop :=
  ∀ (A1 : QAlg G) (hLen pLen : ℕ → ℕ), A1.IsQPT →
    ∀ AP : (l : ℕ) → (x : Str) → Strategy G (S.poni.V.sh l x), IsQPTProver S.poni.V AP →
      ∀ AH : (l : ℕ) → Str → Str → (m : Bits l) → Matrix (Bits (hLen l)) (Bits (hLen l)) ℂ,
        (∀ l sk vk, (∀ m, (AH l sk vk m).PosSemidef) ∧ ∑ m, AH l sk vk m = 1) →
        Negligible fun l => S.searchWin A1 hLen pLen AP AH l

/-! ## Construction 5 (pp. 65–66, PDF 68–69) -/

/-- The NP language of step 3 of Construction 5, `L = {vk' : ∃ cert, PKE.Ver(vk', cert) = Accept}`,
at security parameter `λ`: instances are `tup[1^λ, vk']` and certificates have the length of `Del`'s
output at `λ`. -/
def PVCDPKE.certLang (P : PVCDPKE G) : Set Str :=
  {y | ∃ cert : Bits (P.del.cout (unary (unaryVal (comp y 0)))), P.ver (comp y 1) (strOf cert) = true}

/-- A **Karp reduction from `PVCDPKE.certLang` to 3-coloring** with a polynomial-time witness map:
`red` and `wmap` are polynomial-time, `y ∈ L ↔ red y ∈ 3COL`, and every accepting certificate `cert`
for `y` is mapped to a valid colouring `wmap(y, cert)` of `red y` (of the witness length of
`threeCol`). -/
def IsKarpRedThreeCol (P : PVCDPKE G) (red : Str → Str) (wmap : Str → Str → Str) : Prop :=
  PolyTimeComputable red ∧ PolyTimeComputable (fun s => wmap (comp s 0) (comp s 1)) ∧
  (∀ y, y ∈ P.certLang ↔ red y ∈ threeCol.lang) ∧
  ∀ y (cert : Bits (P.del.cout (unary (unaryVal (comp y 0))))), P.ver (comp y 1) (strOf cert) = true →
    (wmap y (strOf cert)).length = threeCol.wlen (red y).length ∧
      threeCol.rel (red y) (wmap y (strOf cert)) = true

/-- The hypothesis of Theorem 16 that **Construction 2 is a state-preserving argument of knowledge
for NP**, for the dual-mode family `F` (two-bit inputs), security-parameter schedule `lp` and number
of parallel copies `k`: an efficient honest prover makes Construction 2's verifier a
witness-preserving argument for 3-coloring with negligible preservation error and zero soundness
error (plus negligible), and the verifier is an argument of knowledge. -/
def C2StatePreservingAoK (F : DMTF G) (lp k : ℕ → ℕ → ℕ) : Prop :=
  F.N = (fun _ => 2) ∧ F.IsDMTF ∧ PolyBounded2 lp ∧ PolyBounded2 k ∧
    ∃ (P2 : (l : ℕ) → (x : Str) → Strategy G ((c2Verifier F lp k).sh l x)) (μ₁ μ₂ : ℕ → ℝ),
      Negligible μ₁ ∧
      IsWPA ⟨c2Verifier F lp k, P2, fun _ x => 2 * x.length, fun _ _ => 0⟩ threeCol μ₁ μ₂
        (fun _ _ => 0) ∧
      IsNPAoK (G := G) (c2Verifier F lp k) threeCol (fun _ => 0)

/-- A classical algorithm whose two-component output `tup[a, b]` is swapped to `tup[b, a]`. -/
def CAlg.swap (A : CAlg) : CAlg where
  coins := A.coins
  f s c := tup [comp (A.f s c) 1, comp (A.f s c) 0]

/-- **`KeyGen` of Construction 5**: `(sk, pk) ← PKE.KeyGen(1^λ)` (output in the `tup[pk, sk]` order of
`PoNIPKE`). -/
def c5KeyGen (P : PVCDPKE G) : CAlg := P.keygen.swap

/-- **`VKGen` of Construction 5**: `(sk_Sig, pk_Sig) ← Sig.KeyGen(1^λ)`, `vk_s = sk_Sig`,
`vk_p = pk_Sig` (output `tup[vk_p, vk_s]`). -/
def c5VKGen (Sig : SigScheme) : CAlg := Sig.keygen.swap

/-- **`Enc` of Construction 5**, as a specification of a quantum algorithm `E`: on classical input
`(pk, m, vk_s)` its (classical-output-averaged) quantum output is `|ct'⟩ = (|ct⟩, vk', σ)` with
`(|ct⟩, vk') ← PKE.Enc(pk, m)` and `σ ← Sig.Sign(vk_s, vk')`: the PKE ciphertext register followed by
`Lc` qubits holding the classical pair `tup[vk', σ]` in the computational basis (zero-padded; the pair
is self-delimiting), for a length `Lc` that fits every such pair. -/
def IsC5Enc (P : PVCDPKE G) (Sig : SigScheme) (E : QAlg G) : Prop :=
  ∀ pk m vks, ∃ Lc : ℕ, ∃ h : P.enc.qout (tup [pk, m]) + Lc = E.qout (tup [pk, m, vks]),
    (∀ (vk : Bits (P.enc.cout (tup [pk, m]))) (c : Bits (Sig.sign.coins (tup [vks, strOf vk]))),
      (tup [strOf vk, Sig.sign.f (tup [vks, strOf vk]) c]).length ≤ Lc) ∧
    ∑ z, E.run (tup [pk, m, vks]) noQ z =
      h ▸ ∑ vk : Bits (P.enc.cout (tup [pk, m])), ∑ c : Bits (Sig.sign.coins (tup [vks, strOf vk])),
        (1 / 2 ^ Sig.sign.coins (tup [vks, strOf vk]) : ℂ) •
          kronBits (P.enc.run (tup [pk, m]) noQ vk)
            (basisSt Lc (tup [strOf vk, Sig.sign.f (tup [vks, strOf vk]) c]))

/-- **`Dec` of Construction 5**, as a specification of a quantum algorithm `D`: `Dec(sk, (|ct⟩, vk', σ))`
runs `PKE.Dec(sk, |ct⟩)` and ignores `(vk', σ)`: its input register is the PKE ciphertext register
followed by `Lc` further qubits, its classical output has the length of `PKE.Dec`'s, and on every
product input `ρ ⊗ ω` its output distribution is `Tr(ω)` times that of `PKE.Dec` on `ρ` (by
linearity, on every input it is `PKE.Dec` after discarding the last `Lc` qubits). -/
def IsC5Dec (P : PVCDPKE G) (D : QAlg G) : Prop :=
  ∀ sk, ∃ hc : P.dec.cout sk = D.cout sk, ∃ Lc : ℕ, D.qin sk = P.dec.qin sk + Lc ∧
    ∀ (ρ : Matrix (Bits (P.dec.qin sk)) (Bits (P.dec.qin sk)) ℂ) (ω : Matrix (Bits Lc) (Bits Lc) ℂ)
      (z : Bits (P.dec.cout sk)),
      D.prob sk (kronBits ρ ω) (hc ▸ z) = ω.trace.re * P.dec.prob sk ρ z

/-- The largest 3-coloring instance `red(tup[1^λ, v])` over the strings `v` of length `≤ b(λ)`. -/
def c5MaxInst (red : Str → Str) (b : ℕ → ℕ) (l : ℕ) : ℕ :=
  (Finset.range (b l + 1)).sup fun j => (Finset.univ : Finset (Bits j)).sup fun v =>
    (red (tup [unary l, strOf v])).length

/-- **The verifier of Construction 5's proof of no-intrusion** (p. 66, PDF 69), built from the
signature scheme `Sig`, Construction 2's verifier `c2Verifier F lp k`, the Karp reduction `red` and a
budget `b(λ)` for the prover's first message. Instance: `vk_p = pk_Sig`. Rounds:
(0) empty query; the prover answers `tup[vk', σ]` (zero-padded);
(1)–(3) if `|tup[vk', σ]| ≤ b(λ)` and `Sig.Ver(pk_Sig, vk', σ)` accepts, the three rounds of
Construction 2 on the 3-coloring instance `red(tup[1^λ, vk'])` at security parameter `λ` (with the first
coins and with the answers truncated to Construction 2's lengths); otherwise empty queries (the paper's
"immediately output reject").
Verdict: accept iff the length check and the signature verify and Construction 2's verifier accepts.
The shape is the maximum of Construction 2's over the possible instance lengths. -/
def c5PoNIVerifier (Sig : SigScheme) (F : DMTF G) (lp k : ℕ → ℕ → ℕ) (red : Str → Str)
    (b : ℕ → ℕ) : Verifier where
  shape l _ :=
    let N := c5MaxInst red b l
    let sh2 (n : ℕ) := (c2Verifier F lp k).shape l n
    { rounds := 4
      qlen := (Finset.range (N + 1)).sup fun n => (sh2 n).qlen
      alen := max (b l) ((Finset.range (N + 1)).sup fun n => (sh2 n).alen)
      coins := (Finset.range (N + 1)).sup fun n => (sh2 n).coins }
  vf s :=
    let l := unaryVal (comp s 0)
    let vkp := comp s 1
    let r := comp s 2
    let i := unaryVal (comp s 3)
    let a0 := comp s 4
    let vk' := comp a0 0
    let σ := comp a0 1
    let x2 := red (tup [unary l, vk'])
    let sh2 := (c2Verifier F lp k).shape l x2.length
    let r2 := sub r 0 sh2.coins
    let ans2 := ((untup s).drop 5).map fun a => sub a 0 sh2.alen
    let proceed : Bool := decide ((tup [vk', σ]).length ≤ b l) && Sig.ver vkp vk' σ
    let c2 (j : ℕ) := (c2Verifier F lp k).vf (tup ([unary l, x2, r2, unary j] ++ ans2))
    if i = 0 then []
    else if i ≤ 3 then (if proceed then c2 (i - 1) else [])
    else [proceed && decide ((c2 3).head? = some true)]

/-- The honest `(vk', σ)` of Construction 5 fit the first-message budget `b(λ)`: for every key pair
in the support of `PKE.KeyGen(1^λ)`, every signing key in the support of `Sig.KeyGen(1^λ)`, every
message `m ∈ {0,1}^λ`, every `vk'` output by `PKE.Enc(pk, m)` and every signature
`σ ← Sig.Sign(sk_Sig, vk')`, `|tup[vk', σ]| ≤ b(λ)`. -/
def C5Fits (P : PVCDPKE G) (Sig : SigScheme) (b : ℕ → ℕ) : Prop :=
  ∀ l (c : Bits (P.keygen.coins (unary l))) (c' : Bits (Sig.keygen.coins (unary l))) (m : Bits l)
    (vk : Bits (P.enc.cout (tup [comp (P.keygen.f (unary l) c) 1, strOf m])))
    (cs : Bits (Sig.sign.coins (tup [comp (Sig.keygen.f (unary l) c') 0, strOf vk]))),
    (tup [strOf vk, Sig.sign.f (tup [comp (Sig.keygen.f (unary l) c') 0, strOf vk]) cs]).length ≤ b l

end QCatCVQC


