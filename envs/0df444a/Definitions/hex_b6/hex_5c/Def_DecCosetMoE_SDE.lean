-- Prove2me | Definitions.hex_b6.hex_5c.Def_DecCosetMoE_SDE
-- name    : DecCosetMoE_SDE
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:45:25.401729+00:00
-- url     : https://prove2.me/theorems/b65c9422-4266-5529-899a-f460380900dc
-- title:
--   Single-decryptor encryption: syntax, correctness, QPT-ness and the security games of Definitions 13–22 (CPA, search, CPA+, strong, SDE-CORR), separable attacks, Remark 1 test
-- statement:
--   An SDE scheme (Definition 13) is described by the distribution of $(pk,sk)$ from GenKey (a classical-quantum state), the ciphertext distribution of Enc, and the POVM of Dec; it is QPT when uniform QPT algorithms realize Dec exactly and GenKey, Enc within negligible distance; correct when $\Pr[\mathrm{Dec}(sk,\mathrm{Enc}(pk,m))=m]\ge1-\mathrm{negl}$ for every message family in $M=\{0,1\}^{p(\lambda)}$; perfectly correct when this probability is $1$. In every game $A$ receives $(1^\lambda,pk)$ and $sk$, outputs message choices (tuple components of its classical output) and registers $R_1,R_2$; $B$, $C$ receive their challenge. IND-CPA, IDEN-CPA, IND-SEARCH, IDEN-SEARCH, CPA+ (Definitions 14–18) as printed. The CPA test operator $P^{cpa}_D[pk;m_0,m_1]$ and search test operator; strong CPA / strong search (Definitions 19–20) apply $1[P\ge1/2+\gamma]$, resp. $1[P\ge1/|M|+\gamma]$, to both decryptors, for every inverse polynomial $\gamma$. Admissible samplers (Definition 21) and SDE-CORR (Definition 22: $1^N$, mode IND/IDEN, $4N$ resp. $2N$ messages, sampler bits, independent ciphertext batches), with a restriction on $(N,\text{mode})$ for single-ciphertext and separate-mode security. Separable splitters (p. 45) and the test $T_\gamma=1[|H_B|\ge\gamma]\otimes1[|H_C|\ge\gamma]$ of Remark 1.
--
--   **Formalization Note** A message outside $M$ loses. Decryptors $D_X=(R_X,X)$ use the receiver algorithm as their circuit.
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Definitions 13–22 pp. 30–34, Remark 1 p. 42, p. 45

import Mathlib
import Definitions.hex_f9.hex_73.Def_DecCosetMoE_Primitives

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace DecCosetMoE

open QAlgorithms QAlgorithms.Complexity QiOPoQ QiOPoQ.Supplement QAdvFew.PoQOracle

/-! # Single-decryptor encryption: syntax, correctness, and the security games of §4

arXiv:2608.18841v2, Definition 13 (p. 30), Definitions 14–20 (pp. 30–33), Definitions 21–22
(pp. 33–34), Remark 1 (p. 42), separable attacks (p. 45).

**Schemes.** A scheme is given by the behaviour of its algorithms (`SDEScheme`): the joint
distribution of `(pk, sk)` output by `GenKey(1^λ)` (a classical-quantum state: `gen λ pk` is
`Pr[pk]·sk_pk` on `skLen λ` qubits), the ciphertext distribution of `Enc(pk, m)`, and the POVM of
`Dec(·, ct)` on the key register. Definition 13 requires QPT algorithms: `Efficient` asks for
uniform QPT algorithms (`QAlg`) realizing them — `Dec` exactly, `GenKey` and `Enc` up to a
negligible statistical error (exact uniform sampling from a set whose size is not a power of two,
e.g. of a random subspace, is not possible with a fixed number of coins; this is the standard
reading of "QPT sampling").

**Adversaries.** `(A, B, C)` are uniform QPT algorithms (`QAlg`). `A` receives `(1^λ, pk)` and the
register `sk`, and outputs a classical string `y` (its message choices are tuple components of
`y`) and registers `R1` (to `B`) and `R2` (to `C`). After the split, `B` receives
`(1^λ, y, ct_B)` and acts on `R1` only, `C` likewise on `R2`. A message outside
`M = {0,1}^{msgLen(λ)}` makes the adversary lose. The decryptors of the strong games are
`D_B = (R1, B)` and `D_C = (R2, C)`. -/

variable {G : GateSet}

/-- The matrix `M` on `m` qubits read on the `𝔽₂^m`-indexed basis (bit `1 ↦ true`). -/
def bitsOfF2 {m : ℕ} (x : F2V m) : Bits m := fun i => decide (x i = 1)

/-- A matrix indexed by `𝔽₂^m` as an operator on `m` qubits. -/
def ofF2Mat {m : ℕ} (M : Matrix (F2V m) (F2V m) ℂ) : Matrix (Bits m) (Bits m) ℂ :=
  Matrix.of fun a b => M (fun i => if a i then 1 else 0) (fun i => if b i then 1 else 0)

/-- `E_{s ← d}[F(s)]` for a matrix-valued `F`. -/
def FDist.mexp {ι : Type*} [Fintype ι] (d : FDist) (F : Str → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  d.sum fun s p => (p : ℂ) • F s

/-- **A public-key single-decryptor encryption scheme** (Definition 13, p. 30), by the
behaviour of its algorithms. -/
structure SDEScheme where
  /-- `M = {0,1}^{msgLen(λ)}`. -/
  msgLen : ℕ → ℕ
  /-- Number of qubits of the quantum decryption key. -/
  skLen : ℕ → ℕ
  /-- `GenKey(1^λ)`: `gen λ pk = Pr[pk] · sk_pk`. -/
  gen : (lam : ℕ) → Str →₀ Matrix (Bits (skLen lam)) (Bits (skLen lam)) ℂ
  /-- `Enc(pk, m)`: the distribution of the classical ciphertext. -/
  enc : ℕ → Str → Str → FDist
  /-- `Dec(·, ct)`: the POVM element of output `m'` (a message or `⊥`). -/
  dec : (lam : ℕ) → Str → Str →₀ Matrix (Bits (skLen lam)) (Bits (skLen lam)) ℂ

/-- The objects are well formed: `GenKey` outputs a classical-quantum state, `Enc` a
probability distribution, `Dec` a POVM. -/
def SDEScheme.Valid (S : SDEScheme) : Prop :=
  (∀ lam pk, ((S.gen lam) pk).PosSemidef) ∧
    (∀ lam, (S.gen lam).sum (fun _ ρ => ρ.trace) = 1) ∧
    (∀ lam pk m, (S.enc lam pk m).IsProb) ∧
    (∀ lam ct m', ((S.dec lam ct) m').PosSemidef) ∧
    ∀ lam ct, (S.dec lam ct).sum (fun _ E => E) = 1

open Classical in
/-- **The scheme is QPT** (Definition 13): uniform QPT algorithms `GenKey`, `Enc`, `Dec` realize
it — `Dec` exactly (its POVM on the key register), `GenKey` and `Enc` within a negligible
distance (`GenKey`: for every test family `0 ⪯ g(pk) ⪯ I`, the acceptance probabilities differ by
at most `negl(λ)`; its key is its register `R1`). Inputs are `(1^λ)`, `(1^λ, pk, m)`, `(1^λ, ct)`. -/
def SDEScheme.Efficient (G : GateSet) (S : SDEScheme) : Prop :=
  ∃ (GenA EncA DecA : QAlg G) (μ : ℕ → ℝ), Negligible μ ∧
    (∀ lam, ∀ g : Str → Matrix (Bits (S.skLen lam)) (Bits (S.skLen lam)) ℂ,
      (∀ y, (g y).PosSemidef ∧ (1 - g y).PosSemidef) →
      |GenA.runSplit noO (unary lam) QSt.unit (fun y σ => reTr (g y * fit σ.lmat)) -
        (S.gen lam).sum (fun pk ρ => reTr (g pk * ρ))| ≤ μ lam) ∧
    (∀ lam pk m, EncA.CloseTo noO (tup [unary lam, pk, m]) (S.enc lam pk m) (μ lam)) ∧
    ∀ lam ct m', DecA.povm noO (tup [unary lam, ct]) (S.skLen lam) (· = m') = (S.dec lam ct) m'

/-- `Pr[Dec(sk, Enc(pk, m)) = m : (pk, sk) ← GenKey(1^λ)]`. -/
def SDEScheme.corrProb (S : SDEScheme) (lam : ℕ) (m : Str) : ℝ :=
  (S.gen lam).sum fun pk sk => (S.enc lam pk m).exp fun ct => reTr ((S.dec lam ct) m * sk)

/-- **Correctness** (Definition 13): for every message (family) `m ∈ M` there is a negligible
function with `Pr[m' = m] ≥ 1 − negl(λ)`. -/
def SDEScheme.Correct (S : SDEScheme) : Prop :=
  ∀ mf : ℕ → Str, (∀ lam, (mf lam).length = S.msgLen lam) →
    ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam, 1 - μ lam ≤ S.corrProb lam (mf lam)

/-- **Perfect correctness**: decryption of an honest encryption of `m ∈ M` returns `m` with
probability one. -/
def SDEScheme.PerfectlyCorrect (S : SDEScheme) : Prop :=
  ∀ lam (m : Str), m.length = S.msgLen lam → S.corrProb lam m = 1

/-- **An SDE scheme** (Definition 13): well formed, QPT and correct. -/
def SDEScheme.IsSDE (G : GateSet) (S : SDEScheme) : Prop :=
  S.Valid ∧ S.Efficient G ∧ S.Correct

/-- `Enc` is classical: a classical PPT algorithm on `(1^λ, pk, m)` has exactly the ciphertext
distribution (Theorem 16: "with classical encryption"). -/
def SDEScheme.ClassicalEnc (S : SDEScheme) : Prop :=
  ∃ M : UPPT, ∀ lam pk m, pptDist M (tup [unary lam, pk, m]) = S.enc lam pk m

/-! ### The common pre-challenge phase -/

/-- `Σ` over `(pk, sk) ← GenKey(1^λ)` and the run of `A(1^λ, pk, sk)` of `f(pk, y, σ_{R1R2})`. -/
def sdeSplit (S : SDEScheme) (A : QAlg G) (lam : ℕ) (f : Str → Str → BiSt → ℝ) : ℝ :=
  (S.gen lam).sum fun pk sk => A.runSplit noO (tup [unary lam, pk]) ⟨S.skLen lam, sk⟩ (f pk)

/-- The classical input `(1^λ, y, ct)` of a receiver. -/
def rin (lam : ℕ) (y ct : Str) : Str := tup [unary lam, y, ct]

/-- A receiver's POVM element for outputting `o` on challenge `ct`. -/
def rpovm (D : QAlg G) (lam : ℕ) (y ct o : Str) (n : ℕ) : Matrix (Bits n) (Bits n) ℂ :=
  D.povm noO (rin lam y ct) n (· = o)

/-- `m ∈ M`. -/
def SDEScheme.IsMsg (S : SDEScheme) (lam : ℕ) (m : Str) : Prop := m.length = S.msgLen lam

/-- `m_b` for a message pair. -/
def pick (m0 m1 : Str) (b : Bool) : Str := if b then m1 else m0

open Classical in
/-- **`Pr[SDE-IND-CPA = 1]`** (Definition 14, p. 30): `A` outputs `(m_{B,0}, m_{B,1}, m_{C,0},
m_{C,1})` (components `0..3` of `y`); independent `b_B, b_C`; independent encryptions
`ct_X ← Enc(pk, m_{X,b_X})`; win iff `b̃_B = b_B` and `b̃_C = b_C`. -/
def indCpaWin (S : SDEScheme) (A B C : QAlg G) (lam : ℕ) : ℝ :=
  sdeSplit S A lam fun pk y σ =>
    if ∀ j < 4, S.IsMsg lam (comp y j) then
      ∑ bB : Bool, ∑ bC : Bool, (1 / 4 : ℝ) *
        (S.enc lam pk (pick (comp y 0) (comp y 1) bB)).exp fun ctB =>
          (S.enc lam pk (pick (comp y 2) (comp y 3) bC)).exp fun ctC =>
            jointAcc σ (rpovm B lam y ctB (bstr bB)) (rpovm C lam y ctC (bstr bC))
    else 0

open Classical in
/-- **`Pr[SDE-IDEN-CPA = 1]`** (Definition 15, p. 31): one pair `(m_0, m_1)`, one bit `b`, one
ciphertext `ct ← Enc(pk, m_b)` given to both; win iff both output `b`. -/
def idenCpaWin (S : SDEScheme) (A B C : QAlg G) (lam : ℕ) : ℝ :=
  sdeSplit S A lam fun pk y σ =>
    if ∀ j < 2, S.IsMsg lam (comp y j) then
      ∑ b : Bool, (1 / 2 : ℝ) * (S.enc lam pk (pick (comp y 0) (comp y 1) b)).exp fun ct =>
        jointAcc σ (rpovm B lam y ct (bstr b)) (rpovm C lam y ct (bstr b))
    else 0

/-- **`Pr[SDE-IND-SEARCH = 1]`** (Definition 16, p. 31): independent uniform `m_B, m_C ∈ M`,
independent encryptions; win iff `m̃_B = m_B` and `m̃_C = m_C`. -/
def indSearchWin (S : SDEScheme) (A B C : QAlg G) (lam : ℕ) : ℝ :=
  sdeSplit S A lam fun pk y σ =>
    (unifBits (S.msgLen lam)).exp fun mB => (unifBits (S.msgLen lam)).exp fun mC =>
      (S.enc lam pk mB).exp fun ctB => (S.enc lam pk mC).exp fun ctC =>
        jointAcc σ (rpovm B lam y ctB mB) (rpovm C lam y ctC mC)

/-- **`Pr[SDE-IDEN-SEARCH = 1]`** (Definition 17, p. 32): one uniform `m`, one ciphertext given
to both; win iff both output `m`. -/
def idenSearchWin (S : SDEScheme) (A B C : QAlg G) (lam : ℕ) : ℝ :=
  sdeSplit S A lam fun pk y σ =>
    (unifBits (S.msgLen lam)).exp fun m => (S.enc lam pk m).exp fun ct =>
      jointAcc σ (rpovm B lam y ct m) (rpovm C lam y ct m)

open Classical in
/-- **`Pr[SDE-CPA⁺ = 1]`** (Definition 18, p. 32): the IND-CPA experiment won iff
`b̃_B ⊕ b̃_C = b_B ⊕ b_C`. -/
def cpaPlusWin (S : SDEScheme) (A B C : QAlg G) (lam : ℕ) : ℝ :=
  sdeSplit S A lam fun pk y σ =>
    if ∀ j < 4, S.IsMsg lam (comp y j) then
      ∑ bB : Bool, ∑ bC : Bool, (1 / 4 : ℝ) *
        (S.enc lam pk (pick (comp y 0) (comp y 1) bB)).exp fun ctB =>
          (S.enc lam pk (pick (comp y 2) (comp y 3) bC)).exp fun ctC =>
            ∑ gB : Bool, ∑ gC : Bool, if xor gB gC = xor bB bC then
              jointAcc σ (rpovm B lam y ctB (bstr gB)) (rpovm C lam y ctC (bstr gC)) else 0
    else 0

/-- IND-CPA anti-piracy security (Definition 14): every QPT `(A, B, C)` wins with probability at
most `1/2 + negl(λ)`. -/
def IndCpaSecure (G : GateSet) (S : SDEScheme) : Prop :=
  ∀ A B C : QAlg G, NegBound (indCpaWin S A B C) fun _ => 1 / 2

/-- IDEN-CPA anti-piracy security (Definition 15). -/
def IdenCpaSecure (G : GateSet) (S : SDEScheme) : Prop :=
  ∀ A B C : QAlg G, NegBound (idenCpaWin S A B C) fun _ => 1 / 2

/-- IND-SEARCH anti-piracy security (Definition 16): at most `1/|M| + negl(λ)`. -/
def IndSearchSecure (G : GateSet) (S : SDEScheme) : Prop :=
  ∀ A B C : QAlg G, NegBound (indSearchWin S A B C) fun lam => 1 / (2 : ℝ) ^ S.msgLen lam

/-- IDEN-SEARCH anti-piracy security (Definition 17). -/
def IdenSearchSecure (G : GateSet) (S : SDEScheme) : Prop :=
  ∀ A B C : QAlg G, NegBound (idenSearchWin S A B C) fun lam => 1 / (2 : ℝ) ^ S.msgLen lam

/-- CPA⁺ anti-piracy security (Definition 18). -/
def CpaPlusSecure (G : GateSet) (S : SDEScheme) : Prop :=
  ∀ A B C : QAlg G, NegBound (cpaPlusWin S A B C) fun _ => 1 / 2

/-! ### Strong anti-piracy (Definitions 19–20) -/

/-- **The CPA test operator** `P^cpa_D[pk; m_0, m_1]` (p. 32) of the decryptor `D = (R, D)` on an
`n`-qubit register: sample `b`, `ct ← Enc(pk, m_b)`, run `D(ct)`, accept iff the output is `b`. -/
def cpaOp (S : SDEScheme) (D : QAlg G) (lam : ℕ) (pk y m0 m1 : Str) (n : ℕ) :
    Matrix (Bits n) (Bits n) ℂ :=
  ∑ b : Bool, (1 / 2 : ℂ) • (S.enc lam pk (pick m0 m1 b)).mexp fun ct => rpovm D lam y ct (bstr b) n

/-- **The search test operator** `P^search_D[pk]` (p. 33): sample `m ← M`, `ct ← Enc(pk, m)`, run
`D(ct)`, accept iff the output is `m`. -/
def searchOp (S : SDEScheme) (D : QAlg G) (lam : ℕ) (pk y : Str) (n : ℕ) :
    Matrix (Bits n) (Bits n) ℂ :=
  (unifBits (S.msgLen lam)).mexp fun m => (S.enc lam pk m).mexp fun ct => rpovm D lam y ct m n

open Classical in
/-- **`Pr[SDE-STRONG-CPA(1^λ, γ) = 1]`** (Definition 19, p. 33): both `γ`-good CPA tests
`TI_{1/2+γ}(P^cpa_{D_X}[pk; m_{X,0}, m_{X,1}]) = 1[P^cpa ≥ 1/2 + γ]` (Definition 12, the
projective implementation's projector onto the outcomes `p ≥ 1/2 + γ`) accept on the joint state
of `D_B, D_C`. -/
def strongCpaWin (S : SDEScheme) (A B C : QAlg G) (γ : ℕ → ℝ) (lam : ℕ) : ℝ :=
  sdeSplit S A lam fun pk y σ =>
    if ∀ j < 4, S.IsMsg lam (comp y j) then
      jointAcc σ (fun n => projGE (cpaOp S B lam pk y (comp y 0) (comp y 1) n) (1 / 2 + γ lam))
        (fun n => projGE (cpaOp S C lam pk y (comp y 2) (comp y 3) n) (1 / 2 + γ lam))
    else 0

/-- **`Pr[SDE-STRONG-SEARCH(1^λ, γ) = 1]`** (Definition 20, p. 33): both `γ`-good search tests
`TI_{1/|M|+γ}(P^search_{D_X}[pk])` accept. -/
def strongSearchWin (S : SDEScheme) (A B C : QAlg G) (γ : ℕ → ℝ) (lam : ℕ) : ℝ :=
  sdeSplit S A lam fun pk y σ =>
    jointAcc σ
      (fun n => projGE (searchOp S B lam pk y n) (1 / (2 : ℝ) ^ S.msgLen lam + γ lam))
      (fun n => projGE (searchOp S C lam pk y n) (1 / (2 : ℝ) ^ S.msgLen lam + γ lam))

/-- Strong CPA anti-piracy security (Definition 19): for every inverse polynomial `γ` and every
QPT adversary, `Pr[SDE-STRONG-CPA(1^λ, γ(λ)) = 1] ≤ negl(λ)`. -/
def StrongCpaSecure (G : GateSet) (S : SDEScheme) : Prop :=
  ∀ γ : ℕ → ℝ, IsInvPoly γ → ∀ A B C : QAlg G, NegBound (strongCpaWin S A B C γ) fun _ => 0

/-- Strong search anti-piracy security (Definition 20). -/
def StrongSearchSecure (G : GateSet) (S : SDEScheme) : Prop :=
  ∀ γ : ℕ → ℝ, IsInvPoly γ → ∀ A B C : QAlg G, NegBound (strongSearchWin S A B C γ) fun _ => 0

/-! ### Correlated-challenge decision security (Definitions 21–22) -/

open Classical in
/-- **An admissible challenge sampler** (Definition 21, eq. (19), p. 33) for `S`: a QPT algorithm
with classical output such that for every `pk` that `GenKey(1^λ)` can output, on input
`(1^λ, pk, IND)` it returns two bits `(b_B, b_C)` with uniform marginals, and on
`(1^λ, pk, IDEN)` one uniform bit (`IND`, `IDEN` encoded as the bits `0`, `1`). -/
def AdmissibleSampler (S : SDEScheme) (Samp : QAlg G) : Prop :=
  ∀ lam, ∀ pk ∈ (S.gen lam).support,
    (∀ X : Fin 2, ∀ β : Bool,
      (Samp.outDist noO (tup [unary lam, pk, bstr false])).exp
        (fun o => if o.length = 2 ∧ o.getD X.val false = β then 1 else 0) = 1 / 2) ∧
    ∀ β : Bool, (Samp.outDist noO (tup [unary lam, pk, bstr true])).exp
      (fun o => if o = bstr β then 1 else 0) = 1 / 2

/-- `E` over independent encryptions `ct_i ← Enc(pk, m_i)` of a list of messages. -/
def encListExp (S : SDEScheme) (lam : ℕ) (pk : Str) : List Str → (List Str → ℝ) → ℝ
  | [], g => g []
  | m :: ms, g => (S.enc lam pk m).exp fun ct => encListExp S lam pk ms fun cts => g (ct :: cts)

open Classical in
/-- **`Pr[SDE-CORR_{SDE, A, Samp}(1^λ) = 1]`** (Definition 22, p. 34), for adversaries whose
choice `(N, mode)` satisfies `allowed` (others lose). `A` outputs `1^N` (component `0`), the mode
(component `1`: bit `0` = IND, bit `1` = IDEN) and the messages (component `2`, a tuple): in IND
mode `4N` messages `(m_{B,i,0}, m_{B,i,1}, m_{C,i,0}, m_{C,i,1})_{i ∈ [N]}`, in IDEN mode `2N`
messages `(m_{i,0}, m_{i,1})_{i ∈ [N]}`. IND: `(b_B, b_C) ← Samp(pk, IND)`, every
`ct_{X,i} ← Enc(pk, m_{X,i,b_X})` independently. IDEN: `b ← Samp(pk, IDEN)`, `b_B = b_C = b`, one
`ct_i ← Enc(pk, m_{i,b})` per `i`, given to both. Each `X` receives the list `ct_X`; win iff
`b̃_B = b_B` and `b̃_C = b_C`. -/
def corrWin (S : SDEScheme) (allowed : ℕ → Bool → Prop) (Samp A B C : QAlg G) (lam : ℕ) : ℝ :=
  sdeSplit S A lam fun pk y σ =>
    let N := (comp y 0).length
    let ms := (untuple (comp y 2)).getD []
    if comp y 0 = List.replicate N true ∧ 1 ≤ N ∧ (∀ m ∈ ms, S.IsMsg lam m) then
      if comp y 1 = bstr false ∧ allowed N false ∧ ms.length = 4 * N then
        (Samp.outDist noO (tup [unary lam, pk, bstr false])).exp fun bb =>
          let bB := bb.getD 0 false
          let bC := bb.getD 1 false
          encListExp S lam pk (List.ofFn fun i : Fin N => ms.getD (4 * i.val + if bB then 1 else 0) [])
            fun ctB => encListExp S lam pk
              (List.ofFn fun i : Fin N => ms.getD (4 * i.val + 2 + if bC then 1 else 0) [])
              fun ctC => jointAcc σ (rpovm B lam y (tup ctB) (bstr bB))
                (rpovm C lam y (tup ctC) (bstr bC))
      else if comp y 1 = bstr true ∧ allowed N true ∧ ms.length = 2 * N then
        (Samp.outDist noO (tup [unary lam, pk, bstr true])).exp fun bs =>
          let b := bs.getD 0 false
          encListExp S lam pk (List.ofFn fun i : Fin N => ms.getD (2 * i.val + if b then 1 else 0) [])
            fun ct => jointAcc σ (rpovm B lam y (tup ct) (bstr b)) (rpovm C lam y (tup ct) (bstr b))
      else 0
    else 0

/-- **SDE-CORR security** (Definition 22) restricted to adversaries whose `(N, mode)` satisfies
`allowed`: for every admissible sampler and every QPT `(A, B, C)`, `Pr ≤ 1/2 + negl(λ)`.
`allowed := fun _ _ => True` is SDE-CORR security; `fun N _ => N = 1` is single-ciphertext
SDE-CORR security (p. 34); `fun _ mode => mode = false` is SDE-CORR|IND (Theorem 15). -/
def CorrSecure (G : GateSet) (S : SDEScheme) (allowed : ℕ → Bool → Prop) : Prop :=
  ∀ Samp : QAlg G, AdmissibleSampler S Samp →
    ∀ A B C : QAlg G, NegBound (corrWin S allowed Samp A B C) fun _ => 1 / 2

/-- **SDE-CORR security** (Definition 22). -/
def SDECorrSecure (G : GateSet) (S : SDEScheme) : Prop := CorrSecure G S fun _ _ => True

/-! ### Separable attacks (p. 45) and the test of Remark 1 (p. 42) -/

/-- A bipartite (subnormalized) operator is separable: a finite sum of tensor products of
positive semidefinite operators (a mixture of product states, up to normalization). -/
def IsSep (σ : BiSt) : Prop :=
  ∃ (k : ℕ) (R : Fin k → Matrix (Bits σ.n1) (Bits σ.n1) ℂ) (T : Fin k → Matrix (Bits σ.n2) (Bits σ.n2) ℂ),
    (∀ z, (R z).PosSemidef ∧ (T z).PosSemidef) ∧ σ.mat = ∑ z, R z ⊗ₖ T z

/-- **A separable IDEN-CPA splitter** (p. 45): conditioned on the public key and all classical
information output by `A` before the challenge, the joint state sent to `B` and `C` is a mixture of
product states. -/
def SeparableSplitter (S : SDEScheme) (A : QAlg G) : Prop :=
  ∀ lam, ∀ pk ∈ (S.gen lam).support,
    A.allSplit noO (tup [unary lam, pk]) ⟨S.skLen lam, (S.gen lam) pk⟩ fun _ σ => IsSep σ

/-- IDEN-CPA security against separable attacks (Lemma 7, p. 45). -/
def IdenCpaSepSecure (G : GateSet) (S : SDEScheme) : Prop :=
  ∀ A B C : QAlg G, SeparableSplitter S A → NegBound (idenCpaWin S A B C) fun _ => 1 / 2

/-- A decryptor always outputs a bit: on every input and register, its outputs `0` and `1` have
total probability one. -/
def AlwaysBit (D : QAlg G) : Prop :=
  ∀ x n, D.povm noO x n (· = bstr false) + D.povm noO x n (· = bstr true) = 1

open Classical in
/-- **The acceptance probability of the test `T_γ = 1[|H_B| ≥ γ] ⊗ 1[|H_C| ≥ γ]`** of Remark 1
(p. 42), `H_X := P_X − I/2` with `P_X` the CPA acceptance operator of `X`'s decryptor. -/
def tgammaWin (S : SDEScheme) (A B C : QAlg G) (γ : ℕ → ℝ) (lam : ℕ) : ℝ :=
  sdeSplit S A lam fun pk y σ =>
    if ∀ j < 4, S.IsMsg lam (comp y j) then
      jointAcc σ
        (fun n => specProj (cpaOp S B lam pk y (comp y 0) (comp y 1) n - (1 / 2 : ℂ) • 1)
          fun x => γ lam ≤ |x|)
        (fun n => specProj (cpaOp S C lam pk y (comp y 2) (comp y 3) n - (1 / 2 : ℂ) • 1)
          fun x => γ lam ≤ |x|)
    else 0

end DecCosetMoE


