-- Prove2me | Definitions.hex_99.hex_f7.Def_ModularQMA_Primitives
-- name    : ModularQMA_Primitives
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:26.769836+00:00
-- url     : https://prove2.me/theorems/99f79d7e-6b76-5e91-9535-bb8645511d37
-- title:
--   Hash functions (Definitions 7, 8), commitments (Remark 10), OWFs, LWE, state-preserving AoKs (Definition 11), OSP (Definition 12), VSP (Definition 13), BB84 and claw-state families
-- statement:
--   A keyed hash family $h_k:\{0,1\}^{\ell(\lambda)}\to\{0,1\}^\lambda$; collision resistance (Definition 7); collapsing (Definition 8: the challenger checks $h(X)=y$ for the adversary's classical $y$, aborts otherwise, measures $X$ iff $b=1$, returns $X$); "assuming collapsing hash functions" and "succinct collision-resistant commitments" ask for an efficient compressing family. Succinct commitments $\mathrm{Com}_k:\{0,1\}^*\to\{0,1\}^\lambda$ (Remark 10) and deterministic collision-resistant commitment functions (Definition 19), and the concatenation $\mathrm{Com}(m_1)\|\dots\|\mathrm{Com}(m_i)$ (§5.4, footnote 5). Quantum-secure one-way functions. Decisional LWE with Gaussian error in the regime of quantum FHE. Two-stage simulators. OSP (Definition 12): PPT sender $S(1^\lambda,b)$, QPT receiver, correctness $\mathbb E\|\Pi_b|s\rangle|\psi\rangle\|^2=1-\mathrm{negl}$, security against QPT receivers. VSP for a state family (Definition 13): correctness in trace distance to $\frac1K\sum_i|i\rangle\langle i|\otimes|\psi_i\rangle\langle\psi_i|$, simulation security with advice $\rho_{A,E}$. The BB84 family $H^\theta|x\rangle$ and the claw family $(|0,x_0\rangle+|1,x_1\rangle)/\sqrt2$. State-preserving succinct AoKs for NP (Definition 11): for every relation decidable in time $T$, communication $\le p(\lambda+\log T)$, verifier time $\le p(\lambda+\log T)+n(\log n+2)^c$, a black-box extractor $\mathrm{Ext}(x,\varepsilon)$ of size $\mathrm{poly}(n,\lambda,1/\varepsilon)$ whose transcript and residual state are $\varepsilon+\mathrm{negl}$-indistinguishable from the real run and whose witness is valid on accepting transcripts except with probability $\varepsilon+\mathrm{negl}$.
--
--   **Formalization Note** Simulation bounds "$\le\varepsilon$" are read as $\le\varepsilon(\lambda)+\mathrm{negl}(\lambda)$. In VSP's ideal game the aborting simulator receives $|0\rangle$ ("$|\psi_i\rangle=0$" read as an empty input). Definition 11 additionally requires completeness (an argument is complete; as printed a rejecting verifier would satisfy it). The AoK transcript is the verifier's view (its coins and the replies), which determines its messages; "accepting" means the verifier accepts on it. Black-box extraction: the extractor acts on the prover's register only through calls to the prover's moves and their inverses; its size may grow with the prover's message register.
-- source:
--   Bartusek, Liu, Malavolta, A Modular Approach to Succinct Arguments for QMA, arXiv:2606.10408v1, §3.3–§3.5, pp. 10–13; §4, p. 13; §5.1, p. 19; §7, p. 52

import Mathlib
import Definitions.hex_95.hex_5e.Def_ModularQMA_Interaction

set_option autoImplicit false

/-!
# Cryptographic primitives: hash functions, commitments, OWFs, LWE, state-preserving AoKs, OSP, VSP

Bartusek–Liu–Malavolta, arXiv:2606.10408v1, §3.3 (pp. 10–11, Definitions 7, 8, Remark 10),
§3.4 (pp. 11–12, Definition 11), §3.5 (pp. 12–13, Definitions 12, 13), §4 (p. 13, the BB84 and
claw-state families), §5.5 (p. 35, one-way functions), §7 (p. 52, LWE).

Every security notion quantifies over non-uniform QPT adversaries with quantum advice, and the
negligible function depends on the adversary and distinguisher (Definition 4). A bound "`≤ ε`"
with `ε = 1/poly(λ)` in a simulation game is read asymptotically as `≤ ε(λ) + negl(λ)`.
-/

noncomputable section

namespace ModularQMA

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str encNat PolyTimeComputable)

/-! ### Decoding -/

/-- Decoding of a unary number `1^n 0` at the front of a string. -/
def decNat : Str → Option (ℕ × Str)
  | [] => none
  | false :: r => some (0, r)
  | true :: r => (decNat r).map fun p => (p.1 + 1, p.2)

/-- Decoding of `encList` (with fuel). -/
def decListAux : ℕ → Str → Option (List Str)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, s@(_ :: _) =>
      match decNat s with
      | none => none
      | some (n, r) => if n ≤ r.length then (decListAux fuel (r.drop n)).map (r.take n :: ·)
          else none

/-- Decoding of `encList`. -/
def decList (s : Str) : Option (List Str) := decListAux s.length s

/-! ### Hash functions (Definitions 7, 8) and commitments (Remark 10) -/

/-- A keyed hash family `H = {H_λ}` (§3.3): `H_λ` is the distribution of `h_k` for a uniform key
`k ∈ {0,1}^{keyLen(λ)}`, with `h_k : {0,1}^{ℓ(λ)} → {0,1}^λ`. -/
structure HashFamily where
  /-- Key length. -/
  keyLen : ℕ → ℕ
  /-- Input length `ℓ(λ)`. -/
  inLen : ℕ → ℕ
  /-- The functions. -/
  h : (lam : ℕ) → Basis (keyLen lam) → Basis (inLen lam) → Basis lam

/-- `H` is efficient: polynomial key and input lengths, evaluation in polynomial time. -/
def HashFamily.Efficient (H : HashFamily) : Prop :=
  PolyBound H.keyLen ∧ PolyBound H.inLen ∧
    ∃ F : Str → Str, PolyTimeComputable F ∧
      ∀ lam k x, F (inputCode lam (toBits k ++ toBits x)) = toBits (H.h lam k x)

/-- **Definition 7** (post-quantum collision resistance): every non-uniform QPT adversary, given
`h ← H_λ`, outputs `x ≠ x'` with `h(x) = h(x')` with negligible probability. The adversary's
output is the concatenation `x ‖ x'` of two `ℓ(λ)`-bit strings. -/
def HashFamily.IsCollisionResistant (H : HashFamily) : Prop :=
  ∀ A : ℕ → QAlg, IsQPTAlg A → Negligible fun lam =>
    avg fun k : Basis (H.keyLen lam) => ∑ x : Basis (H.inLen lam), ∑ x' : Basis (H.inLen lam),
      if x ≠ x' ∧ H.h lam k x = H.h lam k x' then (A lam).prob (toBits k) (toBits x ++ toBits x')
      else 0

/-- An adversary in the collapsing experiment at one security parameter: from its advice it
receives the key in `keyW` and applies `circ1`; the wires `yW` (measured) are its classical string
`y` and the wires `xW` its register `X`; after the challenger's steps it applies `circ2` and
outputs the measured value of `out`. -/
structure CollapseAdv (inLen : ℕ) where
  /-- Qubits. -/
  n : ℕ
  /-- Advice. -/
  advice : Matrix (Basis n) (Basis n) ℂ
  /-- Key wires. -/
  keyW : List (Fin n)
  /-- First circuit. -/
  circ1 : Circ n
  /-- The classical string `y`. -/
  yW : List (Fin n)
  /-- The register `X`. -/
  xW : Fin inLen ↪ Fin n
  /-- Second circuit. -/
  circ2 : Circ n
  /-- Output wire. -/
  out : Fin n

/-- `Pr[HCollapsingExp(b, λ, A) = 1]` (Definition 8): the challenger samples `h`, measures `y`,
computes `h` in superposition on `X` and measures whether `h(X) = y` (if not, the experiment
outputs `⊥`, which is not `1`); if `b = 1` it also measures `X` in the standard basis; it returns
`X` and the adversary outputs a bit. -/
def collapseProb (H : HashFamily) (lam : ℕ) (A : CollapseAdv (H.inLen lam)) (b : Bool) : ℝ :=
  avg fun k : Basis (H.keyLen lam) =>
    let ρ1 := conjM (circuitMatrix A.circ1 * loadX A.keyW (toBits k)) A.advice
    let inX : Basis A.n → Basis (H.inLen lam) := fun z => z ∘ A.xW
    ∑ y : Basis A.yW.length,
      let yv : Basis lam := ofBits lam (toBits y)
      let ρy := conjM (outcomeProj A.yW (toBits y)) ρ1
      let ρok := conjM (Matrix.diagonal fun z => if H.h lam k (inX z) = yv then 1 else 0) ρy
      let ρb : Matrix (Basis A.n) (Basis A.n) ℂ :=
        if b then ∑ x : Basis (H.inLen lam),
            conjM (Matrix.diagonal fun z => if inX z = x then 1 else 0) ρok
        else ρok
      ((outcomeProj [A.out] [true] * conjM (circuitMatrix A.circ2) ρb).trace).re

/-- A non-uniform QPT collapsing adversary. -/
def IsQPTCollapseAdv {inLen : ℕ → ℕ} (A : (lam : ℕ) → CollapseAdv (inLen lam)) : Prop :=
  (∀ lam, IsDensity (A lam).advice) ∧
    PolyBound fun lam => (A lam).n + (A lam).circ1.length + (A lam).circ2.length

/-- **Definition 8** (collapsing). -/
def HashFamily.IsCollapsing (H : HashFamily) : Prop :=
  ∀ A : (lam : ℕ) → CollapseAdv (H.inLen lam), IsQPTCollapseAdv A →
    Negligible fun lam => |collapseProb H lam (A lam) false - collapseProb H lam (A lam) true|

/-- "Assuming collapsing hash functions": an efficient, compressing (`ℓ(λ) > λ`) collapsing
hash family exists. -/
def CollapsingHashExists : Prop :=
  ∃ H : HashFamily, H.Efficient ∧ (∀ lam, lam < H.inLen lam) ∧ H.IsCollapsing

/-- "Assuming succinct collision-resistant commitments (Section 3.3)": an efficient, compressing
(`ℓ(λ) > λ`, output `λ` bits) collision-resistant hash family exists (Remark 10). -/
def SuccinctCRExists : Prop :=
  ∃ H : HashFamily, H.Efficient ∧ (∀ lam, lam < H.inLen lam) ∧ H.IsCollisionResistant

/-- A succinct commitment for strings of any length (Remark 10, §5.4: `Com(m) = h(m)` for the
messages of the protocol): `Com_k : {0,1}^* → {0,1}^λ` for a uniform key `k`. -/
structure Commitment where
  /-- Key length. -/
  keyLen : ℕ → ℕ
  /-- The commitment function. -/
  com : (lam : ℕ) → Basis (keyLen lam) → Str → Basis lam

/-- The commitment is efficient and collision resistant (Definition 7 for strings of any
length; the adversary's output `o` is split as `x = o[0, cut)`, `x' = o[cut, …)`). -/
def Commitment.IsSuccinctCR (C : Commitment) : Prop :=
  PolyBound C.keyLen ∧
    (∃ F : Str → Str, PolyTimeComputable F ∧
      ∀ lam k x, F (inputCode lam (toBits k ++ x)) = toBits (C.com lam k x)) ∧
    ∀ (A : ℕ → QAlg), IsQPTAlg A → ∀ cut : ℕ → ℕ, Negligible fun lam =>
      avg fun k : Basis (C.keyLen lam) => ∑ o : Basis (A lam).outW.length,
        if (toBits o).take (cut lam) ≠ (toBits o).drop (cut lam) ∧
            C.com lam k ((toBits o).take (cut lam)) = C.com lam k ((toBits o).drop (cut lam))
        then (A lam).prob (toBits k) (toBits o) else 0

/-- A deterministic keyed commitment function `Com_k : {0,1}^* → {0,1}^*` for a uniform key
(Definition 19: "the commitment is deterministic"); the output length may vary. -/
structure ComFn where
  /-- Key length. -/
  keyLen : ℕ → ℕ
  /-- The function. -/
  com : (lam : ℕ) → Basis (keyLen lam) → Str → Str

/-- The commitment function of a succinct commitment. -/
def Commitment.toFn (C : Commitment) : ComFn := ⟨C.keyLen, fun lam k x => toBits (C.com lam k x)⟩

/-- The commitment function is efficient and collision resistant (Definition 7 for strings of
any length; the adversary's output `o` is split as `x = o[0, cut)`, `x' = o[cut, …)`). -/
def ComFn.IsCR (C : ComFn) : Prop :=
  PolyBound C.keyLen ∧
    (∃ F : Str → Str, PolyTimeComputable F ∧
      ∀ lam k x, F (inputCode lam (toBits k ++ x)) = C.com lam k x) ∧
    ∀ (A : ℕ → QAlg), IsQPTAlg A → ∀ cut : ℕ → ℕ, Negligible fun lam =>
      avg fun k : Basis (C.keyLen lam) => ∑ o : Basis (A lam).outW.length,
        if (toBits o).take (cut lam) ≠ (toBits o).drop (cut lam) ∧
            C.com lam k ((toBits o).take (cut lam)) = C.com lam k ((toBits o).drop (cut lam))
        then (A lam).prob (toBits k) (toBits o) else 0

/-- The concatenation of commitments (§5.4, footnote 5): for message lengths `ℓs`, the string `y`
is cut into consecutive pieces of lengths `ℓs` and `Com(y) = Com(m₁) ‖ … ‖ Com(m_i)`. -/
def Commitment.vec (C : Commitment) (ls : List ℕ) : ComFn :=
  ⟨C.keyLen, fun lam k y =>
    ((List.range ls.length).map fun j =>
      toBits (C.com lam k ((y.drop ((ls.take j).sum)).take (ls.getD j 0)))).flatten⟩

/-! ### One-way functions -/

/-- The probability that `A`, given `F(x)` for uniform `x ∈ {0,1}^λ`, outputs a preimage. -/
def invertProb (F : Str → Str) (A : QAlg) (lam : ℕ) : ℝ :=
  avg fun x : Basis lam => ∑ z : Basis A.outW.length,
    if F (toBits z) = F (toBits x) then A.prob (F (toBits x)) (toBits z) else 0

/-- "Assuming one-way functions" (§5.1, §5.5): a polynomial-time `F` that every non-uniform QPT
inverter inverts with negligible probability. -/
def OWFExists : Prop :=
  ∃ F : Str → Str, PolyTimeComputable F ∧
    ∀ A : ℕ → QAlg, IsQPTAlg A → Negligible fun lam => invertProb F (A lam) lam

/-! ### Learning with errors (Theorem 56) -/

/-- Binary code of `v mod q` (fixed width), an element of `ℤ_q`. -/
def encZq (q v : ℕ) : Str := (List.range (Nat.size q)).map fun i => (v % q).testBit i

/-- The centered representative of `x ∈ ℤ_q`, in `(−q/2, q/2]`. -/
def centered {q : ℕ} (x : Fin q) : ℝ := if 2 * x.val ≤ q then (x.val : ℝ) else (x.val : ℝ) - q

/-- The discrete Gaussian on `ℤ_q` of parameter `σ`, `D(x) ∝ exp(−π x²/σ²)` (centered
representatives). -/
def gaussZq (q : ℕ) (σ : ℝ) (x : Fin q) : ℝ :=
  Real.exp (-Real.pi * centered x ^ 2 / σ ^ 2) /
    ∑ y : Fin q, Real.exp (-Real.pi * centered y ^ 2 / σ ^ 2)

/-- The advantage of `D` in decisional LWE with dimension `n`, `m` samples, modulus `q` and
Gaussian error of parameter `σ`: `(A, As + e)` versus `(A, u)` for uniform `A ∈ ℤ_q^{m×n}`,
`s ∈ ℤ_q^n`, `u ∈ ℤ_q^m`. -/
def lweAdv (n m q : ℕ) (σ : ℝ) (D : QAlg) : ℝ :=
  let encA : (Fin m → Fin n → Fin q) → Str := fun A =>
    (List.finRange m).flatMap fun i => (List.finRange n).flatMap fun j => encZq q (A i j).val
  let encV : (Fin m → ℕ) → Str := fun v => (List.finRange m).flatMap fun i => encZq q (v i)
  |(∑ A : Fin m → Fin n → Fin q, ∑ s : Fin n → Fin q, ∑ e : Fin m → Fin q,
      ((q : ℝ) ^ (m * n + n))⁻¹ * (∏ i, gaussZq q σ (e i)) *
        D.prob (encA A ++ encV (fun i => (∑ j, (A i j).val * (s j).val) + (e i).val)) [true]) -
    ∑ A : Fin m → Fin n → Fin q, ∑ u : Fin m → Fin q,
      ((q : ℝ) ^ (m * n + m))⁻¹ * D.prob (encA A ++ encV (fun i => (u i).val)) [true]|

/-- "Assuming LWE": for dimension `n = λ`, some modulus `q(λ) ≤ 2^{λ^c}` and Gaussian parameter
`σ(λ) ≥ 2√λ` with superpolynomial modulus-to-noise ratio `q/σ` (the regime of the quantum FHE
behind [CLLW22]), decisional LWE with any polynomial number of samples is hard for non-uniform
QPT distinguishers. -/
def LWEAssumption : Prop :=
  ∃ (q : ℕ → ℕ) (σ : ℕ → ℝ), (∀ lam, 2 ≤ q lam) ∧ (∃ c : ℕ, ∀ lam, q lam ≤ 2 ^ (lam ^ c + 1)) ∧
    (∀ lam : ℕ, 2 * Real.sqrt lam ≤ σ lam) ∧
    (∀ c : ℕ, ∃ lam₀ : ℕ, ∀ lam : ℕ, lam₀ ≤ lam → (lam : ℝ) ^ c * σ lam ≤ (q lam : ℝ)) ∧
    ∀ m : Polynomial ℕ, ∀ D : ℕ → QAlg, IsQPTAlg D →
      Negligible fun lam => lweAdv lam (m.eval lam) (q lam) (σ lam) (D lam)

/-! ### Two-stage simulators -/

/-- A two-stage simulator acting on an adversary register `A` of `nA` qubits (§3.4, §3.5, §5.1):
with `w` work qubits (holding its advice) it applies `circ1` to `A` and its work qubits and
measures the wire `bW` (the bit `b`); it then receives a fresh `kin`-qubit input register (the
ideal functionality's output) and applies `circ2`; its output is the register `A`. The
environment register `E` is never touched. -/
structure Sim2 (nA kin : ℕ) where
  /-- Work qubits. -/
  w : ℕ
  /-- Advice. -/
  advice : Matrix (Basis w) (Basis w) ℂ
  /-- First stage. -/
  circ1 : Circ (nA + w)
  /-- The output bit `b`. -/
  bW : Fin (nA + w)
  /-- Second stage. -/
  circ2 : Circ (nA + w + kin)

namespace Sim2

variable {nA kin : ℕ} (S : Sim2 nA kin) (r : ℕ)

/-- Wires of the simulator inside `(A, E), work, input`. -/
def emb1 : Fin (nA + S.w) ↪ Fin (nA + r + S.w + kin) :=
  ⟨fun i => if i.val < nA then ⟨i.val, by omega⟩ else ⟨i.val + r, by omega⟩, by
    intro a b h
    simp only at h
    split_ifs at h with h1 h2 h2 <;> simp_all [Fin.ext_iff] <;> omega⟩

/-- Wires of the second stage inside `(A, E), work, input`. -/
def emb2 : Fin (nA + S.w + kin) ↪ Fin (nA + r + S.w + kin) :=
  ⟨fun i => if i.val < nA then ⟨i.val, by omega⟩ else ⟨i.val + r, by omega⟩, by
    intro a b h
    simp only at h
    split_ifs at h with h1 h2 h2 <;> simp_all [Fin.ext_iff] <;> omega⟩

/-- The output on `(A, E)` when the first stage measures `b` and the second stage receives the
`kin`-qubit state `τ`, starting from `ρ_{A,E}` (subnormalized: includes `Pr[b]`). -/
def out (ρAE : Matrix (Basis (nA + r)) (Basis (nA + r)) ℂ) (b : Bool)
    (τ : Matrix (Basis kin) (Basis kin) ℂ) : Matrix (Basis (nA + r)) (Basis (nA + r)) ℂ :=
  let N := nA + r + S.w + kin
  let ρ0 : Matrix (Basis N) (Basis N) ℂ := tensorDM (tensorDM ρAE S.advice) τ
  let U1 := circuitMatrix (S.circ1.map (Instr.mapWires (S.emb1 r)))
  let Pb := outcomeProj [S.emb1 r S.bW] [b]
  let U2 := circuitMatrix (S.circ2.map (Instr.mapWires (S.emb2 r)))
  ptraceKeep (fun i : Fin (nA + r) => (⟨i.val, by omega⟩ : Fin N)) (conjM (U2 * Pb * U1) ρ0)

/-- Size. -/
def size : ℕ := S.w + S.circ1.length + S.circ2.length

end Sim2

/-- A non-uniform QPT simulator family. -/
def IsQPTSim2 {nA kin : ℕ → ℕ} (S : (lam : ℕ) → Sim2 (nA lam) (kin lam)) : Prop :=
  (∀ lam, IsDensity (S lam).advice) ∧ PolyBound fun lam => (S lam).size

/-- A classical-quantum state with classical part in `Option (Basis k)` (`none` = `⊥`) as a
block-diagonal matrix. -/
def cqMat {k n : ℕ} (blk : Option (Basis k) → Matrix (Basis n) (Basis n) ℂ) :
    Matrix (Option (Basis k) × Basis n) (Option (Basis k) × Basis n) ℂ :=
  Matrix.of fun a b => if a.1 = b.1 then blk a.1 a.2 b.2 else 0

/-- Encoding of `i ∈ [K] ∪ {⊥}`. -/
def encIdx {k : ℕ} : Option (Basis k) → Str
  | some i => false :: toBits i
  | none => [true]

/-- Decoding of a sender's output as `i ∈ {0,1}^k ∪ {⊥}`. -/
def decIdx (k : ℕ) (o : Str) : Option (Basis k) := (decodeOut o).map (ofBits k)

/-! ### Oblivious state preparation (Definition 12) -/

/-- An OSP protocol: a sender `S(1^λ, b)` in canonical form (input `[b]`) whose output is the bit
`s`, and an honest receiver whose output qubit is the wire `outW λ`. -/
structure OSPProtocol where
  /-- The sender. -/
  S : ℕ → Str → CVer
  /-- The honest receiver. -/
  R : ℕ → Server
  /-- The receiver's output qubit. -/
  outW : (lam : ℕ) → Fin (R lam).nP

/-- `Π_{b,s} = H^b|s⟩⟨s|H^b` on one qubit. -/
def bb84Proj (b s : Bool) : Matrix (Basis 1) (Basis 1) ℂ :=
  conjM (hadPow (fun _ => b)) (basisDM (fun _ => s))

/-- **Definition 12** (OSP): the sender is PPT, the receiver QPT; correctness
`E[‖Π_b |s⟩|ψ⟩‖²] = 1 − negl(λ)` for both `b`; security: every QPT receiver's final bit has
negligible advantage in distinguishing `b = 0` from `b = 1`. -/
def OSPProtocol.IsOSP (P : OSPProtocol) : Prop :=
  CVer.IsPPT P.S ∧ IsQPTServer P.R ∧
    (∀ b : Bool, ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam,
      1 - μ lam ≤ ((exec ((P.S lam [b]).toProg) (P.R lam)).map fun br =>
        ((bb84Proj b ((br.1).headD false) *
          ptraceKeep (fun _ : Fin 1 => P.outW lam) br.2.2).trace).re).sum) ∧
    ∀ (A : ℕ → Server), IsQPTServer A → ∀ D : (lam : ℕ) → QDist (A lam).nP, IsQPTDist D →
      Negligible fun lam =>
        |(D lam).accept (stateOf (exec ((P.S lam [false]).toProg) (A lam))) -
          (D lam).accept (stateOf (exec ((P.S lam [true]).toProg) (A lam)))|

/-- "Assuming OSP". -/
def OSPExists : Prop := ∃ P : OSPProtocol, P.IsOSP

/-! ### Verifiable state preparation (Definition 13) -/

/-- A state family `{|ψ_i⟩}_{i ∈ [K]}` with `K = 2^{kIdx(λ)}`, states on `nq(λ)` qubits. -/
structure StateFamily where
  /-- Index bits. -/
  kIdx : ℕ → ℕ
  /-- Qubits. -/
  nq : ℕ → ℕ
  /-- The states. -/
  ψ : (lam : ℕ) → Basis (kIdx lam) → Ket (nq lam)

/-- A VSP protocol for a state family: a sender `S(1^λ, ε)` in canonical form (input `encNat k`,
`ε = 1/k`) whose output decodes to `i ∈ [K] ∪ {⊥}`, and an honest receiver `R(1^λ, ε)` whose
output register is the wires `outW`. -/
structure VSPProtocol (F : StateFamily) where
  /-- The sender. -/
  S : ℕ → Str → CVer
  /-- The honest receiver. -/
  R : ℕ → ℕ → Server
  /-- The receiver's output register. -/
  outW : (lam k : ℕ) → Fin (F.nq lam) → Fin (R lam k).nP

/-- The ideal VSP output `(1/K) Σ_i |i⟩⟨i| ⊗ |ψ_i⟩⟨ψ_i|`. -/
def StateFamily.idealCQ (F : StateFamily) (lam : ℕ) :
    Matrix (Option (Basis (F.kIdx lam)) × Basis (F.nq lam))
      (Option (Basis (F.kIdx lam)) × Basis (F.nq lam)) ℂ :=
  cqMat fun i => match i with
    | some i => ((2 : ℂ) ^ F.kIdx lam)⁻¹ • pureDM (F.ψ lam i)
    | none => 0

/-- The ideal VSP experiment `Exp_IDEAL[Sim, ε, ρ]`: the simulator's first stage outputs `b`; if
`b = 1`, `i ← [K]` and the second stage receives `|ψ_i⟩`; if `b = 0`, `i = ⊥` and it receives
`|0⟩`. The result is the list of `(i, state of (A, E))`. -/
def vspIdeal (F : StateFamily) (lam : ℕ) {nA r : ℕ} (S : Sim2 nA (F.nq lam))
    (ρAE : Matrix (Basis (nA + r)) (Basis (nA + r)) ℂ) :
    List (Option (Basis (F.kIdx lam)) × Matrix (Basis (nA + r)) (Basis (nA + r)) ℂ) :=
  ((allBasis (F.kIdx lam)).map fun i =>
      (some i, ((2 : ℂ) ^ F.kIdx lam)⁻¹ • S.out r ρAE true (pureDM (F.ψ lam i)))) ++
    [(none, S.out r ρAE false (zeroDM _))]

/-- **Definition 13** (VSP): the sender is PPT and the honest receiver QPT (polynomial in
`λ + 1/ε`); **correctness**: for every `ε = 1/poly(λ)` the joint output is within trace
distance `negl(λ)` of `(1/K) Σ_i |i⟩⟨i| ⊗ |ψ_i⟩⟨ψ_i|`; **security**: for every `ε = 1/poly(λ)`,
every QPT receiver `A` and every advice state `ρ_{A,E}` there is a QPT simulator such that every
QPT distinguisher distinguishes `(i, A, E)` in the real and ideal experiments with advantage at
most `ε(λ) + negl(λ)`. -/
def VSPProtocol.IsVSP {F : StateFamily} (P : VSPProtocol F) : Prop :=
  CVer.IsPPT P.S ∧
    (∃ Pl : Polynomial ℕ, ∀ lam k, (P.R lam k).size ≤ Pl.eval (lam + k) ∧
      IsDensity (P.R lam k).init) ∧
    (∀ q : Polynomial ℕ, PosPoly q → ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam,
      let k := q.eval lam
      let real := cqMat fun i =>
        ((exec ((P.S lam (encNat k)).toProg) (P.R lam k)).map fun br =>
          if decIdx (F.kIdx lam) br.1 = i then
            ptraceKeep (P.outW lam k) br.2.2 else 0).sum
      traceDist real (F.idealCQ lam) ≤ μ lam) ∧
    ∀ q : Polynomial ℕ, PosPoly q → ∀ (A : ℕ → Server), IsQPTServer A →
      ∀ (r : ℕ → ℕ), PolyBound r →
      ∀ ρ : (lam : ℕ) → Matrix (Basis ((A lam).nP + r lam)) (Basis ((A lam).nP + r lam)) ℂ,
        (∀ lam, IsDensity (ρ lam)) →
      ∃ Sim : (lam : ℕ) → Sim2 (A lam).nP (F.nq lam), IsQPTSim2 Sim ∧
        ∀ D : (lam : ℕ) → QCDist ((A lam).nP + r lam), IsQPTQCDist D →
          ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam,
            |accJoint (D lam) (fun o => encIdx (decIdx (F.kIdx lam) o))
                (exec ((P.S lam (encNat (q.eval lam))).toProg) ((A lam).withRef (r lam) (ρ lam))) -
              ((vspIdeal F lam (Sim lam) (ρ lam)).map fun p =>
                (D lam).accept (encIdx p.1) p.2).sum| ≤ invPoly q lam + μ lam

/-- VSP for the family `F` exists. -/
def VSPExists (F : StateFamily) : Prop := ∃ P : VSPProtocol F, P.IsVSP

/-- The BB84 family `{H^θ|x⟩}_{x,θ ∈ {0,1}^{n(λ)}}` (Lemma 15): index `(x, θ)`. -/
def bb84Family (n : ℕ → ℕ) : StateFamily where
  kIdx lam := n lam + n lam
  nq := n
  ψ lam i := act (hadPow (sndPart i)) (ketB (fstPart i))

/-- The claw-state family `{(|0,x₀⟩ + |1,x₁⟩)/√2}_{x₀,x₁ ∈ {0,1}^{m(λ)}}` (Theorem 14): index
`(x₀, x₁)`, states on `1 + m(λ)` qubits. -/
def clawFamily (m : ℕ → ℕ) : StateFamily where
  kIdx lam := m lam + m lam
  nq lam := 1 + m lam
  ψ lam i := (1 / Real.sqrt 2 : ℂ) •
    (ketB (Fin.append (fun _ : Fin 1 => false) (fstPart i)) +
      ketB (Fin.append (fun _ : Fin 1 => true) (sndPart i)))

/-! ### State-preserving arguments of knowledge (Definition 11) -/

/-- An instruction of an oracle extractor for provers with an `nM`-qubit message register and
`w` work qubits: a gate on the message register and the work qubits, or a call to the prover's
move `j` (or its inverse) on the message register and the prover's register. -/
inductive OInstr (nM w : ℕ)
  | gate : Instr gatesCT (nM + w) → OInstr nM w
  | call : ℕ → Bool → OInstr nM w

/-- A black-box extractor `Ext^{A}` (Definition 11): from `|0⟩` on the message register and its
work qubits, it runs `prog` with oracle access to the prover's moves and measures the transcript
wires `tauW` and the witness wires `witW`; the prover's register is never accessed otherwise. -/
structure OracleExt (nM : ℕ) where
  /-- Work qubits. -/
  w : ℕ
  /-- The program. -/
  prog : List (OInstr nM w)
  /-- Transcript wires. -/
  tauW : List (Fin (nM + w))
  /-- Witness wires. -/
  witW : List (Fin (nM + w))

namespace OracleExt

variable {nM : ℕ} (X : OracleExt nM)

/-- Size: work qubits and instructions (an oracle call counts one step). -/
def size : ℕ := X.w + X.prog.length

/-- Embedding of the extractor's wires in `(message, prover, work)`. -/
def embW (nP : ℕ) : Fin (nM + X.w) ↪ Fin (nM + nP + X.w) :=
  ⟨fun i => if i.val < nM then ⟨i.val, by omega⟩ else ⟨i.val + nP, by omega⟩, by
    intro a b h
    simp only at h
    split_ifs at h with h1 h2 h2 <;> simp_all [Fin.ext_iff] <;> omega⟩

/-- The unitary of the extractor run with prover `S` (head of `prog` first). -/
def unitary (S : Server) (h : S.nM = nM) : Matrix (Basis (nM + S.nP + X.w))
    (Basis (nM + S.nP + X.w)) ℂ :=
  let step : OInstr nM X.w → Matrix (Basis (nM + S.nP + X.w)) (Basis (nM + S.nP + X.w)) ℂ
    | .gate g => circuitMatrix [g.mapWires (X.embW S.nP)]
    | .call j inv =>
        let U : Matrix (Basis (nM + S.nP)) (Basis (nM + S.nP)) ℂ := h ▸ S.unitary j
        let V := if inv then Uᴴ else U
        Matrix.of fun y z => if sndPart y = sndPart z then V (fstPart y) (fstPart z) else 0
  (X.prog.map step).foldl (fun acc M => M * acc) 1

/-- The extractor's output: transcript `τ`, witness `w` and the prover's register. -/
def run (S : Server) (h : S.nM = nM) : List ((Str × Str) × Matrix (Basis S.nP) (Basis S.nP) ℂ) :=
  let ρ0 := tensorDM (tensorDM (zeroDM nM) S.init) (zeroDM X.w)
  let ρ1 := conjM (X.unitary S h) ρ0
  let tW := X.tauW.map (X.embW S.nP)
  let wW := X.witW.map (X.embW S.nP)
  (allBasis X.tauW.length).flatMap fun t => (allBasis X.witW.length).map fun v =>
    ((toBits t, toBits v),
      ptraceKeep (fun i : Fin S.nP => (⟨nM + i.val, by omega⟩ : Fin (nM + S.nP + X.w)))
        (conjM (outcomeProj tW (toBits t) * outcomeProj wW (toBits v)) ρ1))

end OracleExt

/-- The run of a canonical verifier that outputs its view `(s, r₁, …, r_t)` (the transcript:
its coins and the replies, which determine its messages) together with its output. -/
def CVer.loopT (C : CVer) (s : Basis C.seedLen) : ℕ → List Str → VProg (Str × Str)
  | 0, τ => .ret (encList (toBits s :: τ), C.out s τ)
  | fuel + 1, τ =>
      match C.next s τ with
      | .cl m l => .send m l fun r => C.loopT s fuel (τ ++ [r])
      | .qu k w c l => .sendQ k (ptraceSnd (conjM (circuitMatrix c) (zeroDM (k + w)))) l
          fun r => C.loopT s fuel (τ ++ [r])
      | .samp k => .samp k fun i => C.loopT s fuel (τ ++ [encNat i.val])

/-- The program outputting the transcript and the decision. -/
def CVer.toProgT (C : CVer) : VProg (Str × Str) := .coin C.seedLen fun s => C.loopT s C.rounds []

/-- `τ` is an accepting transcript of `C`: it decodes to a seed and replies on which `C`
outputs `1`. -/
def CVer.Accepting (C : CVer) (τ : Str) : Prop :=
  ∃ (s : Basis C.seedLen) (rs : List Str), decList τ = some (toBits s :: rs) ∧
    rs.length = C.rounds ∧ C.out s rs = [true]

/-- An argument for the NP relation `R`: the verifier `V(1^λ, x)` (canonical), the honest prover
`P(1^λ, x, w)` (its initial state is `|0⟩`), and the extractor `Ext(x, ε)` (`ε = 1/k`) for
provers with an `nM`-qubit message register. -/
structure AoKProtocol where
  /-- The verifier. -/
  V : ℕ → Str → CVer
  /-- The honest prover. -/
  P : ℕ → Str → Str → Server
  /-- The extractor. -/
  Ext : (lam k : ℕ) → Str → (nM : ℕ) → OracleExt nM

/-- A state-preserving AoK for NP: an argument for every relation. -/
abbrev AoKScheme := (Str → Str → Bool) → AoKProtocol

/-- `R` is decidable in time `T(|x|)` by a multi-stack machine. -/
def RelWithin (R : Str → Str → Bool) (T : ℕ → ℕ) : Prop :=
  ∃ (f : Str → Str) (Tm : Str → ℕ), ComputableWithin f Tm ∧
    ∀ x w, f (encList [x, w]) = [R x w] ∧ Tm (encList [x, w]) ≤ T x.length

open Classical in
/-- **Definition 11** (state-preserving succinct AoK for NP), with fixed polynomials `p` and an
exponent `c`, for every relation `R` decidable in time `T` (polynomial):
* succinctness: communication `≤ p(λ + log T)`, verifier time `≤ p(λ + log T) + n(log n + 2)^c`;
* completeness: the honest prover with a valid witness is accepted with probability
  `1 − negl(λ)`, uniformly over instances and witnesses of polynomial length;
* extraction: the extractor `Ext(x, ε)` has size `poly(n, λ, 1/ε)`; for every `ε = 1/poly(λ)`,
  every instance sequence of polynomial length, every QPT prover `A`, every advice `ρ_{A,E}` and
  every QPT distinguisher `D`, `|Pr[D(Exp_REAL)] − Pr[D(Exp_IDEAL)]| ≤ ε + negl`, and
  `Pr[τ accepting ∧ w not a witness] ≤ ε + negl` in the ideal experiment. -/
def AoKScheme.IsStatePreservingAoK (Sch : AoKScheme) : Prop :=
  ∃ (p : Polynomial ℕ) (c : ℕ), ∀ (R : Str → Str → Bool) (T : ℕ → ℕ), RelWithin R T →
    PolyBound T →
    let Pr := Sch R
    (∀ lam x, ((Pr.V lam x).toProg).CommWithin (p.eval (lam + Nat.log 2 (T x.length)))) ∧
    CVer.IsPPT Pr.V ∧
    CVer.RunsWithin Pr.V (fun lam x => p.eval (lam + Nat.log 2 (T x.length)) +
      x.length * (Nat.log 2 x.length + 2) ^ c) ∧
    (∃ Pl : Polynomial ℕ, ∀ lam x w, (Pr.P lam x w).size ≤ Pl.eval (lam + T x.length) ∧
      (Pr.P lam x w).init = zeroDM _) ∧
    (∀ qn : Polynomial ℕ, ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam x w, R x w = true →
      x.length + w.length ≤ qn.eval lam →
      1 - μ lam ≤ probOf (exec ((Pr.V lam x).toProg) (Pr.P lam x w)) (fun o => o == [true])) ∧
    (∃ Pe : Polynomial ℕ, ∀ lam k x nM, (Pr.Ext lam k x nM).size ≤ Pe.eval (x.length + lam + k + nM)) ∧
    ∀ q : Polynomial ℕ, PosPoly q → ∀ xs : ℕ → Str, PolyBound (fun lam => (xs lam).length) →
      ∀ (A : ℕ → Server), IsQPTServer A → ∀ (r : ℕ → ℕ), PolyBound r →
      ∀ ρ : (lam : ℕ) → Matrix (Basis ((A lam).nP + r lam)) (Basis ((A lam).nP + r lam)) ℂ,
        (∀ lam, IsDensity (ρ lam)) →
      let ideal := fun lam => (Pr.Ext lam (q.eval lam) (xs lam) (A lam).nM).run
        ((A lam).withRef (r lam) (ρ lam)) rfl
      (∀ D : (lam : ℕ) → QCDist ((A lam).nP + r lam), IsQPTQCDist D →
        ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam,
          |accJoint (D lam) (fun o => o.1)
              (exec ((Pr.V lam (xs lam)).toProgT) ((A lam).withRef (r lam) (ρ lam))) -
            ((ideal lam).map fun t => (D lam).accept t.1.1 t.2).sum| ≤ invPoly q lam + μ lam) ∧
      ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ lam,
        ((ideal lam).map fun t =>
          if (Pr.V lam (xs lam)).Accepting t.1.1 ∧ R (xs lam) t.1.2 = false then (t.2.trace).re
          else 0).sum ≤ invPoly q lam + μ lam

end ModularQMA

end


