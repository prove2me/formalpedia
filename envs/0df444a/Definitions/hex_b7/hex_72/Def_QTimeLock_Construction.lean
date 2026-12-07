-- Prove2me | Definitions.hex_b7.hex_72.Def_QTimeLock_Construction
-- name    : QTimeLock_Construction
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:55.2451+00:00
-- url     : https://prove2.me/theorems/b7727fe4-36c7-5003-902b-5761e8643487
-- title:
--   Construction 3.1: PGen, PSolve, the solver's Grover iterations, correctness and security experiments
-- statement:
--   **Construction 3.1** with security parameter $\lambda$, delay $T$, $k=k(T)$, $n=\lambda k$ and an encoder $C_{\lambda,k}$ of a $[\lambda k,k,\lambda]$-code. The oracles are $H_1,\dots,H_\lambda$ on $\{0,1\}^k\times\{0,1\}^n$ with $\lambda$-bit outputs and $F$ on $(\{0,1\}^k\times\{0,1\}^n)^\lambda$ with one output bit.
--
--   **PGen$^H(1^\lambda,T,s)$.** Sample independent uniform $a_i\in\{0,1\}^k$, $x_i\in\{0,1\}^n$, let $|\psi_i\rangle=U_{C(a_i)}|x_i\rangle$, $z_i=H_i(a_i,x_i)$, $c=s\oplus F(a_1,x_1,\dots,a_\lambda,x_\lambda)$, and output
--   $$|Z\rangle=\bigotimes_{i\in[\lambda]}|z_i\rangle_{Z_i}|\psi_i\rangle_{B_i}\otimes|c\rangle_C .$$
--   As a density operator, the output is the average of $|Z\rangle\langle Z|$ over the samples.
--
--   **PSolve$^H(1^\lambda,T,\cdot)$.** Read $(z_1,\dots,z_\lambda,c)$. Each search register $A_i$ (labels $\{\bot\}\cup\{0,1\}^k$) starts in $|\mathrm{Init}\rangle$ of Equation (4) with $\theta=\pi/(4g+2)$, $g=\lceil T/2\rceil-1$. Let $\Pi_{i,a,z_i}=\sum_{x:H_i(a,x)=z_i}|x\rangle\langle x|$ and
--   $$R_{i,z_i}=|\bot\rangle\langle\bot|\otimes I+\sum_a|a\rangle\langle a|\otimes U_{C(a)}(I-2\Pi_{i,a,z_i})U_{C(a)}^\dagger .$$
--   Apply $G_i=(R_{\mathrm{Init}}\otimes I)R_{i,z_i}$ $g$ times to every $A_iB_i$. Measure $A_i\to a'_i$ (abort on $\bot$), apply $U_{C(a'_i)}^\dagger$ and measure $B_i\to x'_i$, then output $s'=c\oplus F(a'_1,x'_1,\dots,a'_\lambda,x'_\lambda)$.
--
--   The module also defines the ideal iteration $\tilde G_i=(R_{\mathrm{Init}}R_i)\otimes I$ with $R_i=I-2|a_i\rangle\langle a_i|$, and $|\Phi_i\rangle=|\mathrm{Init}\rangle|\psi_i\rangle$ (proof of Lemma 4.1).
--
--   It defines the correctness probability $\Pr[s'=s]$ of Definition 2.2 and the security game of Definition 2.3: uniform $s$, one puzzle, adversary output $s'$. Both are averaged over the random oracles, the samples and all measurements.
--
--   Finally, it defines exact circuit implementations of PGen and PSolve. For PSolve, the output is read from a flag wire ($1$ = abort $\bot$) and a value wire.
--
--   **Formalization Note** The oracles are typed on the finite domains the construction uses. The solver's probability of $\bot$ is $1$ minus its probabilities of the outputs $0$ and $1$.
-- source:
--   Ananth, Lin, Quantum Time-Lock Puzzles in the Quantum Random Oracle Model, arXiv:2609.38894v1, pp. 9–14, Definitions 2.2, 2.3, Construction 3.1, Equations (4), (5), proof of Lemma 4.1

import Mathlib
import Definitions.hex_f8.hex_20.Def_QTimeLock_Circuit
import Definitions.hex_0d.hex_c8.Def_QTimeLock_Grover

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace QTimeLock

/-! # Construction 3.1 (Ananth–Lin, arXiv:2609.38894v1, pp. 11–12)

Parameters: security parameter `λ` (`lam`), message length `k = k(T)`, token length `n = λk`, an
encoder `enc : 𝔽₂ᵏ → 𝔽₂ⁿ` of the code `C_{λ,k}`. Oracles: `H_i : {0,1}^k × {0,1}^n → {0,1}^λ`
(`i ∈ [λ]`) and `F : ({0,1}^k × {0,1}^n)^λ → {0,1}`. The source types them on `{0,1}*`; only these
inputs are ever used by the construction, and queries elsewhere return independent uniform values
that an adversary can sample itself. -/

/-- Input index types of the construction's oracles: `none` is `F`, on `λ` pairs `(aᵢ, xᵢ)`;
`some i` is `H_i`, on one pair `(a, x)` (bits `Fin k ⊕ Fin n`). -/
def cIn (lam k : ℕ) : Option (Fin lam) → Type
  | none => Fin lam × (Fin k ⊕ Fin (lam * k))
  | some _ => Fin k ⊕ Fin (lam * k)

/-- Output index types: `F` outputs one bit, `H_i` outputs `λ` bits. -/
def cOut (lam : ℕ) : Option (Fin lam) → Type
  | none => Unit
  | some _ => Fin lam

instance cIn.fintype (lam k : ℕ) : ∀ o, Fintype (cIn lam k o)
  | none => inferInstanceAs (Fintype (Fin lam × (Fin k ⊕ Fin (lam * k))))
  | some _ => inferInstanceAs (Fintype (Fin k ⊕ Fin (lam * k)))

instance cIn.decEq (lam k : ℕ) : ∀ o, DecidableEq (cIn lam k o)
  | none => inferInstanceAs (DecidableEq (Fin lam × (Fin k ⊕ Fin (lam * k))))
  | some _ => inferInstanceAs (DecidableEq (Fin k ⊕ Fin (lam * k)))

instance cOut.fintype (lam : ℕ) : ∀ o, Fintype (cOut lam o)
  | none => inferInstanceAs (Fintype Unit)
  | some _ => inferInstanceAs (Fintype (Fin lam))

instance cOut.decEq (lam : ℕ) : ∀ o, DecidableEq (cOut lam o)
  | none => inferInstanceAs (DecidableEq Unit)
  | some _ => inferInstanceAs (DecidableEq (Fin lam))

/-- The oracles of Construction 3.1: `H_1, …, H_λ` and `F` (p. 11). -/
def constrSpec (lam k : ℕ) : OracleSpec where
  O := Option (Fin lam)
  In := cIn lam k
  Out := cOut lam

/-- `H_i(a, x) ∈ {0,1}^λ`. -/
def Hcall {lam k : ℕ} (H : OracleFn (constrSpec lam k)) (i : Fin lam) (a : Fin k → ZMod 2)
    (x : Fin (lam * k) → ZMod 2) : Fin lam → ZMod 2 :=
  H (some i) (Sum.elim a x)

/-- `F(a₁, x₁, …, a_λ, x_λ) ∈ {0,1}`. -/
def Fcall {lam k : ℕ} (H : OracleFn (constrSpec lam k)) (a : Fin lam → Fin k → ZMod 2)
    (x : Fin lam → Fin (lam * k) → ZMod 2) : ZMod 2 :=
  H none (fun p => Sum.elim (a p.1) (x p.1) p.2) ()

/-! ## PGen (p. 11) -/

/-- The wires of a puzzle `|Z⟩ = ⊗_{i∈[λ]} |zᵢ⟩_{Zᵢ}|ψᵢ⟩_{Bᵢ} ⊗ |c⟩_C`: `inl (i, inl j)` is bit `j` of
the tag register `Zᵢ` (`λ` bits), `inl (i, inr l)` is qubit `l` of the token register `Bᵢ` (`n` qubits),
`inr ()` is the masked-bit register `C`. -/
abbrev PzWire (lam n : ℕ) := (Fin lam × (Fin lam ⊕ Fin n)) ⊕ Unit

/-- The tag `zᵢ` read off a basis state of the puzzle register. -/
def pzTag {lam n : ℕ} (ζ : Qb (PzWire lam n)) (i : Fin lam) : Fin lam → ZMod 2 :=
  fun j => ζ (Sum.inl (i, Sum.inl j))

/-- The token-register content of `Bᵢ` in a basis state of the puzzle register. -/
def pzTok {lam n : ℕ} (ζ : Qb (PzWire lam n)) (i : Fin lam) : Fin n → ZMod 2 :=
  fun l => ζ (Sum.inl (i, Sum.inr l))

/-- The masked bit `c` in a basis state of the puzzle register. -/
def pzC {lam n : ℕ} (ζ : Qb (PzWire lam n)) : ZMod 2 := ζ (Sum.inr ())

/-- The basis state of the puzzle register with tags `z`, token contents `β` and masked bit `c`. -/
def pzAssemble {lam n : ℕ} (z : Fin lam → Fin lam → ZMod 2) (β : Fin lam → Fin n → ZMod 2)
    (c : ZMod 2) : Qb (PzWire lam n) :=
  Sum.elim (fun p => Sum.elim (z p.1) (β p.1) p.2) (fun _ => c)

/-- The token `|ψ⟩ := U_{C(a)}|x⟩` (step 3, p. 11). -/
def token {lam k : ℕ} (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (a : Fin k → ZMod 2) (x : Fin (lam * k) → ZMod 2) : Qb (Fin (lam * k)) → ℂ :=
  hadU (enc a) *ᵥ ket x

/-- The puzzle `|Z⟩` produced by PGen for the sampled `aᵢ, xᵢ`, oracle `H` and solution bit `s`
(steps 3–5, p. 11): tags `zᵢ = H_i(aᵢ, xᵢ)`, tokens `U_{C(aᵢ)}|xᵢ⟩`, masked bit
`c = s ⊕ F(a₁, x₁, …, a_λ, x_λ)`. -/
def puzzleVec {lam k : ℕ} (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (H : OracleFn (constrSpec lam k)) (s : ZMod 2) (a : Fin lam → Fin k → ZMod 2)
    (x : Fin lam → Fin (lam * k) → ZMod 2) : Qb (PzWire lam (lam * k)) → ℂ :=
  fun ζ => (∏ i, (if pzTag ζ i = Hcall H i (a i) (x i) then 1 else 0) * token enc (a i) (x i) (pzTok ζ i)) *
    (if pzC ζ = s + Fcall H a x then 1 else 0)

/-- The output of `PGen^H(1^λ, T, s)` as a density operator: the average of `|Z⟩⟨Z|` over the
independent uniform samples `aᵢ ← {0,1}^k`, `xᵢ ← {0,1}^n` (step 2, p. 11). -/
def puzzleState {lam k : ℕ} (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (H : OracleFn (constrSpec lam k)) (s : ZMod 2) :
    Matrix (Qb (PzWire lam (lam * k))) (Qb (PzWire lam (lam * k))) ℂ :=
  ((Fintype.card ((Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2)) : ℂ)⁻¹) •
    ∑ ax : (Fin lam → Fin k → ZMod 2) × (Fin lam → Fin (lam * k) → ZMod 2),
      outer (puzzleVec enc H s ax.1 ax.2) (puzzleVec enc H s ax.1 ax.2)

/-! ## PSolve (p. 12) -/

/-- Basis labels `{⊥} ∪ {0,1}^k` of a search register `Aᵢ` (`none` is `⊥`). -/
abbrev SL (k : ℕ) := Option (Fin k → ZMod 2)

/-- `|Init⟩ := √(1 − 2^k sin²θ)|⊥⟩ + sin θ ∑_{a∈{0,1}^k}|a⟩` (Equation (4), p. 12): the Section 2.4
state on `{⊥} ∪ {0,1}^k`, with `N = |{0,1}^k| = 2^k`. -/
def initVec (k : ℕ) (θ : ℝ) : SL k → ℂ := initState (Fin k → ZMod 2) θ

/-- `R_Init := 2|Init⟩⟨Init| − I` on a search register. -/
def RInit (k : ℕ) (θ : ℝ) : Matrix (SL k) (SL k) ℂ := reflAbout (initVec k θ)

/-- `Π_{i,a,zᵢ} := ∑_{x : H_i(a,x) = zᵢ} |x⟩⟨x|` on the token register `Bᵢ` (step 3, p. 12). -/
def tagProj {lam k : ℕ} (H : OracleFn (constrSpec lam k)) (i : Fin lam) (z : Fin lam → ZMod 2)
    (a : Fin k → ZMod 2) : Matrix (Qb (Fin (lam * k))) (Qb (Fin (lam * k))) ℂ :=
  Matrix.diagonal fun x => if Hcall H i a x = z then 1 else 0

/-- `R_{i,zᵢ} := |⊥⟩⟨⊥| ⊗ I + ∑_a |a⟩⟨a| ⊗ U_{C(a)}(I − 2Π_{i,a,zᵢ})U_{C(a)}^†` on `AᵢBᵢ`
(Equation (5), p. 12). -/
def Ractual {lam k : ℕ} (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (H : OracleFn (constrSpec lam k)) (i : Fin lam) (z : Fin lam → ZMod 2) :
    Matrix (SL k × Qb (Fin (lam * k))) (SL k × Qb (Fin (lam * k))) ℂ :=
  Matrix.of fun αy αx =>
    if αy.1 = αx.1 then
      (match αx.1 with
        | none => (1 : Matrix (Qb (Fin (lam * k))) (Qb (Fin (lam * k))) ℂ) αy.2 αx.2
        | some a => (hadU (enc a) * (1 - (2 : ℂ) • tagProj H i z a) * (hadU (enc a))ᴴ) αy.2 αx.2)
    else 0

/-- The solver's (actual) Grover iteration `Gᵢ := (R_Init ⊗ I_{Bᵢ}) R_{i,zᵢ}` (p. 14). -/
def Gactual {lam k : ℕ} (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (θ : ℝ) (H : OracleFn (constrSpec lam k)) (i : Fin lam) (z : Fin lam → ZMod 2) :
    Matrix (SL k × Qb (Fin (lam * k))) (SL k × Qb (Fin (lam * k))) ℂ :=
  (RInit k θ ⊗ₖ (1 : Matrix (Qb (Fin (lam * k))) (Qb (Fin (lam * k))) ℂ)) * Ractual enc H i z

/-- The ideal reflection `Rᵢ := I − 2|aᵢ⟩⟨aᵢ|` on `Aᵢ` (proof of Lemma 4.1, p. 13). -/
def Rmark (k : ℕ) (a : Fin k → ZMod 2) : Matrix (SL k) (SL k) ℂ := markRefl (some a)

/-- The ideal Grover iteration `G̃ᵢ := (R_Init Rᵢ) ⊗ I_{Bᵢ}` (p. 13). -/
def Gideal (k n : ℕ) (θ : ℝ) (a : Fin k → ZMod 2) :
    Matrix (SL k × Qb (Fin n)) (SL k × Qb (Fin n)) ℂ :=
  (RInit k θ * Rmark k a) ⊗ₖ (1 : Matrix (Qb (Fin n)) (Qb (Fin n)) ℂ)

/-- `|Φᵢ⟩ := |Init⟩_{Aᵢ} ⊗ |ψᵢ⟩_{Bᵢ}` (p. 13). -/
def PhiVec {n k : ℕ} (θ : ℝ) (ψ : Qb (Fin n) → ℂ) : SL k × Qb (Fin n) → ℂ :=
  fun αy => initVec k θ αy.1 * ψ αy.2

/-- The joint register of all search and token registers `A₁B₁ ⋯ A_λB_λ`. -/
abbrev SolveReg (lam k : ℕ) := Fin lam → SL k × Qb (Fin (lam * k))

/-- After reading tags `z` and masked bit `c` from the input `ρ`: the (unnormalized) state
`|Init⟩⟨Init|^{⊗λ} ⊗ ρ_{z,c}` of the search and token registers, where `ρ_{z,c}` is the block of `ρ`
with tag registers `z` and masked bit `c` (step 1–2, p. 12). -/
def solveStart {lam k : ℕ} (θ : ℝ)
    (ρ : Matrix (Qb (PzWire lam (lam * k))) (Qb (PzWire lam (lam * k))) ℂ)
    (z : Fin lam → Fin lam → ZMod 2) (c : ZMod 2) : Matrix (SolveReg lam k) (SolveReg lam k) ℂ :=
  Matrix.of fun j j' => (∏ i, initVec k θ (j i).1 * star (initVec k θ (j' i).1)) *
    ρ (pzAssemble z (fun i => (j i).2) c) (pzAssemble z (fun i => (j' i).2) c)

/-- The search unitary of step 4: `⊗ᵢ Gᵢ^g` (all `i` in parallel, `g` iterations each). -/
def solveSearch {lam k : ℕ} (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (T : ℕ) (H : OracleFn (constrSpec lam k)) (z : Fin lam → Fin lam → ZMod 2) :
    Matrix (SolveReg lam k) (SolveReg lam k) ℂ :=
  piKron fun i => Gactual enc (thetaOf T) H i (z i) ^ gOf T

/-- The vector `⊗ᵢ |a'ᵢ⟩_{Aᵢ} ⊗ U_{C(a'ᵢ)}|x'ᵢ⟩_{Bᵢ}`: measuring each `Aᵢ` with outcome `a'ᵢ`, then
applying `U_{C(a'ᵢ)}^†` to `Bᵢ` and measuring `x'ᵢ` (step 5, p. 12) is the projection onto it. -/
def solveOutVec {lam k : ℕ} (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (a : Fin lam → Fin k → ZMod 2) (x : Fin lam → Fin (lam * k) → ZMod 2) :
    SolveReg lam k → ℂ :=
  fun j => ∏ i, (if (j i).1 = some (a i) then 1 else 0) * token enc (a i) (x i) (j i).2

/-- `Pr[PSolve^H(1^λ, T, ρ) = b]` for `b ∈ {0,1}` (steps 1–6, p. 12): read `(z, c)`, run the search,
obtain `(a'ᵢ, x'ᵢ)` for all `i` (an outcome `⊥` aborts and is not counted here), and output
`c ⊕ F(a'₁, x'₁, …, a'_λ, x'_λ)`. The probability of `⊥` is `1` minus the two values. -/
def psolveProb {lam k : ℕ} (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (T : ℕ) (H : OracleFn (constrSpec lam k))
    (ρ : Matrix (Qb (PzWire lam (lam * k))) (Qb (PzWire lam (lam * k))) ℂ) (b : ZMod 2) : ℝ :=
  ∑ z : Fin lam → Fin lam → ZMod 2, ∑ c : ZMod 2, ∑ a : Fin lam → Fin k → ZMod 2,
    ∑ x : Fin lam → Fin (lam * k) → ZMod 2,
      if c + Fcall H a x = b then
        (braket (solveOutVec enc a x)
          ((solveSearch enc T H z * solveStart (thetaOf T) ρ z c * (solveSearch enc T H z)ᴴ) *ᵥ
            solveOutVec enc a x)).re
      else 0

/-! ## The correctness and security experiments (Definitions 2.2, 2.3, p. 9) -/

/-- `Pr[s' = s : |Z⟩ ← PGen^H(1^λ, T, s), s' ← PSolve^H(1^λ, T, |Z⟩)]`, over the random oracles,
the generator's samples and all measurements (Definition 2.2). -/
def corrProb {lam k : ℕ} (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (T : ℕ) (s : ZMod 2) : ℝ :=
  oracleAvg (constrSpec lam k) fun H => psolveProb enc T H (puzzleState enc H s) s

/-- `Pr[s' = s : s ← {0,1}, |Z⟩ ← PGen^H(1^λ, T, s), s' ← A^H(1^λ, T, |Z⟩)]` for an oracle
adversary `A` with `r` query rounds that receives one copy of the puzzle (Definition 2.3). -/
def secProb {lam k r : ℕ} (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (A : QAdv (constrSpec lam k) (Qb (PzWire lam (lam * k))) (ZMod 2) r) : ℝ :=
  avg fun s : ZMod 2 => oracleAvg (constrSpec lam k) fun H => A.outProb H (puzzleState enc H s) s

/-! ## Circuit implementations (Definition 2.4, Lemma 3.2) -/

/-- The circuit `C` on the puzzle wires plus `a` ancillas implements `PGen^H(1^λ, T, s)` exactly: run
on `|0⋯0⟩` with any oracle `H` and with the ancillas traced out, it outputs `puzzleState`. -/
def ImplementsPGen {lam k : ℕ} (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (s : ZMod 2) {a : ℕ} (C : Circuit (constrSpec lam k) (PzWire lam (lam * k) ⊕ Fin a)) : Prop :=
  ∀ H : OracleFn (constrSpec lam k),
    traceAncillas (circOut H C (outer (ket 0) (ket 0))) = puzzleState enc H s

/-- The probability that the circuit `C`, run on the input `ρ` (ancillas `|0⟩`), and measured on the
ancilla wires `flag` and `val`, gives `flag = 0` (no abort) and `val = b`. -/
def circBitProb {lam k a : ℕ} (H : OracleFn (constrSpec lam k))
    (C : Circuit (constrSpec lam k) (PzWire lam (lam * k) ⊕ Fin a))
    (ρ : Matrix (Qb (PzWire lam (lam * k))) (Qb (PzWire lam (lam * k))) ℂ) (flag val : Fin a)
    (b : ZMod 2) : ℝ :=
  ∑ y : Qb (PzWire lam (lam * k) ⊕ Fin a),
    if y (Sum.inr flag) = 0 ∧ y (Sum.inr val) = b then (circOut H C ρ y y).re else 0

/-- The circuit `C` with output wires `flag ≠ val` implements `PSolve^H(1^λ, T, ·)` exactly: on every
input state and for every oracle, the output `s' = b ∈ {0,1}` (flag `0`, value `b`) has the
probability `psolveProb`; flag `1` is the abort `⊥`. -/
def ImplementsPSolve {lam k a : ℕ} (enc : (Fin k → ZMod 2) →ₗ[ZMod 2] (Fin (lam * k) → ZMod 2))
    (T : ℕ) (C : Circuit (constrSpec lam k) (PzWire lam (lam * k) ⊕ Fin a)) (flag val : Fin a) :
    Prop :=
  flag ≠ val ∧ ∀ (H : OracleFn (constrSpec lam k))
    (ρ : Matrix (Qb (PzWire lam (lam * k))) (Qb (PzWire lam (lam * k))) ℂ), IsDensity ρ →
      ∀ b : ZMod 2, circBitProb H C ρ flag val b = psolveProb enc T H ρ b

end QTimeLock


