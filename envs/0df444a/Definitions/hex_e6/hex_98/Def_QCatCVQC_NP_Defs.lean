-- Prove2me | Definitions.hex_e6.hex_98.Def_QCatCVQC_NP_Defs
-- name    : QCatCVQC_NP_Defs
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:33:45.739649+00:00
-- url     : https://prove2.me/theorems/e6984c4d-6884-5958-a5c9-ed982c5bccbc
-- title:
--   Witness-preserving arguments for NP, instruments, 3-coloring and Construction 2 (Definition 11)
-- statement:
--   **NP relations** $R(x,w)$ with polynomial witness length and polynomial-time decision; $L=\{x:\exists w,\ R(x,w)\}$.
--
--   **Definition 11.** A witness-preserving argument for $L$ (QPT prover, PPT verifier): completeness and state preservation — there are negligible $\mu_1,\mu_2$ with
--
--   $$\Pr\Big[\tfrac12\big\||\psi\rangle\langle\psi|-\rho\big\|_1\le\mu_1(\lambda)\ \wedge\ b=\mathrm{Accept}\Big]\ge1-\mu_2(\lambda)$$
--
--   for every $x\in L$ and every joint input $\sum_w\alpha_w|w\rangle_W|\phi_w\rangle_B$ over valid witnesses ($\rho$ the conditional residual state on $W,B$); computational soundness against QPT provers on $x\notin L$ of polynomial size. $(1-\mu_1)$-witness-preserving names $\mu_1$. A $\delta$-argument of knowledge has a QPT extractor with $\Pr[\mathrm{Accept}]\le\Pr[(x,w)\in R:w\leftarrow\mathsf{Ext}(P^*)]+\delta$.
--
--   **Instruments** model one repetition with its classical outcomes (for Lemma 3): sequential composition, and parallel composition via coherent copy $|w\rangle\mapsto|w\rangle^{\otimes k}$ and uncopy.
--
--   **3-coloring**: graphs encoded as $(1^v,(1^a,1^b),\dots)$, witnesses with two bits per vertex. **Construction 2**'s verifier with $k$ parallel copies: send $pp$ (recovery mode), receive $y_V$; send a random edge; receive the two colours and randomness; check that both endpoints of the challenged edge are vertices of the graph and the openings; release $td$.
--
--   **Formalization Note** The edge is the coins' value modulo $|E|$ with $\lambda+|x|$ coins (bias at most $2^{-\lambda}$).
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, pp. 28-31 (PDF 31-34), Definition 11, Lemma 3, Construction 2

import Mathlib
import Definitions.hex_7a.hex_14.Def_QCatCVQC_DMTF_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-! # Witness-preserving arguments for NP (Section 5)

Kalai, Khurana, Raizes, arXiv:2602.09282v2, Section 5: Definition 11 (pp. 28–29, PDF 31–32),
Lemma 3 (p. 29), Construction 2 (pp. 30–31, PDF 33–34). -/

variable {G : GateSet}

/-- An NP relation: a decision predicate `R(x, w)` on instances and witnesses of length
`wlen |x|`. -/
structure NPRel where
  rel : Str → Str → Bool
  wlen : ℕ → ℕ

/-- The relation is in NP: polynomial witness length, polynomial-time decidable. -/
def NPRel.IsNP (R : NPRel) : Prop :=
  PolyBounded R.wlen ∧ PolyTimeComputable fun s => [R.rel (comp s 0) (comp s 1)]

/-- The language `L = {x : ∃ w, R(x, w)}`. -/
def NPRel.lang (R : NPRel) : Set Str := {x | ∃ w : Bits (R.wlen x.length), R.rel x (strOf w) = true}

/-- The relation as a knowledge relation: the projector onto valid witnesses (a classical
extracted witness is accepted iff `R(x, w)`). -/
def NPRel.asRel (R : NPRel) : Relation where
  len _ x := R.wlen x.length
  acc _ x := Matrix.diagonal fun w => if R.rel x (strOf w) = true then 1 else 0

/-- A joint input `Σ_w α_w |w⟩_W ⊗ |φ_w⟩_B` supported on valid witnesses for `x`. -/
def ValidSupported (R : NPRel) (x : Str) {B : Type} (ψ : Bits (R.wlen x.length) × B → ℂ) : Prop :=
  ∀ p, ψ p ≠ 0 → R.rel x (strOf p.1) = true

/-- **Definition 11, completeness and state preservation** with errors `μ₁, μ₂`: for every `λ`,
every `x ∈ L` and every joint input supported on valid witnesses (encoded in the computational basis
and possibly entangled with an external register `B`),
`Pr[½‖|ψ⟩⟨ψ| − ρ‖₁ ≤ μ₁(λ) ∧ b = Accept] ≥ 1 − μ₂(λ)`, `ρ` the residual joint state on `W, B`
conditioned on the protocol randomness and measurement outcomes; the prover acts only on `W`. -/
def WPAComplete (Pc : Protocol G) (R : NPRel) (μ₁ μ₂ : ℕ → ℝ) : Prop :=
  ∀ l x, x ∈ R.lang → ∀ (B : Type) [Fintype B] [DecidableEq B]
    (ψ : Bits (R.wlen x.length) × B → ℂ), IsUnitVec ψ → ValidSupported R x ψ →
    1 - μ₂ l ≤ probEv Pc.V l x (Pc.P l x) (Pc.initJoint l x _ ψ)
      fun r rec σ => traceDist (Pc.residual l x _ σ) (proj ψ) ≤ μ₁ l ∧
        Pc.V.verdict l x r (allAns rec) = true

/-- **Definition 11, computational soundness** with soundness error `s` up to a negligible slack:
for every polynomial `ℓ` and every QPT prover there is a negligible `μ` with acceptance at most
`s(λ, x) + μ(λ)` for every `x ∉ L` of size `≤ ℓ(λ)` and every auxiliary input state. (`s = 0` is the
soundness of Definition 11.) -/
def WPASound (V : Verifier) (R : NPRel) (s : ℕ → Str → ℝ) : Prop :=
  ∀ ℓ : Polynomial ℕ, ∀ Ps : (l : ℕ) → (x : Str) → Strategy G (V.sh l x), IsQPTProver V Ps →
    ∃ μ : ℕ → ℝ, Negligible μ ∧ ∀ l x, x ∉ R.lang → x.length ≤ ℓ.eval l →
      ∀ ρ : Matrix (Bits (Ps l x).mem) (Bits (Ps l x).mem) ℂ, IsDensity ρ →
        accP V l x (Ps l x) (withUnit ρ) ≤ s l x + μ l

/-- The prover and verifier of Definition 11 are efficient: PPT verifier, uniformly generated
strict polynomial-time prover whose input region is the witness register. -/
def WPAEfficient (Pc : Protocol G) (R : NPRel) : Prop :=
  VerifierPPT Pc.V ∧ ProverUniform Pc ∧ (∀ l x, (Pc.P l x).IsStrict) ∧
    ∀ l x, Pc.inLen l x = R.wlen x.length ∧ Pc.wOff l x = 0

/-- **Definition 11**: a witness-preserving argument for the NP relation `R` with preservation
error `μ₁`, completeness/preservation failure `μ₂` (negligible) and soundness error `s` (+ negl).
"`(1 − μ₁)`-witness-preserving" names `μ₁`. -/
def IsWPA (Pc : Protocol G) (R : NPRel) (μ₁ μ₂ : ℕ → ℝ) (s : ℕ → Str → ℝ) : Prop :=
  WPAEfficient Pc R ∧ Negligible μ₂ ∧ WPAComplete Pc R μ₁ μ₂ ∧ WPASound (G := G) Pc.V R s

/-- **Definition 11, `δ`-argument of knowledge**: a QPT extractor `Ext` such that for every QPT
prover `P*` (with any initial state) and every statement `x`,
`Pr[Accept ← ⟨P*, V⟩(1^λ, x)] ≤ Pr[(x, w) ∈ R : w ← Ext(P*)] + δ(λ) + ν(λ)`, with `ν` negligible
depending on `P*` ("argument of knowledge": `δ = 0`). -/
def IsNPAoK (V : Verifier) (R : NPRel) (δ : ℕ → ℝ) : Prop :=
  ∃ E : Extractor G, IsQPTExtractor V E ∧
    ∀ Ps : (l : ℕ) → (x : Str) → Strategy G (V.sh l x), IsQPTProver V Ps →
      ∃ ν : ℕ → ℝ, Negligible ν ∧ ∀ l x,
        ∀ ρ : Matrix (Bits (Ps l x).mem) (Bits (Ps l x).mem) ℂ, IsDensity ρ →
          accP V l x (Ps l x) (withUnit ρ) ≤ pExt V E R.asRel l x (Ps l x) ρ + δ l + ν l

/-! ## Instruments (for Lemma 3) -/

/-- A quantum instrument on the register `Bits w`: for each outcome `h ∈ H` a CP map with Kraus
operators `K h j` (auxiliary registers already discarded), together with the verdict of each
outcome. -/
structure Instrument (w : ℕ) (H : Type) [Fintype H] where
  nk : ℕ
  K : H → Fin nk → Matrix (Bits w) (Bits w) ℂ
  acc : H → Bool

/-- Trace preservation `Σ_{h,j} K_{h,j}† K_{h,j} = I`. -/
def Instrument.IsTP {w : ℕ} {H : Type} [Fintype H] (I : Instrument w H) : Prop :=
  ∑ h, ∑ j, (I.K h j)ᴴ * I.K h j = 1

/-- The CP map of outcome `h`, with the identity on a reference `B`. -/
def Instrument.apply {w : ℕ} {H : Type} [Fintype H] (I : Instrument w H) (h : H) {B : Type}
    [Fintype B] [DecidableEq B] (ρ : Matrix (Bits w × B) (Bits w × B) ℂ) :
    Matrix (Bits w × B) (Bits w × B) ℂ :=
  ∑ j, (I.K h j ⊗ₖ (1 : Matrix B B ℂ)) * ρ * (I.K h j ⊗ₖ (1 : Matrix B B ℂ))ᴴ

/-- **The guarantee of Definition 11 for one repetition** (with `μ₁ = δ`, `μ₂ = β`): for every
reference `B` and every joint pure input supported on `valid ⊗ B`, the outcomes that accept and leave
the conditional joint state within trace distance `δ` have total probability `≥ 1 − β`. -/
def Instrument.Preserves {w : ℕ} {H : Type} [Fintype H] (I : Instrument w H) (valid : Bits w → Prop)
    (δ β : ℝ) : Prop :=
  ∀ (B : Type) [Fintype B] [DecidableEq B] (ψ : Bits w × B → ℂ), IsUnitVec ψ →
    (∀ p, ψ p ≠ 0 → valid p.1) →
    1 - β ≤ ∑ h, if I.acc h = true ∧
      traceDist (((I.apply h (proj ψ)).trace.re)⁻¹ • I.apply h (proj ψ)) (proj ψ) ≤ δ
      then (I.apply h (proj ψ)).trace.re else 0

/-- The sequential composition of `k` instruments on the same register: the CP map of the outcome
sequence `h = (h_0, …, h_{k−1})`, applied first to last. -/
def seqApply {w k : ℕ} {H : Type} [Fintype H] (I : Fin k → Instrument w H) (h : Fin k → H)
    {B : Type} [Fintype B] [DecidableEq B] (ρ : Matrix (Bits w × B) (Bits w × B) ℂ) :
    Matrix (Bits w × B) (Bits w × B) ℂ :=
  (List.finRange k).foldl (fun σ i => (I i).apply (h i) σ) ρ

/-- An operator on one copy `j` of `k` copies of a register, the identity on the other copies. -/
def onCopy {w k : ℕ} (j : Fin k) (M : Matrix (Bits w) (Bits w) ℂ) :
    Matrix (Fin k → Bits w) (Fin k → Bits w) ℂ :=
  Matrix.of fun y y' => if ∀ i, i ≠ j → y i = y' i then M (y j) (y' j) else 0

/-- **Parallel repetition** of `k` instruments: coherently copy the witness (`|w⟩ ↦ |w⟩^{⊗k}`), run
instrument `j` on copy `j`, then uncopy (`|w_0, …, w_{k−1}⟩ ↦ |w_0, w_1 ⊕ w_0, …⟩`) and discard copies
`1, …, k−1`; the CP map of the outcome sequence `h`, for `k ≥ 1`. -/
def parApply {w k : ℕ} {H : Type} [Fintype H] (I : Fin (k + 1) → Instrument w H)
    (h : Fin (k + 1) → H) {B : Type} [Fintype B] [DecidableEq B]
    (ρ : Matrix (Bits w × B) (Bits w × B) ℂ) : Matrix (Bits w × B) (Bits w × B) ℂ :=
  let C : Matrix (Fin (k + 1) → Bits w) (Bits w) ℂ :=
    Matrix.of fun y v => if ∀ i, y i = v then 1 else 0
  let U : Matrix (Fin (k + 1) → Bits w) (Fin (k + 1) → Bits w) ℂ :=
    Matrix.of fun y y' => if y 0 = y' 0 ∧ ∀ i, i ≠ 0 → y i = fun t => xor (y' i t) (y' 0 t) then 1 else 0
  let σ0 := (C ⊗ₖ (1 : Matrix B B ℂ)) * ρ * (C ⊗ₖ (1 : Matrix B B ℂ))ᴴ
  let σ := (List.finRange (k + 1)).foldl (fun σ i =>
    ∑ j, (onCopy i ((I i).K (h i) j) ⊗ₖ (1 : Matrix B B ℂ)) * σ *
      (onCopy i ((I i).K (h i) j) ⊗ₖ (1 : Matrix B B ℂ))ᴴ) σ0
  let σU := (U ⊗ₖ (1 : Matrix B B ℂ)) * σ * (U ⊗ₖ (1 : Matrix B B ℂ))ᴴ
  Matrix.of fun p p' => ∑ y : Fin (k + 1) → Bits w, ∑ y' : Fin (k + 1) → Bits w,
    if y 0 = p.1 ∧ y' 0 = p'.1 ∧ ∀ i, i ≠ 0 → y i = y' i then σU (y, p.2) (y', p'.2) else 0

/-! ## 3-coloring and Construction 2 -/

/-- Decoding of a graph instance `x = tup(1^v, tup(1^a,1^b), …)`: the number of vertices and the
edge list. -/
def decodeGraph (x : Str) : ℕ × List (ℕ × ℕ) :=
  (unaryVal (comp x 0), ((untup x).drop 1).map fun e => (unaryVal (comp e 0), unaryVal (comp e 1)))

/-- The colour of vertex `i` in a witness: two bits per vertex, `2·w_{2i+1} + w_{2i}` (`3` is invalid). -/
def colorOf (w : Str) (i : ℕ) : ℕ := 2 * (w.getD (2 * i + 1) false).toNat + (w.getD (2 * i) false).toNat

/-- **The 3-coloring relation** (Section 5.1, p. 30): every vertex gets a colour in `[3]` and the two
endpoints of every edge are distinct vertices of the graph with different colours; witnesses have
`2|x|` bits (two per vertex, `v ≤ |x|`). -/
def threeCol : NPRel where
  rel x w := decide ((∀ i < (decodeGraph x).1, colorOf w i ≤ 2) ∧
    ∀ e ∈ (decodeGraph x).2, e.1 < (decodeGraph x).1 ∧ e.2 < (decodeGraph x).1 ∧
      colorOf w e.1 ≠ colorOf w e.2)
  wlen n := 2 * n

/-- The number of edges `|E|` of a graph instance. -/
def numEdges (x : Str) : ℕ := (decodeGraph x).2.length

/-- Substring of length `len` at offset `off`. -/
def sub (s : Str) (off len : ℕ) : Str := (s.drop off).take len

/-- A string padded with `0` (or truncated) to length `k`. -/
def padTo (k : ℕ) (s : Str) : Str := strOf (bitsOf k s)

/-- Value of a bit string read as a binary number (least significant bit first). -/
def strVal (s : Str) : ℕ := s.foldr (fun b n => 2 * n + b.toNat) 0

/-- **The verifier of Construction 2 with `k` parallel copies** (Section 5.1, pp. 30–31; `k = 1` is
Construction 2), using the dual-mode family `F` with two-bit inputs at security parameter
`lp(λ, |x|)` and `λ + |x|` coins per edge choice. Rounds: (0) send `pp` for each copy (recovery
mode), receive `y_V`; (1) send an edge `(i, j)` per copy, chosen as the coins' value modulo `|E|`,
receive `(c_i, c_j, r_i, r_j)`; (2) send `td` if accepting, receive nothing. The verdict accepts iff in
every copy both endpoints of the challenged edge are vertices of the graph (`i, j < |V|`; the
paper's graphs `x = (V, E)` have `E ⊆ V × V`, and an encoded edge list may name other indices),
`c_i, c_j ∈ [3]`, `r_i, r_j ∈ R`, `c_i ≠ c_j`, `y_i = f_pp(c_i; r_i)` and
`y_j = f_pp(c_j; r_j)`. Messages are padded to fixed lengths. -/
def c2Verifier (F : DMTF G) (lp : ℕ → ℕ → ℕ) (k : ℕ → ℕ → ℕ) : Verifier where
  shape l n :=
    let L := lp l n
    { rounds := 3
      qlen := k l n * (F.ppLen L + F.tdLen L + n)
      alen := k l n * (n * F.ylen L + 4 + 2 * F.rlen L)
      coins := k l n * (F.scoins L + l + n) }
  vf s :=
    let l := unaryVal (comp s 0)
    let x := comp s 1
    let n := x.length
    let L := lp l n
    let r := comp s 2
    let i := unaryVal (comp s 3)
    let K := k l n
    let cw := F.scoins L + l + n
    let Q := F.ppLen L + F.tdLen L + n
    let Aw := n * F.ylen L + 4 + 2 * F.rlen L
    let key (c : ℕ) := F.setup L false (bitsOf _ (sub r (c * cw) (F.scoins L)))
    let edge (c : ℕ) := (decodeGraph x).2.getD (strVal (sub r (c * cw + F.scoins L) (l + n)) %
      numEdges x) (0, 0)
    let a0 := comp s 4
    let a1 := comp s 5
    let okCopy (c : ℕ) : Bool :=
      let pp := (key c).1
      let yv := sub a0 (c * Aw) (n * F.ylen L)
      let op := sub a1 (c * Aw) Aw
      let ci := strVal (sub op 0 2)
      let cj := strVal (sub op 2 2)
      let ri : Bits (F.rlen L) := bitsOf _ (sub op 4 (F.rlen L))
      let rj : Bits (F.rlen L) := bitsOf _ (sub op (4 + F.rlen L) (F.rlen L))
      let e := edge c
      decide (e.1 < (decodeGraph x).1 ∧ e.2 < (decodeGraph x).1 ∧
        ci ≤ 2 ∧ cj ≤ 2 ∧ ci ≠ cj ∧ 0 < F.pmass L pp ri ∧ 0 < F.pmass L pp rj ∧
        strOf (F.f L pp (bitsOf _ (sub op 0 2)) ri) = sub yv (e.1 * F.ylen L) (F.ylen L) ∧
        strOf (F.f L pp (bitsOf _ (sub op 2 2)) rj) = sub yv (e.2 * F.ylen L) (F.ylen L))
    let accept := (List.range K).all okCopy
    if i = 0 then ((List.range K).map fun c => padTo Q (strOf (key c).1)).flatten
    else if i = 1 then ((List.range K).map fun c =>
      padTo Q (encRes n (strVal (sub r (c * cw + F.scoins L) (l + n)) % numEdges x))).flatten
    else if i = 2 then
      (if accept then ((List.range K).map fun c => padTo Q (strOf (key c).2)).flatten else [])
    else [accept]

end QCatCVQC


