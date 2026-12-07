-- Prove2me | Definitions.hex_3b.hex_6c.Def_HiddenCodeSampling_CoherentNoise
-- name    : HiddenCodeSampling_CoherentNoise
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:16:43.210189+00:00
-- url     : https://prove2.me/theorems/3b6c8fbf-9e63-52d7-af0f-231f5e33763e
-- title:
--   Coherent circuit, Pauli model, MeanTest on $S_W$, block decoder and the measurement of $M$
-- statement:
--   On the $L\times L$ square torus Bob prepares $|C_Z\rangle=|C_Z|^{-1/2}\sum_{c\in C_Z}|c\rangle$, applies $CP(\theta_{pq})=\mathrm{diag}(1,1,1,e^{i\theta_{pq}})$ on every gate pair and $e^{i\alpha_pZ_p}$ on every qubit, and measures every qubit in the $X$ basis. Since the circuit is diagonal, $|c\rangle$ acquires the phase $e^{i\varphi(c)}$ with $\varphi(c)=\sum_p\alpha_p(-1)^{c_p}+\sum_{\{p,q\}}\theta_{pq}c_pc_q$, and the outcome $x$ has probability
--
--   $$
--   P_{\mathrm{coh}}(x)=\frac{1}{2^n|C_Z|}\Big|\sum_{c\in C_Z}(-1)^{x\cdot c}e^{i\varphi(c)}\Big|^2 .
--   $$
--
--   1. The **coherent mean** is $\mu(z)=\mathbb E_{P_{\mathrm{coh}}}[(-1)^{z\cdot x}]=\langle C_Z|U^\dagger X^zU|C_Z\rangle$ (Eq. (21), (44)).
--   2. With $\beta_p=\alpha_p-\frac14\sum_{q\sim p}\theta_{pq}$ and $\gamma_{pq}=\theta_{pq}/4$ (Eq. (43)), the **raw Pauli model** applies $Z_p$ with probability $\sin^2\beta_p$ and $Z_pZ_q$ with probability $\sin^2\gamma_{pq}$ independently to $|C_Z\rangle$ and measures in the $X$ basis: $x=c+e$ with $c$ uniform in $\mathrm{Cut}(G)$ and $e$ the sum of the fault supports. Its mean is $\mu_P(z)=\mathbb E_P[(-1)^{z\cdot x}]$ (Eq. (45)).
--   3. $S_W=\{z\in C_Z:0<|z|\le W\}$ (Eq. (39)), and **MeanTest** accepts a batch iff $|\tilde\mu(z)-\mu(z)|\le\tau$ for every $z\in S_W$ (Section 3.2.1). The **angle conditions** of Theorem 4.3 are $\theta_{pq}\in[\epsilon,2\epsilon]$ on every gate pair and $|\alpha_p|\le2\epsilon$. The **pool pass probability** is the probability that a pool of $T$ independent raw Pauli proposals admits a nonempty batch of pool strings passing MeanTest.
--   4. A **block** is a set $B$ of faces. Its pair checks determine the face bits $y_B$ up to global complement, so the **block decoder** chooses, between the observed $y_B$ and its complement, the one with fewer $1$'s (a tie rule picks one of the two on a tie); a **logical error** in $B$ is the event that it chooses the complement.
--   5. For Appendix A.1: the amplitudes of $|C_Z\rangle$ and of $Z^c|+\rangle^{\otimes n}$, the partial inner product $\langle b_X|_M\psi$ of an edge state with the $X$-basis product state $\bigotimes_{e\in M}\langle b_e|$ ($\langle0|\mapsto\langle+|$, $\langle1|\mapsto\langle-|$), the vertex labellings determined by an outcome $b$ (label $0$ at a start vertex; equal labels across a $+$ edge, different across a $-$ edge) and the cut of a labelling.
--
--   **Formalization Note** $\mu(z)$ is defined as an expectation under the $X$-basis output law, which equals $\langle C_Z|U^\dagger X^zU|C_Z\rangle$ for the true circuit (no global phase enters). The product formula (45) for $\mu_P$ is a consequence of the model, not a definition. The amplitudes of Appendix A.1 are real.
-- source:
--   Deshpande, Fefferman, Ghosh, Gullans, Hangleiter, Efficiently verifiable quantum advantage using error correction, arXiv:2510.05262v2, Section 4.1.1, p. 14 (PDF 14), Eq. (32)-(33); Section 3.2.1, pp. 11-12; Section 4.3.2, pp. 18-20, Eq. (39), (42)-(45); Section 5.3.1, p. 25; Sections 4.1.2 and 4.3.1, pp. 15-18; Appendix A.1, p. 37; Appendix C, p. 40

import Mathlib
import Definitions.hex_be.hex_9c.Def_HiddenCodeSampling_Torus

namespace HiddenCodeSampling

/-!
# The coherent sampling circuit on the square torus, the Pauli model, MeanTest and block decoding

arXiv:2510.05262v2. Section 4.1.1, p. 14 (PDF 14), Eq. (32)–(33): Bob prepares
`|C_Z⟩ = |C_Z|^{−1/2} ∑_{c ∈ C_Z} |c⟩`, applies `CP(θ) = diag(1, 1, 1, e^{iθ})` on every gate pair
and a single-qubit `Z` rotation `e^{iα_p Z_p}` on every qubit, then measures every qubit in the `X`
basis. Section 4.3.2, pp. 19–20, Eq. (42)–(45): `β_p = α_p − (1/4)∑_{q∼p} θ_pq`, `γ_pq = θ_pq/4`;
"Independently apply Z_p with probability sin²β_p and Z_pZ_q with probability sin²γ_pq to |C_Z⟩"
(the Pauli model); `S_W = {z ∈ C_Z : 0 < |z| ≤ W}` (Eq. (39)); the coherent mean
`µ(z) = ⟨C_Z|U†X^zU|C_Z⟩` (Eq. (21), (44)). Section 3.2.1, p. 12: MeanTest accepts "if
|µ̃(z) − µ(z)| ≤ τ for every z ∈ S". Section 5.3.1, p. 25: raw Pauli proposals. Section 4.1.2,
pp. 15–16, Section 4.3.1, p. 18 and Appendix C, p. 40: face blocks and the block decoder ("In each
retained block, the decoder … chooses the face-bit pattern consistent with the syndrome that has
the fewest 1's, breaking ties by a fixed rule, and returns its logical bit").

**Formalization Note.**
* The circuit is diagonal in the computational basis: on `|c⟩` it multiplies by `e^{iφ(c)}` with
  `φ(c) = ∑_p α_p (−1)^{c_p} + ∑_{gate pairs {p,q}} θ_pq c_p c_q`. The `X`-basis outcome `x`
  (bit `0` ↔ `|+⟩`) has amplitude `2^{−n/2} |C_Z|^{−1/2} ∑_{c ∈ C_Z} (−1)^{x·c} e^{iφ(c)}`. The
  coherent mean `µ(z)` is the expectation of `(−1)^{z·x}` under this law, which equals
  `⟨C_Z|U†X^zU|C_Z⟩` for the true circuit `U` (no global phase is involved).
* A raw Pauli sample is `x = c + e`: `c` uniform in `Cut(G)` (the `X`-basis outcome of `|C_Z⟩`) and
  `e` the sum of the supports of the independent faults (`Z_p` with probability `sin²β_p` on every
  qubit, `Z_pZ_q` with probability `sin²γ_pq` on every gate pair). `µ_P(z)` is the expectation of
  `(−1)^{z·x}` under this law; the product formula (45) is a consequence.
* A block is a finite set of faces (indexed by their lower-left corners). The pair checks of a block
  determine its face bits up to global complement (p. 16), so the block decoder chooses, between the
  observed pattern `y_B` and its complement, the one with fewer `1`'s, a tie being resolved by a tie
  rule that returns one of the two. The logical bit is the bit of a designated face; since the two
  candidates differ at every face, a *logical error* in the block is exactly the event that the
  decoder chooses the complement of the observed pattern.
-/

variable {L : ℕ}

/-- The phase `φ(c)` acquired by the computational basis state `|c⟩`:
`e^{iα_p Z_p}|c⟩ = e^{iα_p (−1)^{c_p}}|c⟩` and `CP(θ_pq)|c⟩ = e^{iθ_pq c_p c_q}|c⟩`. -/
noncomputable def circuitPhase (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) (c : TEdge L → ZMod 2) :
    ℝ :=
  ∑ p, α p * chi (c p) + ∑ s ∈ gatePairs L, θ s * ind (∀ e ∈ s, c e = 1)

open Classical in
/-- The codewords of `C_Z = Cyc(G)` as a finset. -/
noncomputable def cycleWords (L : ℕ) : Finset (TEdge L → ZMod 2) :=
  Finset.univ.filter fun c => c ∈ cycleCode L

open Classical in
/-- The elements of `Cut(G)` as a finset. -/
noncomputable def cutWords (L : ℕ) : Finset (TEdge L → ZMod 2) :=
  Finset.univ.filter fun c => c ∈ cutSpace L

/-- The amplitude `⟨x_X| U |C_Z⟩` of the `X`-basis outcome `x` after the coherent circuit. -/
noncomputable def coherentAmp (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) (x : TEdge L → ZMod 2) :
    ℂ :=
  ((Real.sqrt ((2 : ℝ) ^ Fintype.card (TEdge L) * (cycleWords L).card))⁻¹ : ℂ) *
    ∑ c ∈ cycleWords L, ((chi (dot x c) : ℝ) : ℂ) * Complex.exp (Complex.I * (circuitPhase α θ c : ℂ))

/-- The honest (coherent) output law: the probability of the `X`-basis outcome `x`. -/
noncomputable def coherentLaw (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) (x : TEdge L → ZMod 2) : ℝ :=
  Complex.normSq (coherentAmp α θ x)

/-- The coherent mean `µ(z) = ⟨C_Z|U†X^zU|C_Z⟩ = E[(−1)^{z·x}]` (Eq. (21), (44)). -/
noncomputable def cohMean (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) (z : TEdge L → ZMod 2) : ℝ :=
  ∑ x, coherentLaw α θ x * chi (dot z x)

/-- `β_p = α_p − (1/4) ∑_{q ∼ p} θ_pq` (Eq. (43)), the sum over the gate pairs containing `p`. -/
noncomputable def betaAngle (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) (p : TEdge L) : ℝ :=
  α p - (1 / 4) * ∑ s ∈ (gatePairs L).filter (fun s => p ∈ s), θ s

/-- `γ_pq = θ_pq / 4` (Eq. (43)). -/
noncomputable def gammaAngle (θ : Sym2 (TEdge L) → ℝ) (s : Sym2 (TEdge L)) : ℝ := θ s / 4

/-- The bit-flip pattern of the `X`-basis outcome caused by the faults `Z_p` (`p ∈ F₁`) and `Z_pZ_q`
(`{p, q} ∈ F₂`). -/
noncomputable def faultVec (F₁ : Finset (TEdge L)) (F₂ : Finset (Sym2 (TEdge L))) :
    TEdge L → ZMod 2 :=
  ∑ p ∈ F₁, Pi.single p 1 + ∑ s ∈ F₂, pairVec s

open Classical in
/-- The probability of the fault pattern `(F₁, F₂)` in the Pauli model: independent `Z_p` with
probability `sin²β_p` and `Z_pZ_q` with probability `sin²γ_pq`. -/
noncomputable def faultWeight (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) (F₁ : Finset (TEdge L))
    (F₂ : Finset (Sym2 (TEdge L))) : ℝ :=
  (∏ p, if p ∈ F₁ then Real.sin (betaAngle α θ p) ^ 2 else Real.cos (betaAngle α θ p) ^ 2) *
    ∏ s ∈ gatePairs L,
      if s ∈ F₂ then Real.sin (gammaAngle θ s) ^ 2 else Real.cos (gammaAngle θ s) ^ 2

/-- The raw Pauli law (Eq. (45), Section 5.3.1): the probability of the raw string `x = c + e`, with
`c` uniform in `Cut(G)` and `e` the bit flips of the independent Pauli faults. -/
noncomputable def pauliLaw (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) (x : TEdge L → ZMod 2) : ℝ :=
  ∑ F₁ ∈ (Finset.univ : Finset (TEdge L)).powerset, ∑ F₂ ∈ (gatePairs L).powerset,
    faultWeight α θ F₁ F₂ * ind (x - faultVec F₁ F₂ ∈ cutSpace L) / ((cutWords L).card : ℝ)

/-- The Pauli-model mean `µ_P(z) = E[(−1)^{z·x}]` under the raw Pauli law (Eq. (45)). -/
noncomputable def pauliMean (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) (z : TEdge L → ZMod 2) : ℝ :=
  ∑ x, pauliLaw α θ x * chi (dot z x)

/-- `z ∈ S_W = {z ∈ C_Z : 0 < |z| ≤ W}` (Eq. (39)). -/
def InSW (W : ℕ) (z : TEdge L → ZMod 2) : Prop :=
  z ∈ cycleCode L ∧ 0 < wt z ∧ wt z ≤ W

/-- The empirical mean `µ̃(z) = M^{−1} ∑_i (−1)^{z·x_i}` of a batch given as a list. -/
noncomputable def listMean (xs : List (TEdge L → ZMod 2)) (z : TEdge L → ZMod 2) : ℝ :=
  (xs.map fun x => chi (dot z x)).sum / (xs.length : ℝ)

/-- MeanTest on the square torus (Section 3.2.1, p. 12): `|µ̃(z) − µ(z)| ≤ τ` for every `z ∈ S_W`,
`µ(z)` being the coherent mean of the honest circuit with angles `α, θ`. -/
def MeanTestSW (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) (W : ℕ) (τ : ℝ)
    (xs : List (TEdge L → ZMod 2)) : Prop :=
  ∀ z, InSW W z → |listMean xs z - cohMean α θ z| ≤ τ

/-- The angle conditions of Theorem 4.3: `θ_pq ∈ [ϵ, 2ϵ]` on every gate pair and `|α_p| ≤ 2ϵ`. -/
def AngleConditions (ε : ℝ) (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) : Prop :=
  (∀ s ∈ gatePairs L, ε ≤ θ s ∧ θ s ≤ 2 * ε) ∧ ∀ p, |α p| ≤ 2 * ε

open Classical in
/-- The block decoder on the block `B` of faces: given the observed face bits `y`, it returns `y` if
`y_B` has fewer than `|B|/2` ones, its complement if it has more, and `tie y` on a tie. -/
noncomputable def blockDecode (B : Finset (TVertex L))
    (tie : (TVertex L → ZMod 2) → TVertex L → ZMod 2) (y : TVertex L → ZMod 2) :
    TVertex L → ZMod 2 :=
  if 2 * (B.filter fun f => y f = 1).card < B.card then y
  else if B.card < 2 * (B.filter fun f => y f = 1).card then fun f => y f + 1
  else tie y

/-- A tie rule for the block `B` returns, on `B`, either the observed pattern or its complement. -/
def IsTieRule (B : Finset (TVertex L)) (tie : (TVertex L → ZMod 2) → TVertex L → ZMod 2) : Prop :=
  ∀ y, (∀ f ∈ B, tie y f = y f) ∨ (∀ f ∈ B, tie y f = y f + 1)

/-- A logical error in the block `B`: the decoded face pattern differs from the observed one on `B`
(equivalently, the predicted logical bit differs from the observed bit of the designated face). -/
def BlockLogicalError (B : Finset (TVertex L)) (tie : (TVertex L → ZMod 2) → TVertex L → ZMod 2)
    (y : TVertex L → ZMod 2) : Prop :=
  ∃ f ∈ B, blockDecode B tie y f ≠ y f

open Classical in
/-- The probability that a pool of `T` independent raw Pauli proposals admits a nonempty batch,
made of pool strings only (repetitions allowed, in any order), that passes `MeanTestSW`
(Proposition 5.2): `∑_{pool} ∏_i P_P(pool_i) · 1[∃ nonempty batch drawn from the pool passing]`.
Every reweighting spoofer that uses at most `T` proposals and outputs unchanged proposals passes
with at most this probability. -/
noncomputable def poolPassProb (α : TEdge L → ℝ) (θ : Sym2 (TEdge L) → ℝ) (W : ℕ) (τ : ℝ) (T : ℕ) :
    ℝ :=
  ∑ pool : Fin T → TEdge L → ZMod 2,
    (∏ i, pauliLaw α θ (pool i)) *
      ind (∃ l : List (Fin T), l ≠ [] ∧ MeanTestSW α θ W τ (l.map pool))

/-! ### Measuring the connected spanning set `M` (Appendix A.1) -/

/-- The amplitudes of the code state `|C_Z⟩ = |C_Z|^{−1/2} ∑_{c ∈ C_Z} |c⟩` (Definition 2.7) in the
computational basis. -/
noncomputable def codeStateAmp (L : ℕ) (v : TEdge L → ZMod 2) : ℝ :=
  open Classical in
  if v ∈ cycleCode L then (Real.sqrt ((cycleWords L).card : ℝ))⁻¹ else 0

/-- The computational-basis amplitudes of `Z^c|+⟩^{⊗n}`: `(−1)^{c·v} 2^{−n/2}`. -/
noncomputable def zPlusAmp (c v : TEdge L → ZMod 2) : ℝ :=
  chi (dot c v) * ((Real.sqrt 2)⁻¹) ^ Fintype.card (TEdge L)

open Classical in
/-- The full edge string with values `u` on the measured edges `M` and `w` on the retained edges `R`. -/
noncomputable def joinEdges (u : {e : TEdge L // IsMeasured e} → ZMod 2)
    (w : {e : TEdge L // IsRetained e} → ZMod 2) : TEdge L → ZMod 2 :=
  fun e => if h : IsMeasured e then u ⟨e, h⟩ else w ⟨e, h⟩

open Classical in
/-- The vector `⟨b_X|_M ψ` on the retained qubits: the partial inner product of an edge state `ψ`
with the `X`-basis product state `⊗_{e ∈ M} ⟨b_e|` on the measured edges, where
`⟨0| ↦ ⟨+| = 2^{−1/2}(⟨0| + ⟨1|)` and `⟨1| ↦ ⟨−| = 2^{−1/2}(⟨0| − ⟨1|)`; its value at the
computational basis state `w` of the retained qubits. -/
noncomputable def xMeasureContract (b : {e : TEdge L // IsMeasured e} → ZMod 2)
    (ψ : (TEdge L → ZMod 2) → ℝ) (w : {e : TEdge L // IsRetained e} → ZMod 2) : ℝ :=
  ∑ u : {e : TEdge L // IsMeasured e} → ZMod 2,
    (∏ e, (Real.sqrt 2)⁻¹ * chi (b e * u e)) * ψ (joinEdges u w)

/-- A vertex labelling `lab` determined by the outcome `b` on `M` (Appendix A.1): the vertex `v₀` has
label `0`, and each measured edge joins equal labels if its outcome is `+` (`b_e = 0`) and different
labels if it is `−` (`b_e = 1`). -/
def IsOutcomeLabelling (v₀ : TVertex L) (b : {e : TEdge L // IsMeasured e} → ZMod 2)
    (lab : TVertex L → ZMod 2) : Prop :=
  lab v₀ = 0 ∧ ∀ (e : TEdge L) (h : IsMeasured e), lab e.src + lab e.tgt = b ⟨e, h⟩

/-- The cut of a vertex labelling: the edges whose endpoint labels differ. -/
def cutOfLabels (lab : TVertex L → ZMod 2) : TEdge L → ZMod 2 :=
  fun e => lab e.src + lab e.tgt

end HiddenCodeSampling


