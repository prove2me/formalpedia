-- Prove2me | Definitions.hex_23.hex_8e.Def_RandQLDPCGV_Channels
-- name    : RandQLDPCGV_Channels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:10.386648+00:00
-- url     : https://prove2.me/theorems/238e465b-c3d7-56a5-ac8a-5fb35ca91d49
-- title:
--   Erasure and Pauli decoding error, $H_2(\nu)$, and the typical set $T_\xi(\nu)$
-- statement:
--   Let $L\le\mathbb F_p^{2N}$ be a stabilizer code on $N$ qudits.
--
--   1. **Erasure channel.** Each qudit is erased independently with probability $\kappa$; the erased set $E$ is known. The erasure $E$ is **correctable** iff no nontrivial logical $v\in L^{\perp_{\rm sym}}\setminus L$ is supported inside $E$. The **decoding error** is $\sum_{E\subseteq[N]}\kappa^{|E|}(1-\kappa)^{N-|E|}\,\mathbf 1[E\text{ not correctable}]$.
--   2. **Memoryless Pauli channel** with single-qudit distribution $\nu$ on $\mathbb F_p^2$: the error $e\in(\mathbb F_p^2)^N$ has probability $\prod_i\nu(e_i)$. A **syndrome decoder** is a map $D$ with $D(e)=D(e')$ whenever $e-e'\in L^{\perp_{\rm sym}}$ (same syndrome); it fails on $e$ iff $e-D(e)\notin L$. The **decoding error** $P_{\rm fail}(L)$ is the least failure probability over all syndrome decoders.
--   3. $H_2(\nu)=-\sum_b\nu(b)\log_2\nu(b)$, the empirical distribution $\nu_z(b)=|\{i:z_i=b\}|/N$, and the **$\xi$-typical set** $T_\xi(\nu)=\{z:D_{\rm KL}(\nu_z\|\nu)\le\xi\}$ (Definition 3.7).
--
--   These notions measure the performance of the rate-one ensemble on standard channels.
--
--   **Formalization Note** The erasure criterion is the one stated in the proof of Corollary 3.6 (PDF 14). Degenerate decoding (a residual stabilizer is harmless) is built into the failure event. $D_{\rm KL}$ takes values in $[0,\infty]$.
-- source:
--   Mittal, Srivastava, Tulsiani, Wootters, Random Quantum LDPC Codes Approaching the Gilbert–Varshamov Bound, arXiv:2610.02648v1, Section 3.1, pp. 12–13 (PDF 14–15): erasure channel, memoryless Pauli channel, H_2(ν), Definition 3.7

import Mathlib
import Definitions.hex_52.hex_ea.Def_RandQLDPCGV_Symplectic

/-!
# Erasure and Pauli decoding, the typical set

Mittal, Srivastava, Tulsiani, Wootters, arXiv:2610.02648v1, Section 3.1 (pp. 12–13, PDF 14–15):
the `p`-ary quantum erasure channel and its decoding criterion (proof of Corollary 3.6), the
memoryless Pauli channel with single-qudit error distribution `ν`, syndrome decoding and its
decoding error (Corollary 3.9 and its proof), the entropy `H_2(ν)` (p. 13), and the `ξ`-typical set
of Definition 3.7.

**Formalization Note.**
* Codes are subspaces `L ⩽ F_p^{2N}`, `N = |ι|`, viewed as `p`-ary codes.
* Erasures: the erased set `E ⊆ [N]` contains each qudit independently with probability `κ`. Once
  `E` is known, the erasure is correctable iff no nontrivial logical vector `v ∈ L^{⊥sym} \ L` is
  supported inside `E` (the criterion on PDF 14). The decoding error is the probability that `E`
  is not correctable.
* Pauli errors: `e ∈ (F_p²)^N` has law `ν^{⊗N}`. A (syndrome) decoder is any map `D` that depends
  on `e` only through its syndrome, i.e. through the coset `e + L^{⊥sym}`; it returns a correction
  `D(e)` and fails on `e` iff `e − D(e) ∉ L` (degenerate decoding: a residual stabilizer is
  harmless). The decoding error of the code is the least failure probability over all decoders.
-/

namespace RandQLDPCGV

open scoped BigOperators

section Erasure

variable {p : ℕ} {ι : Type*} [Fintype ι]

/-- The erasure pattern `E` is correctable for `L` iff no `v ∈ L^{⊥sym} \ L` is supported in `E`. -/
def ErasureCorrectable (L : Submodule (ZMod p) (QV p ι)) (E : Finset ι) : Prop :=
  ∀ v ∈ logicals L, ¬ ∀ i, i ∉ E → v i = 0

/-- The decoding error of `L` on the `p`-ary quantum erasure channel with erasure probability `κ`:
`∑_{E ⊆ [N]} κ^{|E|} (1 − κ)^{N − |E|} · 1[E not correctable]`. -/
noncomputable def erasureFailProb (L : Submodule (ZMod p) (QV p ι)) (κ : ℝ) : ℝ := by
  classical exact
    ∑ E : Finset ι, (if ErasureCorrectable L E then (0 : ℝ) else
      κ ^ E.card * (1 - κ) ^ (Fintype.card ι - E.card))

end Erasure

section Pauli

variable {p : ℕ} [NeZero p] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The probability `∏_i ν(e_i)` of the Pauli error `e` under the memoryless Pauli channel `ν^{⊗N}`. -/
noncomputable def errProb (ν : ZMod p × ZMod p → ℝ) (e : QV p ι) : ℝ := ∏ i, ν (e i)

/-- A syndrome decoder for `L`: a map `D` with `D e = D e'` whenever `e` and `e'` have the same
syndrome, i.e. `e − e' ∈ L^{⊥sym}`. -/
def IsSyndromeDecoder (L : Submodule (ZMod p) (QV p ι)) (D : QV p ι → QV p ι) : Prop :=
  ∀ e e', e - e' ∈ sympPerp L → D e = D e'

/-- The failure probability of decoder `D` on `ν^{⊗N}`: `Pr_e[e − D(e) ∉ L]`. -/
noncomputable def decoderFailProb (L : Submodule (ZMod p) (QV p ι)) (ν : ZMod p × ZMod p → ℝ)
    (D : QV p ι → QV p ι) : ℝ := by
  classical exact ∑ e : QV p ι, if e - D e ∈ L then (0 : ℝ) else errProb ν e

/-- The decoding error `P_fail(L)` of `L` on the memoryless Pauli channel `ν`: the least failure
probability over all syndrome decoders. -/
noncomputable def pauliFailProb (L : Submodule (ZMod p) (QV p ι)) (ν : ZMod p × ZMod p → ℝ) : ℝ :=
  ⨅ D : {D : QV p ι → QV p ι // IsSyndromeDecoder L D}, decoderFailProb L ν D.1

end Pauli

section Entropy

variable {p : ℕ} [NeZero p]

/-- `ν` is a probability distribution on the single-qudit Pauli alphabet `F_p²`. -/
def IsDist (ν : ZMod p × ZMod p → ℝ) : Prop := (∀ b, 0 ≤ ν b) ∧ ∑ b, ν b = 1

/-- `H_2(ν) = −∑_b ν(b) log_2 ν(b)` (p. 13), with `0 log 0 = 0`. -/
noncomputable def H2 (ν : ZMod p × ZMod p → ℝ) : ℝ := (∑ b, Real.negMulLog (ν b)) / Real.log 2

/-- The empirical distribution `ν_z(b) = |{i : z_i = b}| / N` of `z ∈ (F_p²)^N` (Definition 3.7). -/
noncomputable def empirical {ι : Type*} [Fintype ι] (z : QV p ι) (b : ZMod p × ZMod p) : ℝ := by
  classical exact ((Finset.univ.filter fun i => z i = b).card : ℝ) / Fintype.card ι

/-- `D_KL(μ‖ν) = ∑_b μ(b) log_2 (μ(b)/ν(b))` in `[0, ∞]`: terms with `μ(b) = 0` vanish, and a term
with `μ(b) > 0 = ν(b)` makes it `∞` (Definition 3.7). -/
noncomputable def klDiv2 (μ' ν : ZMod p × ZMod p → ℝ) : EReal :=
  if ∃ b, 0 < μ' b ∧ ν b = 0 then ⊤ else
    ((∑ b, if μ' b = 0 then (0 : ℝ) else μ' b * Real.logb 2 (μ' b / ν b) : ℝ) : EReal)

/-- The `ξ`-typical set `T_ξ(ν) = {z ∈ F_p^{2N} : D_KL(ν_z ‖ ν) ≤ ξ}` (Definition 3.7). -/
def typicalSet {ι : Type*} [Fintype ι] (ν : ZMod p × ZMod p → ℝ) (ξ : ℝ) : Set (QV p ι) :=
  {z | klDiv2 (empirical z) ν ≤ (ξ : EReal)}

end Entropy

end RandQLDPCGV


