-- Prove2me | Definitions.hex_7c.hex_cc.Def_AdvFaultPCP_Codes
-- name    : AdvFaultPCP_Codes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:37:41.66963+00:00
-- url     : https://prove2.me/theorems/7ccc110f-2a41-5726-8697-1eac0d34df45
-- title:
--   Hamming weight, linear codes and distance, tensor codes and encodings, the tensor syndrome, $\rho(u,n,d)$ and TensorTestable $\eta$ (Lemma 2.5), Reed–Solomon codes
-- statement:
--   Section 2.1 and Definitions 2.1, 2.3, 2.4, 2.7 (pp. 12-14) and the statement of Lemma 2.5 (p. 14).
--
--   - $|x|=|\{i:x_i\neq0\}|$, $\mathrm{supp}(x)$; a linear code is a subspace $C\subseteq\mathbb F_q^\iota$ with an encoding map (linear isomorphism) $\mathbb F_q^K\simeq C$; "distance $\ge d$" means every nonzero codeword has weight $\ge d$; an encoding is systematic on $K$ if $\mathrm{Enc}(x)|_K=x$.
--   - The direction-$i$ column through $j\in\prod_i[n_i]$; the tensor code $\bigotimes_iC_i$ (words all of whose direction-$i$ columns lie in $C_i$, the equivalent form of Definition 2.3) is the published `PrivPCP.tensorCode`; the tensor encoding $\bigotimes_i\mathrm{Enc}_i$, $\mathrm{Enc}(x)_j=\sum_mx_m\prod_i\mathrm{Enc}_i(e_{m_i})_{j_i}$.
--   - $|Hy|$ for the tensor parity-check matrix $H$ of $H_1,\dots,H_u$ (Definition 2.4), whose kernel is $\bigotimes\ker H_i$; the Schur span $A*B$.
--   - $\rho(u,n,d)=1/(un\,(n/d)^u)^\eta$ and $\mathrm{TensorTestable}(\eta)$: for all finite fields, $u,n,d\ge1$, full-rank $H_i\in\mathbb F_q^{(n-k_i)\times n}$ with $\ker H_i$ of distance $\ge d$, every $y$ has a codeword $c\in\ker H$ with $\rho(u,n,d)|y-c|\le|Hy|$ (Lemma 2.5, quoted from [Vid15]).
--   - $\mathrm{RS}(q,k,E)=\mathrm{ev}_E(\mathbb F_q[X]^{<k})$.
--
--   **Formalization Note** Lemma 2.5 is quoted from [Vid15] and not a mission item; results that use $\rho$ take $\eta>1$ with $\mathrm{TensorTestable}(\eta)$ as a hypothesis. The prior-art Reed–Solomon definitions on the platform index codewords by $\mathrm{Fin}\,n$ or use generalized multipliers, so $\mathrm{RS}(q,k,E)$ on the coordinate set $E$ is defined here.
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Section 2.1, Definitions 2.1, 2.3, 2.4, 2.7 and Lemma 2.5, pp. 12-14

import Mathlib

set_option autoImplicit false

/-!
# Codes: Hamming weight, distance, tensor codes, Reed–Solomon codes, tensor testability

A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, *Classical Adversarial
Fault-Tolerance and PCPs*, arXiv:2608.16860v1, Section 2.1 (p. 12), Definitions 2.1, 2.3, 2.4
(pp. 12-13), Section 2.2.1 and Lemma 2.5 (p. 14), Definition 2.7 (p. 14).

* `wt x = |x| = |supp x|` is the Hamming weight and `supp x` the support (Section 2.1).
* A linear code is a `Submodule F (ι → F)`; an encoding map is a linear isomorphism
  `(κ → F) ≃ₗ[F] C` onto it (Definition 2.1). `DistAtLeast C d` says that every nonzero codeword
  has weight `≥ d`, i.e. the distance of `C` is at least `d` (the zero code satisfies it for every
  `d`, as "a code of distance `≥ d`" should).
* The tensor code `⊗ C_i` (the words all of whose direction-`i` columns lie in `C_i`, the
  equivalent definition of Definition 2.3 stated on p. 13) is the published `PrivPCP.tensorCode`;
  its encoding map `⊗ Enc_i` is defined here as the linear extension of `⊗ x_i ↦ ⊗ Enc_i(x_i)`,
  written out on the basis of message tensors.
* `syndromeWt H y = |H y|` for the tensor-code parity-check matrix `H` of Definition 2.4, whose
  kernel is `⊗ ker H_i`.
* `rho η u n d = 1 / (u n (n/d)^u)^η` is the soundness parameter of Lemma 2.5, and
  `TensorTestable η` is the statement of Lemma 2.5 (quoted from [Vid15]) for the constant `η`.
  The paper fixes an absolute `η > 1` for which Lemma 2.5 holds; every result of the paper
  that uses `ρ` takes `η` with `1 < η` and `TensorTestable η` as hypotheses.
* `rsCode k E = RS(q, k, E) = ev_E(F_q[X]^{<k})` (Definition 2.7).
-/

noncomputable section

open Classical

namespace AdvFaultPCP

/-- Hamming weight `|x| = |{i : x_i ≠ 0}|` (Section 2.1, p. 12). -/
def wt {ι F : Type*} [Fintype ι] [Zero F] (x : ι → F) : ℕ :=
  (Finset.univ.filter (fun i => x i ≠ 0)).card

/-- Support `supp x = {i : x_i ≠ 0}` (Section 2.1, p. 12). -/
def supp {ι F : Type*} [Zero F] (x : ι → F) : Set ι := {i | x i ≠ 0}

/-- The support `supp x` as a finite set. -/
def suppFin {ι F : Type*} [Fintype ι] [Zero F] (x : ι → F) : Finset ι :=
  Finset.univ.filter (fun i => x i ≠ 0)

/-- `C` has distance at least `d`: every nonzero codeword has weight `≥ d` (Definition 2.1). -/
def DistAtLeast {ι F : Type*} [Fintype ι] [Field F] (C : Submodule F (ι → F)) (d : ℝ) : Prop :=
  ∀ c ∈ C, c ≠ 0 → d ≤ (wt c : ℝ)

/-- An encoding map `enc : F^κ → F^ι` is systematic on the positions `pos : κ → ι`:
`Enc(x)|_K = x` (Definition 2.1). -/
def IsSystematicOn {κ ι F : Type*} (enc : (κ → F) → (ι → F)) (pos : κ → ι) : Prop :=
  ∀ x k, enc x (pos k) = x k

/-- The direction-`i` column through `j` in `∏_i [n_i]` (p. 13): the words agreeing with `j`
off coordinate `i`. -/
def line {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} (i : ι) (j : ∀ i, Fin (n i)) :
    Finset (∀ i, Fin (n i)) :=
  Finset.univ.image (fun a : Fin (n i) => Function.update j i a)

/-- The restriction of a word `c` to the direction-`i` column through `j`, as a word of
length `n_i`. -/
def lineRestrict {ι F : Type*} [DecidableEq ι] {n : ι → ℕ} (c : (∀ i, Fin (n i)) → F) (i : ι)
    (j : ∀ i, Fin (n i)) : Fin (n i) → F :=
  fun a => c (Function.update j i a)

/-- The tensor encoding map `⊗_i Enc_i : F^{∏[k_i]} → F^{∏[n_i]}` (Definition 2.3): the linear
extension of `⊗ x_i ↦ ⊗ Enc_i(x_i)`, i.e.
`Enc(x)_j = ∑_m x_m ∏_i Enc_i(e_{m_i})_{j_i}`. -/
def tensorEnc {ι F : Type*} [Fintype ι] [DecidableEq ι] [CommRing F] (k n : ι → ℕ)
    (enc : ∀ i, (Fin (k i) → F) → (Fin (n i) → F)) (x : (∀ i, Fin (k i)) → F) :
    (∀ i, Fin (n i)) → F :=
  fun j => ∑ m : (∀ i, Fin (k i)), x m * ∏ i, enc i (Pi.single (m i) 1) (j i)

/-- The tensor encoding map `⊗_i Enc_i` for factors with arbitrary finite message and codeword
index types (used with message dits labelled by a set `K'_0 ⊆ [n]`, Section 4.2):
`Enc(x)_j = ∑_m x_m ∏_i Enc_i(e_{m_i})_{j_i}`. -/
def tensorEncGen {ι F : Type*} [Fintype ι] [DecidableEq ι] [CommRing F] (κs ns : ι → Type*)
    [∀ i, Fintype (κs i)] (enc : ∀ i, (κs i → F) → (ns i → F)) (x : (∀ i, κs i) → F) :
    (∀ i, ns i) → F :=
  fun j => ∑ m : (∀ i, κs i), x m * ∏ i, enc i (Pi.single (m i) 1) (j i)

/-- The Schur (component-wise) product span `A * B = span{a * b : a ∈ A, b ∈ B}`
(Section 2.1, p. 12). -/
def schurSpan {ι F : Type*} [Field F] (A B : Submodule F (ι → F)) : Submodule F (ι → F) :=
  Submodule.span F {z | ∃ a ∈ A, ∃ b ∈ B, z = a * b}

/-- The Hamming weight `|H y|` of the syndrome of `y ∈ F^{[n]^u}` under the tensor-code
parity-check matrix `H` of `H_1, …, H_u` (Definition 2.4): the number of nonzero entries of
`(I^{⊗ i-1} ⊗ H_i ⊗ I^{⊗ u-i}) y` over all `i`, where the entry indexed by a row `r` of `H_i`
and a choice `w` of the coordinates other than `i` is `∑_a (H_i)_{r a} y(w, a at position i)`. -/
def syndromeWt {F : Type*} [Field F] {u n : ℕ} {m : Fin u → ℕ}
    (H : ∀ i, Matrix (Fin (m i)) (Fin n) F) (y : (Fin u → Fin n) → F) : ℕ :=
  ∑ i : Fin u, (Finset.univ.filter (fun p : Fin (m i) × ({j // j ≠ i} → Fin n) =>
    ∑ a : Fin n, H i p.1 a * y ((Equiv.piSplitAt i (fun _ : Fin u => Fin n)).symm (a, p.2)) ≠ 0)).card

/-- The soundness parameter `ρ(u, n, d) = 1 / (u n · (n/d)^u)^η` of Lemma 2.5 (p. 14). -/
def rho (η : ℝ) (u n d : ℕ) : ℝ :=
  1 / ((u : ℝ) * n * ((n : ℝ) / d) ^ u) ^ η

/-- `TensorTestable η`: the statement of Lemma 2.5 ([Vid15], p. 14) for the constant `η`. For all
`u, n, d ≥ 1`, all full-rank parity-check matrices `H_i ∈ F_q^{(n-k_i)×n}` whose kernels have
distance `≥ d`, and every `y ∈ F_q^{[n]^u}`, some codeword `c` of the tensor code `ker H`
satisfies `ρ(u, n, d) · |y - c| ≤ |H y|`; i.e. `|H y| ≥ ρ(u,n,d) · min_{c ∈ ker H} |y - c|`.
It quantifies over every finite field `F_q`. -/
def TensorTestable (η : ℝ) : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (u n d : ℕ), 1 ≤ u → 1 ≤ n → 1 ≤ d →
    ∀ (k : Fin u → ℕ), (∀ i, k i ≤ n) →
    ∀ (H : ∀ i, Matrix (Fin (n - k i)) (Fin n) F),
      (∀ i, (H i).rank = n - k i) →
      (∀ i, DistAtLeast (LinearMap.ker (H i).mulVecLin) (d : ℝ)) →
      ∀ y : (Fin u → Fin n) → F, ∃ c : (Fin u → Fin n) → F,
        syndromeWt H c = 0 ∧ rho η u n d * (wt (y - c) : ℝ) ≤ (syndromeWt H y : ℝ)

/-- The Reed–Solomon code `RS(q, k, E) = ev_E(F_q[X]^{<k}) ⊆ F_q^E` (Definition 2.7, p. 14). -/
def rsCode {F : Type*} [Field F] (k : ℕ) (E : Finset F) : Submodule F (E → F) :=
  (Polynomial.degreeLT F k).map (LinearMap.pi (fun x : E => Polynomial.leval (x : F)))

end AdvFaultPCP


