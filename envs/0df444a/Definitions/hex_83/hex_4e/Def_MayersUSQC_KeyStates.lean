-- Prove2me | Definitions.hex_83.hex_4e.Def_MayersUSQC_KeyStates
-- name    : MayersUSQC_KeyStates
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:19:36.755544+00:00
-- url     : https://prove2.me/theorems/834edced-6647-5013-89b3-5ae9ea7ebde3
-- title:
--   Key-and-syndrome states $\tilde\rho_{s,k}$ and the strong small sphere property (Definition 5)
-- statement:
--   For the key positions $E$ (a finite set), $F$ ($r\times|E|$), $K$ ($m\times|E|$), a syndrome $s$ and a key $k$:
--
--   * $C_{s,k}=\{\alpha\in\{0,1\}^E\mid F\bullet\alpha=s\wedge K\bullet\alpha=k\}$ (p. 379);
--   * $\tilde\rho_{s,k}=|C_{s,k}|^{-1}\sum_{\alpha\in C_{s,k}}|\Psi(\alpha,a[E])\rangle\langle\Psi(\alpha,a[E])|$, Alice's preparation in her bases $a[E]$ (Lemma 5);
--   * the conjugate bases $\bar a$, and Bob's bases on $E$, $\tilde b[E]=\bar a[E]$ (on $E$, $a[i]=b[i]$ and $i\notin R$);
--   * **strong small sphere property** (Definition 5): a state $\tilde\phi$ of the photons in $E$ has it with radius $d''$ around $h[E]$ if $\langle\tilde\phi|\alpha\rangle=0$ for every $\alpha$ with $d(\alpha,h[E])\ge d''$, where $|\alpha\rangle=\Psi(\alpha,\tilde b[E])$;
--   * $\langle\phi|X|\phi\rangle$.
--
--   **Formalization Note** $\tilde\phi$ is any vector (not necessarily normalized), as in the paper ("any state … not necessarily the state $\tilde\phi_{c,q}$"); the radius is a real number.
-- source:
--   arXiv:quant-ph/9802025 (J. ACM 48(3) text), Section 5.3, Definition 5 and Lemma 5, pp. 379–382

import Mathlib
import Definitions.hex_88.hex_0f.Def_MayersUSQC_Codes
import Definitions.hex_28.hex_f5.Def_MayersUSQC_BB84

/-!
# Key-and-syndrome states and the strong small sphere property (Lemma 5, Definition 5)

Mayers, *Unconditional Security in Quantum Cryptography*, arXiv:quant-ph/9802025 (J. ACM 48(3)
text), Section 5.3 (Eqs. (18), (23)), Definition 5 (p. 381) and Lemma 5 (p. 382).

The photons kept for the key sit at a finite set of positions `ι` (the set `E`). Alice's bases on
`E` are `a : ι → Bool`; Bob's bases `b̃[E]` on `E` are the conjugate bases `¬a` (on `E`,
`a[i] = b[i]` and `i ∉ R`, so `b̃[i]` is the opposite of `a[i]`, p. 374). Following p. 380,
`|α⟩ = Ψ(α, b̃[E])` is the string `α` encoded in Bob's bases.
-/

namespace MayersUSQC

open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- p. 379: `C_{s,k} = {α ∈ {0,1}^E | F • α = s ∧ K • α = k}`, the strings consistent with the
syndrome `s` and the key `k`. -/
def consistentSK {r m : ℕ} (F : Matrix (Fin r) ι (ZMod 2)) (K : Matrix (Fin m) ι (ZMod 2))
    (s : Fin r → ZMod 2) (k : Fin m → ZMod 2) : Finset (ι → ZMod 2) :=
  Finset.univ.filter fun α => F *ᵥ α = s ∧ K *ᵥ α = k

/-- Lemma 5 (p. 382): `ρ̃_{s,k} = |C_{s,k}|^{−1} Σ_{α ∈ C_{s,k}} |Ψ(α, a[E])⟩⟨Ψ(α, a[E])|`, the
state of the photons in `E` prepared by Alice in her bases `a[E]`, uniformly over the strings
consistent with `s` and `k`. -/
noncomputable def rhoSK {r m : ℕ} (F : Matrix (Fin r) ι (ZMod 2)) (K : Matrix (Fin m) ι (ZMod 2))
    (s : Fin r → ZMod 2) (k : Fin m → ZMod 2) (a : ι → Bool) :
    Matrix (ι → ZMod 2) (ι → ZMod 2) ℂ :=
  (((consistentSK F K s k).card : ℂ)⁻¹) • ∑ α ∈ consistentSK F K s k, pureState (bb84 α a)

/-- The conjugate bases `ā`: `+ ↔ ×` at every position. -/
def conjBases (a : ι → Bool) : ι → Bool := fun i => !a i

/-- Definition 5 (p. 381): the (not necessarily normalized) state `φ̃` of the photons in `E` has
the strong small sphere property with radius `d″` around `h[E]` if `⟨φ̃|α⟩ = 0` for every
`α ∈ {0,1}^E` that does not lie strictly inside the sphere of radius `d″` around `h[E]`, i.e. with
`d(α, h[E]) ≥ d″`. Here `|α⟩ = Ψ(α, b̃[E])`, and `⟨φ̃|ψ⟩ = Σ conj(φ̃_y) ψ_y`. -/
def StrongSmallSphere (φ : (ι → ZMod 2) → ℂ) (bt : ι → Bool) (h : ι → ZMod 2) (d : ℝ) : Prop :=
  ∀ α : ι → ZMod 2, d ≤ (hamDist α h : ℝ) → star φ ⬝ᵥ bb84 α bt = 0

/-- `⟨φ|X|φ⟩`. -/
def expectation {n : Type*} [Fintype n] (φ : n → ℂ) (X : Matrix n n ℂ) : ℂ :=
  star φ ⬝ᵥ (X *ᵥ φ)

end MayersUSQC


