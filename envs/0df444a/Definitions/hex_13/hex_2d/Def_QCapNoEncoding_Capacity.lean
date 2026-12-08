-- Prove2me | Definitions.hex_13.hex_2d.Def_QCapNoEncoding_Capacity
-- name    : QCapNoEncoding_Capacity
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:39:34.604715+00:00
-- url     : https://prove2.me/theorems/132d81fb-2e4a-5db9-922a-d27183632e0e
-- title:
--   Entanglement capacity $Q_E$ (Definition 1), $Q_E^{\rm no\ encoding}$ and the protected-subspace capacity $Q_P$
-- statement:
--   Let $\chi$ map operators on $H_{\rm in}=\mathbb C^a$ to operators on $H_{\rm out}=\mathbb C^b$, and let $\chi^{\otimes N}$ be its $N$-th tensor power. $S$ is the von Neumann entropy in bits and $F_e$ the entanglement fidelity (1).
--
--   * **Definition 1** (Eq. (2), taken literally):
--   $$Q_E(\chi)=\sup\Big\{q:\ \forall\epsilon>0\ \exists\,\mathcal E,\mathcal D,\rho,N:\ \frac{S(\rho)}N=q\ \text{and}\ F_e(\rho,\mathcal D\circ\chi^{\otimes N}\circ\mathcal E)>1-\epsilon\Big\},$$
--   where $N\ge1$, $\rho$ is a density operator on $H_{\rm in}^{\otimes N}$, and the encoding $\mathcal E$ (on $H_{\rm in}^{\otimes N}$) and decoding $\mathcal D$ (from $H_{\rm out}^{\otimes N}$ to $H_{\rm in}^{\otimes N}$) are linear trace-preserving completely positive maps.
--   * $Q_E^{\rm no\ encoding}(\chi)$ is defined exactly as $Q_E$ but without the encoding map $\mathcal E$ (p. 5): $F_e(\rho,\mathcal D\circ\chi^{\otimes N})>1-\epsilon$.
--   * $Q_P(\chi)$, the capacity of Ref. [6] defined through a protected subspace, which the paper uses without restating. **Declared reading**, in the shape of Definition 1: $Q_P(\chi)$ is the supremum of the $q$ such that for every $\epsilon>0$ there are $N\ge1$, a nonzero subspace $V\subseteq H_{\rm in}^{\otimes N}$ with $\log_2(\dim V)/N=q$, and a trace-preserving completely positive decoding $\mathcal D$ with $\langle\psi|(\mathcal D\circ\chi^{\otimes N})(|\psi\rangle\langle\psi|)|\psi\rangle>1-\epsilon$ for every unit vector $\psi\in V$.
--
--   **Formalization Note.** Each capacity is the real supremum `sSup` of its set. For a channel between nonzero spaces each set contains $0$ (a pure $\rho$, resp. a one-dimensional $V$, with $\mathcal D$ the replacement channel onto it) and is bounded above by $\log_2\dim H_{\rm in}$; every statement that uses one of these capacities also concludes that its set is nonempty and bounded above, so no default value of `sSup` enters a statement. The exact equality $S(\rho)/N=q$, the strict inequality $>1-\epsilon$ and the quantifier order $\forall\epsilon\,\exists\mathcal E,\mathcal D,\rho,N$ are as printed.
-- source:
--   Barnum, Smolin, Terhal, The quantum capacity is properly defined without encodings, arXiv:quant-ph/9711032v2, Definition 1, Eq. (2), pp. 2–3; Eq. (5), p. 5; Sec. III, p. 12 (Q_P of Ref. [6])

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations
import Definitions.hex_a0.hex_e5.Def_QCapNoEncoding_Basic

open Matrix
open scoped ComplexOrder

namespace QCapNoEncoding

open BNSNoisyChannel

/-!
# The entanglement capacity `Q_E` (Definition 1), `Q_E^{no encoding}` and the protected-subspace
# capacity `Q_P`

Barnum, Smolin, Terhal, arXiv:quant-ph/9711032v2, Definition 1, Eq. (2) (pp. 2–3); Eq. (5) and
the sentence after it (p. 5); `Q_P` (pp. 4, 12, 15), the capacity of Ref. [6].

A channel `χ` maps operators on `H_in = ℂ^a` to operators on `H_out = ℂ^b`; `χ^{⊗N}` is
`BNSNoisyChannel.tensorPow N χ` on `H_in^{⊗N} ≅ ℂ^(Fin N → a)`. `S` is the von Neumann entropy in
bits and `F_e` the entanglement fidelity (Eq. (1)), both from `BNSNoisyChannel.Operations`.

* **Definition 1** (literal): `Q_E(χ) = sup {q : ∀ ε > 0 ∃ E, D, ρ, N : S(ρ)/N = q and
  F_e(ρ, D ∘ χ^{⊗N} ∘ E) > 1 − ε}`, with `N ≥ 1`, `ρ` a density operator on `H_in^{⊗N}`, and `E`
  (on `H_in^{⊗N}`) and `D` (from `H_out^{⊗N}` to `H_in^{⊗N}`) trace-preserving completely positive.
  `QESet χ` is the set, `QE χ` its supremum.
* `Q_E^{no encoding}` is "defined exactly as is `Q_E`, except without the encoding map `E`" (p. 5).
* `Q_P` (declared reading; the paper uses Ref. [6]'s definition without restating it): the same
  shape with a protected subspace: `q` is in the set when for every `ε > 0` there are `N ≥ 1`, a
  nonzero subspace `V ⊆ H_in^{⊗N}` with `log₂(dim V)/N = q` and a trace-preserving completely
  positive decoding `D` with `⟨ψ|(D ∘ χ^{⊗N})(|ψ⟩⟨ψ|)|ψ⟩ > 1 − ε` for every unit vector `ψ ∈ V`
  (worst-case pure-state fidelity on the subspace).

**Formalization Note.** Each capacity is `sSup` of its set. For a channel between nonzero spaces
every set contains `0` (a pure `ρ`, resp. a one-dimensional `V`, with `D` the replacement channel
onto it) and is bounded above by `log₂ dim H_in`, so `sSup` is the true supremum; every statement
using one of them also concludes that its set is nonempty and bounded above, so no default value of
`sSup` carries a statement.
-/

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- Definition 1, Eq. (2): the set of `q` such that for every `ε > 0` there are a block size
`N ≥ 1`, a density operator `ρ` on `H_in^{⊗N}`, a trace-preserving completely positive encoding `E`
on `H_in^{⊗N}` and decoding `D : H_out^{⊗N} → H_in^{⊗N}` with `S(ρ)/N = q` and
`F_e(ρ, D ∘ χ^{⊗N} ∘ E) > 1 − ε`. -/
def QESet (χ : Op a b) : Set ℝ :=
  {q | ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧
    ∃ (ρ : Matrix (Fin N → a) (Fin N → a) ℂ) (E : Op (Fin N → a) (Fin N → a))
      (D : Op (Fin N → b) (Fin N → a)),
      IsDensity ρ ∧ IsChannel E ∧ IsChannel D ∧ entropy ρ / N = q ∧
      1 - ε < entFidelity ρ (D ∘ tensorPow N χ ∘ E)}

/-- Definition 1, Eq. (2): the **entanglement capacity** `Q_E(χ) = sup QESet χ`. -/
noncomputable def QE (χ : Op a b) : ℝ :=
  sSup (QESet χ)

/-- p. 5, after Eq. (5): the set of Definition 1 without the encoding map: `q` such that for every
`ε > 0` there are `N ≥ 1`, a density operator `ρ` on `H_in^{⊗N}` and a trace-preserving completely
positive decoding `D : H_out^{⊗N} → H_in^{⊗N}` with `S(ρ)/N = q` and `F_e(ρ, D ∘ χ^{⊗N}) > 1 − ε`. -/
def QENoEncSet (χ : Op a b) : Set ℝ :=
  {q | ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧
    ∃ (ρ : Matrix (Fin N → a) (Fin N → a) ℂ) (D : Op (Fin N → b) (Fin N → a)),
      IsDensity ρ ∧ IsChannel D ∧ entropy ρ / N = q ∧
      1 - ε < entFidelity ρ (D ∘ tensorPow N χ)}

/-- Eq. (5): `Q_E^{no encoding}(χ) = sup QENoEncSet χ`. -/
noncomputable def QENoEnc (χ : Op a b) : ℝ :=
  sSup (QENoEncSet χ)

/-- `Q_P` (declared reading of Ref. [6]'s protected-subspace capacity, in the shape of
Definition 1): the set of `q` such that for every `ε > 0` there are `N ≥ 1`, a nonzero subspace
`V ⊆ H_in^{⊗N}` with `log₂(dim V)/N = q` and a trace-preserving completely positive decoding
`D : H_out^{⊗N} → H_in^{⊗N}` with `⟨ψ|(D ∘ χ^{⊗N})(|ψ⟩⟨ψ|)|ψ⟩ > 1 − ε` for every unit `ψ ∈ V`. -/
def QPSet (χ : Op a b) : Set ℝ :=
  {q | ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, 1 ≤ N ∧
    ∃ (V : Submodule ℂ ((Fin N → a) → ℂ)) (D : Op (Fin N → b) (Fin N → a)),
      0 < Module.finrank ℂ V ∧ IsChannel D ∧
      Real.logb 2 (Module.finrank ℂ V) / N = q ∧
      ∀ ψ ∈ V, IsUnitVec ψ → 1 - ε < expect ψ ((D ∘ tensorPow N χ) (proj ψ))}

/-- The protected-subspace capacity `Q_P(χ) = sup QPSet χ` (declared reading). -/
noncomputable def QP (χ : Op a b) : ℝ :=
  sSup (QPSet χ)

end QCapNoEncoding


