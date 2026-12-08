-- Prove2me | Definitions.hex_66.hex_8c.Def_BNSNoisyChannel_Capacity
-- name    : BNSNoisyChannel_Capacity
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:44:04.794099+00:00
-- url     : https://prove2.me/theorems/668cf15a-8cea-587d-83f8-18a16746951e
-- title:
--   Quantum sources and entropy rate $S(\Sigma)$; the bounds $C(\mathcal N)$ for unitary and general encodings; the observed-channel bound $C(\{\mathcal N_m\})$; the register map
-- statement:
--   * A **quantum source** $\Sigma=(H_s,\{\rho_s^n\})$ on $H_s=\mathbb C^s$ is a sequence of density operators $\rho_s^n$ on $H_s^{\otimes n}\cong\mathbb C^{s^n}$ ($n\ge1$) with $\operatorname{tr}_{j+1,\dots,n}\rho_s^n=\rho_s^j$ for $1\le j<n$ (8.2). Its **entropy rate** is $S(\Sigma)=\limsup_n S(\rho_s^n)/n$ (8.3).
--   * An $n$-code uses a trace-preserving encoding $\mathcal C:H_s^{\otimes n}\to H_c^{\otimes n}$ and a trace-preserving decoding back; the total operation is $\mathcal D\circ\mathcal N^{\otimes n}\circ\mathcal C$ (8.4), judged by $F_e(\rho_s^n,\cdot)$ (8.5).
--   * **General encodings** (9.11)–(9.12): $C_n=\sup_{\rho,\mathcal C}I(\rho,\mathcal N^{\otimes n}\circ\mathcal C)$ over density operators $\rho$ on $H_s^{\otimes n}$ and trace-preserving $\mathcal C:H_s^{\otimes n}\to H_c^{\otimes n}$, and $C(\mathcal N)=\lim_nC_n/n$.
--   * **Unitary encodings** (9.1)–(9.2): $C_n=\sup_\rho I(\rho,\mathcal N^{\otimes n})$ over density operators on $H_c^{\otimes n}$, and $C(\mathcal N)=\lim_nC_n/n$.
--   * **Observed channel** (Sec. XI): quantum operations $\mathcal N_m$ ($m$ in a finite set $M$) with $\sum_m\mathcal N_m$ trace-preserving. A record $\vec m\in M^n$ gives $\mathcal N_{\vec m}=\mathcal N_{m_1}\otimes\cdots\otimes\mathcal N_{m_n}$, and
--   $$C_n(\{\mathcal N_m\})=\sup_{\mathcal C,\rho}\sum_{\vec m}\operatorname{tr}\big((\mathcal N_{\vec m}\circ\mathcal C)(\rho)\big)\,I(\rho,\mathcal N_{\vec m}\circ\mathcal C),\qquad C(\{\mathcal N_m\})=\lim_n\frac{C_n(\{\mathcal N_m\})}n\quad(11.21),$$
--   a term with zero trace contributing $0$. An observed $n$-code has one trace-preserving decoding $\mathcal D_{\vec m}$ per record, and total operation $T^n=\sum_{\vec m}\mathcal D_{\vec m}\circ\mathcal N_{\vec m}\circ\mathcal C$ (11.14).
--   * The **register map** is $\mathcal M(X)=\sum_m\mathcal N_m(X)\otimes|m\rangle\langle m|$ (11.22).
--
--   **Formalization Note** The paper's max is `sSup` of the set of attained values (nonempty and bounded by $n\log_2\dim$, so this is the supremum, and it is attained). The limits are recorded as the `limsup` of $C_n/n$; every statement that uses one concludes that $C_n/n$ converges to it. The channel may have an output space $\mathbb C^o$ different from its input $\mathbb C^c$ (p. 14: "all the results we prove go through without change"). The encoding's input space is the source space $H_s^{\otimes n}$ of the $n$-codes, for an arbitrary finite $s$ (the paper's usual choice is $H_s=H_c$). For $n$ uses of an observed channel the decoder sees the whole record $\vec m\in M^n$. The value $\rho_s^0$ of a source is not part of the paper's sequence and is unconstrained.
-- source:
--   Barnum, Nielsen, Schumacher, Information transmission through a noisy quantum channel, arXiv:quant-ph/9702049v1, Sec. VIII A, Eqs. (8.2)–(8.5), p. 14; Sec. IX A, Eqs. (9.1)–(9.2), p. 15; Sec. IX B, Eqs. (9.11)–(9.12), p. 16; Sec. XI, Eqs. (11.1), (11.13)–(11.14), (11.21)–(11.22), pp. 20–22

import Mathlib
import Definitions.hex_59.hex_b0.Def_BNSNoisyChannel_Operations

open Matrix Filter
open scoped ComplexOrder

namespace BNSNoisyChannel

/-!
# Sources, entropy rate, the bounds `C(N)` and the observed-channel bound `C({N_m})`

Barnum, Nielsen, Schumacher, arXiv:quant-ph/9702049v1, Sec. VIII A (Eqs. (8.2)–(8.5), p. 14),
Sec. IX A (Eqs. (9.1)–(9.2), p. 15), Sec. IX B (Eqs. (9.11)–(9.12), p. 16),
Sec. XI (Eqs. (11.1), (11.13)–(11.14), (11.21)–(11.22), pp. 20–22).

* A **quantum source** `Σ = (H_s, {ρ_s^n})` is a sequence of density operators `ρ_s^n` on
  `H_s^{⊗n} ≅ ℂ^(Fin n → s)` (`n ≥ 1`) with `tr_{j+1,…,n} ρ_s^n = ρ_s^j` for `1 ≤ j < n` (8.2);
  its **entropy rate** is `S(Σ) = limsup_n S(ρ_s^n)/n` (8.3).
* **General encodings** (9.11)–(9.12): `C_n = sup_{ρ, C} I(ρ, N^{⊗n} ∘ C)`, the supremum over density
  operators `ρ` on `H_s^{⊗n}` and trace-preserving encodings `C : H_s^{⊗n} → H_c^{⊗n}`;
  `C(N) = lim_n C_n / n`.
* **Unitary encodings** (9.1)–(9.2): `C_n = sup_ρ I(ρ, N^{⊗n})` over density operators on
  `H_c^{⊗n}`; `C(N) = lim_n C_n / n`.
* **Observed channel** (11.1), (11.21): a finite family of operations `N_m` (`m ∈ M`); a record
  `m⃗ ∈ M^n` gives `N_{m⃗} = N_{m₁} ⊗ ⋯ ⊗ N_{mₙ}`, and
  `C_n({N_m}) = sup_{C, ρ} Σ_{m⃗} tr((N_{m⃗} ∘ C)(ρ)) I(ρ, N_{m⃗} ∘ C)`,
  `C({N_m}) = lim_n C_n({N_m}) / n`. A term with `tr((N_{m⃗} ∘ C)(ρ)) = 0` contributes `0`.
* The total observed coding operation is `T = Σ_{m⃗} D_{m⃗} ∘ N_{m⃗} ∘ C` (11.14): the decoder
  sees the whole record `m⃗`.
* The **register map** `M(X) = Σ_m N_m(X) ⊗ |m⟩⟨m|` (11.22).

**Formalization Note.** The paper's `max` is the supremum `sSup` of the set of attained values
(the set is nonempty and bounded above by `n log₂ dim`, so `sSup` is the true supremum). The limits
`C(N)`, `C({N_m})` are recorded as `limsup` of `C_n / n`; every statement that uses one also
concludes that `C_n / n` converges to it, so no default value enters a statement.
-/

variable {s c o : Type} [Fintype s] [DecidableEq s] [Fintype c] [DecidableEq c]
  [Fintype o] [DecidableEq o]

/-- Embed `x ∈ s^j` and `z ∈ s^(n−j)` as the first `j` and last `n − j` coordinates of `s^n`. -/
def glue {j n : ℕ} (x : Fin j → s) (z : Fin (n - j) → s) : Fin n → s :=
  fun i => if hi : (i : ℕ) < j then x ⟨i, hi⟩
    else z ⟨(i : ℕ) - j, by have := i.isLt; omega⟩

/-- Partial trace `tr_{j+1,…,n}` over the last `n − j` copies of `H_s` (Sec. VIII A, (8.2)). -/
def ptraceTail {j n : ℕ} (X : Matrix (Fin n → s) (Fin n → s) ℂ) :
    Matrix (Fin j → s) (Fin j → s) ℂ :=
  fun x y => ∑ z : Fin (n - j) → s, X (glue x z) (glue y z)

/-- Sec. VIII A, Eq. (8.2): a **quantum source** on `H_s = ℂ^s`: density operators `ρ_s^n` on
`H_s^{⊗n}` for `n ≥ 1`, consistent under partial traces (the value at `n = 0` is unused). -/
structure QuantumSource (s : Type) [Fintype s] [DecidableEq s] where
  /-- `ρ_s^n`, the state of `n` emissions. -/
  state : ∀ n : ℕ, Matrix (Fin n → s) (Fin n → s) ℂ
  /-- each `ρ_s^n` (`n ≥ 1`) is a density operator -/
  isDensity : ∀ n, 1 ≤ n → IsDensity (state n)
  /-- consistency (8.2): `tr_{j+1,…,n}(ρ_s^n) = ρ_s^j` for `1 ≤ j < n` -/
  consistent : ∀ j n, 1 ≤ j → j < n → ptraceTail (state n) = state j

/-- Sec. VIII A, Eq. (8.3): the **entropy rate** `S(Σ) = limsup_n S(ρ_s^n)/n`. -/
noncomputable def QuantumSource.entropyRate (src : QuantumSource s) : ℝ :=
  limsup (fun n : ℕ => entropy (src.state n) / n) atTop

/-- Sec. IX B, Eq. (9.11): `C_n = sup_{ρ, C} I(ρ, N^{⊗n} ∘ C)` over density operators `ρ` on
`H_s^{⊗n}` and trace-preserving encodings `C : H_s^{⊗n} → H_c^{⊗n}`. -/
noncomputable def capGeneralN (s : Type) [Fintype s] [DecidableEq s] (N : Op c o) (n : ℕ) : ℝ :=
  sSup {x | ∃ (ρ : Matrix (Fin n → s) (Fin n → s) ℂ) (C : Op (Fin n → s) (Fin n → c)),
    IsDensity ρ ∧ IsChannel C ∧ x = coherentInfo ρ (tensorPow n N ∘ C)}

/-- Sec. IX B, Eq. (9.12): the general-encoding bound `C(N) = lim_n C_n / n` (as `limsup`; the
statements prove convergence). -/
noncomputable def capGeneral (s : Type) [Fintype s] [DecidableEq s] (N : Op c o) : ℝ :=
  limsup (fun n : ℕ => capGeneralN s N n / n) atTop

/-- Sec. IX A, Eq. (9.1): `C_n = sup_ρ I(ρ, N^{⊗n})` over density operators `ρ` on `H_c^{⊗n}`
(unitary encodings). -/
noncomputable def capUnitaryN (N : Op c o) (n : ℕ) : ℝ :=
  sSup {x | ∃ ρ : Matrix (Fin n → c) (Fin n → c) ℂ, IsDensity ρ ∧ x = coherentInfo ρ (tensorPow n N)}

/-- Sec. IX A, Eq. (9.2): the unitary-encoding bound `C(N) = lim_n C_n / n` (as `limsup`; the
statements prove convergence). -/
noncomputable def capUnitary (N : Op c o) : ℝ :=
  limsup (fun n : ℕ => capUnitaryN N n / n) atTop

variable {M : Type} [Fintype M] [DecidableEq M]

/-- Sec. XI, (11.21): the operation `N_{m⃗} = N_{m₁} ⊗ ⋯ ⊗ N_{mₙ}` of a measurement record
`m⃗ ∈ M^n`. -/
noncomputable def recordOp {n : ℕ} (N : M → Op c o) (m : Fin n → M) : Op (Fin n → c) (Fin n → o) :=
  piTensorOp (fun i => N (m i))

/-- Sec. XI, (11.13), (11.21): the average coherent information
`Σ_{m⃗} tr((N_{m⃗} ∘ C)(ρ)) I(ρ, N_{m⃗} ∘ C)` (a zero-trace term contributes `0`). -/
noncomputable def avgCoherentInfo {n : ℕ} (N : M → Op c o)
    (ρ : Matrix (Fin n → s) (Fin n → s) ℂ) (C : Op (Fin n → s) (Fin n → c)) : ℝ :=
  ∑ m : Fin n → M, (Matrix.trace ((recordOp N m ∘ C) ρ)).re * coherentInfo ρ (recordOp N m ∘ C)

/-- Sec. XI A, Eq. (11.21): `C_n({N_m}) = sup_{C, ρ} Σ_{m⃗} tr((N_{m⃗} ∘ C)(ρ)) I(ρ, N_{m⃗} ∘ C)`
over density operators `ρ` on `H_s^{⊗n}` and trace-preserving `C : H_s^{⊗n} → H_c^{⊗n}`. -/
noncomputable def obsCapN (s : Type) [Fintype s] [DecidableEq s] (N : M → Op c o) (n : ℕ) : ℝ :=
  sSup {x | ∃ (ρ : Matrix (Fin n → s) (Fin n → s) ℂ) (C : Op (Fin n → s) (Fin n → c)),
    IsDensity ρ ∧ IsChannel C ∧ x = avgCoherentInfo N ρ C}

/-- Sec. XI A, Eq. (11.21): the observed-channel bound `C({N_m}) = lim_n C_n({N_m}) / n` (as
`limsup`; the statements prove convergence). -/
noncomputable def obsCap (s : Type) [Fintype s] [DecidableEq s] (N : M → Op c o) : ℝ :=
  limsup (fun n : ℕ => obsCapN s N n / n) atTop

/-- Sec. XI, (11.14): the total operation `T^n = Σ_{m⃗} D_{m⃗} ∘ N_{m⃗} ∘ C` of an observed
`n`-code: encoding `C`, one decoding `D_{m⃗}` per record `m⃗ ∈ M^n`. -/
noncomputable def observedCoding {n : ℕ} (N : M → Op c o) (C : Op (Fin n → s) (Fin n → c))
    (D : (Fin n → M) → Op (Fin n → o) (Fin n → s)) : Op (Fin n → s) (Fin n → s) :=
  ∑ m : Fin n → M, D m ∘ recordOp N m ∘ C

/-- Sec. XI A, Eq. (11.22): the **register map** `M(X) = Σ_m N_m(X) ⊗ |m⟩⟨m|` from `H_c` to
`H_o ⊗ ℂ^M`. -/
def registerMap (N : M → Op c o) : Op c (o × M) :=
  fun X p q => if p.2 = q.2 then N p.2 X p.1 q.1 else 0

end BNSNoisyChannel


