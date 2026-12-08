-- Prove2me | Definitions.hex_74.hex_86.Def_SharpQCap_Codes
-- name    : SharpQCap_Codes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:10:53.902377+00:00
-- url     : https://prove2.me/theorems/7486c392-3cb9-5fdf-b9f8-4c6f69bfef13
-- title:
--   Entanglement-generation codes, generalized Bell-target schemes, $F_n$, $\varepsilon_n$, $r_n$, $N_E$, and the capacities $Q_\varepsilon$, $Q$, $Q^\dagger$, $Q_{\exp}^{(\dagger)}$
-- statement:
--   Let $\mathcal N:A'\to B$ be a channel and $|\Phi_M\rangle=M^{-1/2}\sum_{i=1}^M|i\rangle_R|i\rangle_S$, $\Phi_M=|\Phi_M\rangle\langle\Phi_M|$ (Eq. (7)).
--
--   1. A **generalized $(n,M)$ Bell-target scheme** is a state $\rho$ on $R\otimes A'^{\otimes n}$ with $|R|=M$ (arbitrary marginal on $R$) and a decoder channel $\mathcal D_n:B^{\otimes n}\to\hat S$, $|\hat S|=M$. Its fidelity is $F_n=\langle\Phi_M|(\mathrm{id}_R\otimes\mathcal D_n\circ\mathcal N^{\otimes n})(\rho)|\Phi_M\rangle$ (Eq. (10)) and its error is $\varepsilon_n=\sqrt{1-F_n}$.
--   2. An **$(n,M)$ entanglement-generation code** is an encoder $\mathcal E_n:S\to A'^{\otimes n}$ and a decoder $\mathcal D_n:B^{\otimes n}\to\hat S$; its fidelity is that of the scheme with $\rho=(\mathrm{id}_R\otimes\mathcal E_n)(\Phi_M)$ (Eqs. (8)–(9)). A code sequence has one $(n,M_n)$ code for each $n$; its rate is $r_n=\frac1n\log_2M_n$ (Eq. (11)).
--   3. $Q_\varepsilon(\mathcal N)=\sup\{\liminf_nr_n:\limsup_n\varepsilon_n\le\varepsilon\}$ over code sequences (Eq. (12)); $Q(\mathcal N)=Q_0(\mathcal N)$; $Q^\dagger(\mathcal N)=\sup_{0\le\varepsilon<1}Q_\varepsilon(\mathcal N)$.
--   4. $r\in\mathbb R$ is an **exponential strong-converse rate** if for every $r'>r$ there is $\gamma>0$ such that every code sequence with $\liminf_nr_n\ge r'$ has $F_n\le2^{-\gamma n}$ for all large $n$ (Eq. (13)); $Q_{\exp}^{(\dagger)}(\mathcal N)$ is the infimum of such $r$.
--   5. $N_E(n,\varepsilon\mid\mathcal N)$ is the largest $M\ge1$ for which some generalized $(n,M)$ scheme has error $\sqrt{1-F_n}\le\varepsilon$.
--
--   **Formalization Note.** The capacities, and the $\liminf$/$\limsup$ of the real sequences $r_n$, $\varepsilon_n$, are taken in the extended reals (`EReal`), where suprema and infima carry no junk value: $Q_{\exp}^{(\dagger)}=+\infty$ if there is no exponential strong-converse rate. A code sequence carries a code for every $n\in\mathbb N$, including the immaterial $n=0$. $N_E$ is a supremum in $\mathbb N$; for $\varepsilon<1$ its set is bounded (Lemma S5 gives $F\le|B|^n/M$), so it is the true maximum when the set is nonempty, which it is for $\varepsilon\ge0$ ($M=1$ has $F=1$). $\langle\Phi_M|\omega|\Phi_M\rangle$ is taken as a real part (it is real for Hermitian $\omega$).
-- source:
--   Kondra, Brinster, Kampermann, Bruß, Wyderka, Sharp Quantum Capacity Thresholds, arXiv:2608.01308v1, Sec. II.B–II.C, Eqs. (7)–(13), pp. 3–4

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels

/-!
# Codes, Bell-target schemes, fidelity, error, rate, `N_E`, and the capacities `Q_ε`, `Q`, `Q†`,
# `Q_exp(†)`

Kondra, Brinster, Kampermann, Bruß, Wyderka, arXiv:2608.01308v1, Sec. II.B–II.C, pp. 3–4.

* (7) `Φ_M := |Φ_M⟩⟨Φ_M|`, `|Φ_M⟩ := M^{-1/2} ∑ᵢ |i⟩_R |i⟩_S`.
* "An `(n, M)` entanglement-generation code for `N : A′ → B` consists of an encoder
  `E_n : S → A′ⁿ` and a decoder `D_n : Bⁿ → Ŝ`. … the final state is
  `ω = (id_R ⊗ D_n ∘ N^{⊗n} ∘ E_n)(Φ_M)` (8)."
* "A generalized `(n, M)` Bell-target scheme is a pair `(ρ_{RA′ⁿ}, D_n)` consisting of an
  arbitrary state on `RA′ⁿ` with `|R| = M`, together with a decoder `D_n : Bⁿ → Ŝ`; the figure of
  merit is still the overlap of the output with `Φ_{RŜ}` … Standard codes are the special case
  (9)" (`ρ = (id_R ⊗ E_n)(Φ_M)`).
* (10) `F_n := Tr[Φ_{RŜ} ω]`; error `ε_n := √(1 − F_n)`; (11) `r_n := (1/n) log M_n`.
* "`N_E(n, ε | N)` denotes the largest code dimension `M` for which some generalized `(n, M)`
  Bell-target scheme achieves purified-distance error at most `ε`."
* (12) "`Q_ε(N) := sup{lim inf r_n : lim sup ε_n ≤ ε}`, the supremum running over sequences of
  standard entanglement-generation codes; the usual capacity is `Q(N) = Q_0(N)`, and the
  strong-converse capacity is `Q†(N) := sup_{0≤ε<1} Q_ε(N)`."
* (13) "A number `r` is an exponential strong-converse rate for `N` if for every `r′ > r` there
  is a `γ > 0` such that every sequence of codes with `lim inf_n r_n ≥ r′` obeys `F_n ≤ 2^{−γn}`
  for all large enough `n`, and `Q_exp(†)(N)` is the infimum of such `r`."

`log` is base 2 (`Real.logb 2`). Capacities take values in `EReal`: `sSup`/`sInf` there are the
true extended-real suprema and infima (no junk value); `lim inf`/`lim sup` of the real sequences
`r_n`, `ε_n` are taken in `EReal` as well. A code sequence carries one code for every `n : ℕ`
(including the immaterial `n = 0`); only the tail matters for `lim inf`, `lim sup` and "for all
large enough `n`".
-/

open Matrix Filter

namespace SharpQCap

open WildeQIT

/-- The vector `|Φ_M⟩ = M^{-1/2} ∑ᵢ |i⟩_R |i⟩_S` on `R ⊗ S` (both indexed by `Fin M`). -/
noncomputable def bellVec (M : ℕ) : Fin M × Fin M → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt M)⁻¹ : ℝ) else 0

/-- `Φ_M = |Φ_M⟩⟨Φ_M|` (Eq. (7)). -/
noncomputable def bellState (M : ℕ) : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ :=
  vecMulVec (bellVec M) (star (bellVec M))

/-- The Bell overlap `⟨Φ_M| ω |Φ_M⟩ = Tr[Φ_M ω]` (real part; it is real for Hermitian `ω`). -/
noncomputable def bellOverlap (M : ℕ) (ω : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ) : ℝ :=
  (star (bellVec M) ⬝ᵥ (ω *ᵥ bellVec M)).re

section

variable {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]

/-- The fidelity `Tr[Φ_{RŜ} (id_R ⊗ D ∘ N^{⊗n})(ρ)]` of an input operator `ρ` on `R ⊗ A′^{⊗n}`
(`|R| = M`) and a decoder `D : B^{⊗n} → Ŝ` (`|Ŝ| = M`). -/
noncomputable def schemeFidelity (N : QChannel A' B) (n M : ℕ)
    (ρ : Matrix (Fin M × (Fin n → A')) (Fin M × (Fin n → A')) ℂ)
    (D : QChannel (Fin n → B) (Fin M)) : ℝ :=
  bellOverlap M (refApply D (Fin M) (refPowApply N n (Fin M) ρ))

/-- A **generalized `(n, M)` Bell-target scheme** for `N` (Sec. II.B, after Morgan–Winter): an
arbitrary state `ρ` on `R ⊗ A′^{⊗n}` with `|R| = M` (its marginal on `R` is arbitrary) and an
arbitrary decoder channel `D : B^{⊗n} → Ŝ`, `|Ŝ| = M`. (For `M = 0` there is no state, so every
scheme has `M ≥ 1`.) -/
structure BellScheme (N : QChannel A' B) (n M : ℕ) where
  /-- The input state `ρ_{RA′ⁿ}`. -/
  ρ : Matrix (Fin M × (Fin n → A')) (Fin M × (Fin n → A')) ℂ
  /-- `ρ` is a state. -/
  isDensity : IsDensityOperator ρ
  /-- The decoder `D_n : Bⁿ → Ŝ`. -/
  D : QChannel (Fin n → B) (Fin M)

/-- `F_n` of a scheme (Eq. (10)). -/
noncomputable def BellScheme.fidelity {N : QChannel A' B} {n M : ℕ} (S : BellScheme N n M) : ℝ :=
  schemeFidelity N n M S.ρ S.D

/-- The purified-distance error `ε_n = √(1 − F_n)` of a scheme. -/
noncomputable def BellScheme.error {N : QChannel A' B} {n M : ℕ} (S : BellScheme N n M) : ℝ :=
  Real.sqrt (1 - S.fidelity)

/-- An **`(n, M)` entanglement-generation code** (Eq. (8)): encoder `E_n : S → A′ⁿ` and decoder
`D_n : Bⁿ → Ŝ`, `|S| = |Ŝ| = M`. -/
structure EGCode (N : QChannel A' B) (n M : ℕ) where
  /-- The encoder `E_n : S → A′ⁿ`. -/
  E : QChannel (Fin M) (Fin n → A')
  /-- The decoder `D_n : Bⁿ → Ŝ`. -/
  D : QChannel (Fin n → B) (Fin M)

/-- `F_n` of a code: the fidelity of the scheme with input `ρ = (id_R ⊗ E_n)(Φ_M)` (Eq. (9)). -/
noncomputable def EGCode.fidelity {N : QChannel A' B} {n M : ℕ} (C : EGCode N n M) : ℝ :=
  schemeFidelity N n M (refApply C.E (Fin M) (bellState M)) C.D

/-- A sequence of standard entanglement-generation codes, one `(n, M_n)` code for each `n`. -/
structure CodeSeq (N : QChannel A' B) where
  /-- The code dimensions `M_n`. -/
  M : ℕ → ℕ
  /-- The `(n, M_n)` code. -/
  code : ∀ n, EGCode N n (M n)

/-- The rate `r_n = (1/n) log₂ M_n` (Eq. (11)). -/
noncomputable def CodeSeq.rate {N : QChannel A' B} (c : CodeSeq N) (n : ℕ) : ℝ :=
  Real.logb 2 (c.M n) / n

/-- `F_n` of the `n`-th code. -/
noncomputable def CodeSeq.fidelity {N : QChannel A' B} (c : CodeSeq N) (n : ℕ) : ℝ :=
  (c.code n).fidelity

/-- `ε_n = √(1 − F_n)` of the `n`-th code. -/
noncomputable def CodeSeq.error {N : QChannel A' B} (c : CodeSeq N) (n : ℕ) : ℝ :=
  Real.sqrt (1 - c.fidelity n)

/-- `lim inf_n r_n` in `EReal`. -/
noncomputable def CodeSeq.liminfRate {N : QChannel A' B} (c : CodeSeq N) : EReal :=
  liminf (fun n => ((c.rate n : ℝ) : EReal)) atTop

/-- `lim sup_n ε_n` in `EReal`. -/
noncomputable def CodeSeq.limsupError {N : QChannel A' B} (c : CodeSeq N) : EReal :=
  limsup (fun n => ((c.error n : ℝ) : EReal)) atTop

/-- **Fixed-error quantum capacity** (Eq. (12)):
`Q_ε(N) = sup{lim inf r_n : lim sup ε_n ≤ ε}` over sequences of standard codes (`EReal`). -/
noncomputable def Qeps (N : QChannel A' B) (ε : ℝ) : EReal :=
  sSup {x : EReal | ∃ c : CodeSeq N, c.limsupError ≤ (ε : EReal) ∧ x = c.liminfRate}

/-- The quantum capacity `Q(N) = Q_0(N)`. -/
noncomputable def Qcap (N : QChannel A' B) : EReal :=
  Qeps N 0

/-- The strong-converse capacity `Q†(N) = sup_{0 ≤ ε < 1} Q_ε(N)`. -/
noncomputable def Qdag (N : QChannel A' B) : EReal :=
  sSup {x : EReal | ∃ ε : ℝ, 0 ≤ ε ∧ ε < 1 ∧ x = Qeps N ε}

/-- **Exponential strong-converse rate** (Eq. (13)): for every `r′ > r` there is `γ > 0` such
that every code sequence with `lim inf_n r_n ≥ r′` has `F_n ≤ 2^{−γn}` for all large `n`. -/
def IsExpSCRate (N : QChannel A' B) (r : ℝ) : Prop :=
  ∀ r' : ℝ, r < r' → ∃ γ : ℝ, 0 < γ ∧ ∀ c : CodeSeq N, (r' : EReal) ≤ c.liminfRate →
    ∀ᶠ n in atTop, c.fidelity n ≤ (2 : ℝ) ^ (-(γ * n))

/-- `Q_exp(†)(N)`: the infimum (in `EReal`) of the exponential strong-converse rates. -/
noncomputable def Qexp (N : QChannel A' B) : EReal :=
  sInf {x : EReal | ∃ r : ℝ, IsExpSCRate N r ∧ x = (r : EReal)}

/-- `N_E(n, ε | N)`: the largest `M ≥ 1` for which some generalized `(n, M)` Bell-target scheme
for `N` has purified-distance error `√(1 − F) ≤ ε` (a supremum in `ℕ`). For `ε < 1` the set is
bounded (Lemma S5: `F ≤ |B|ⁿ/M`), so this is a true maximum whenever the set is nonempty; it is
nonempty for `ε ≥ 0` (`M = 1` has `F = 1`). -/
noncomputable def NE (N : QChannel A' B) (n : ℕ) (ε : ℝ) : ℕ :=
  sSup {M : ℕ | 1 ≤ M ∧ ∃ S : BellScheme N n M, S.error ≤ ε}

end

end SharpQCap


