-- Prove2me | Definitions.hex_16.hex_2b.Def_RainsStrongConverse_Codes
-- name    : RainsStrongConverse_Codes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:38.677452+00:00
-- url     : https://prove2.me/theorems/162b7612-8f4e-576f-9651-6799d04f94fd
-- title:
--   Entanglement generation codes (CPPP assisted and unassisted), fidelity $F(\mathcal C,\mathcal N)$, achievable and strong converse rates, $Q$, $Q_{pp}$, $Q^\dagger$, $Q^\dagger_{pp}$
-- statement:
--   * An **EG code** (12) for a channel $\mathcal N_{A\to B}$ is $\mathcal C=(M,\mathcal E,\mathcal D)$: the size $|\mathcal C|=M\ge1$, auxiliary systems $\tilde A=\mathbb C^{t_a}$, $\tilde B=\mathbb C^{t_b}$ of arbitrary dimensions chosen by the code, $\hat A\cong\hat B\cong\mathbb C^M$, an encoder $\mathcal E_{A_0B_0\to\tilde AA\tilde B}$ from trivial systems $A_0\cong B_0\cong\mathbb C$ (bipartition $\tilde AA:\tilde B$), and a decoder $\mathcal D_{\tilde AB\tilde B\to\hat A\hat B}$ (bipartitions $\tilde A:B\tilde B$ and $\hat A:\hat B$).
--   * The code is **CPPP assisted** if $\mathcal E$ and $\mathcal D$ are LOCC for these bipartitions, and **unassisted** if they are LO.
--   * **Fidelity** (14): $F(\mathcal C,\mathcal N)=\langle\Phi_M|\omega_{\hat A\hat B}|\Phi_M\rangle$, $\omega=\mathcal D((\mathrm{id}_{\tilde A}\otimes\mathcal N\otimes\mathrm{id}_{\tilde B})(\rho_{\tilde AA\tilde B}))$ with $\rho_{\tilde AA\tilde B}=\mathcal E(1)$ the prepared state (13) and $\Phi_M$ the fixed maximally entangled vector of Schmidt rank $M$.
--   * A **code sequence** for $\mathcal N$ is a family $(\mathcal C_n)_n$, $\mathcal C_n$ an EG code for $\mathcal N^{\otimes n}$; its **rate** is $\liminf_{n\to\infty}\frac1n\log|\mathcal C_n|$ (an extended real).
--   * A real $r$ is an **achievable rate** (15)-(16) for a code class if some code sequence of the class has rate $\ge r$ and $F(\mathcal C_n,\mathcal N^{\otimes n})\to1$; it is a **strong converse rate** (17) if every code sequence of the class with rate $>r$ has $F(\mathcal C_n,\mathcal N^{\otimes n})\to0$.
--   * $Q(\mathcal N)$ and $Q_{pp}(\mathcal N)$ are the suprema of the unassisted, resp. CPPP assisted, achievable rates; $Q^\dagger(\mathcal N)$ and $Q^\dagger_{pp}(\mathcal N)$ are the infima of the unassisted, resp. CPPP assisted, strong converse rates. All four are extended reals (the supremum of no rate is $-\infty$, the infimum of no rate is $+\infty$).
--
--   **Formalization Note** Code sequences are indexed by all $n\in\mathbb N$; the term $n=0$ (a code for the trivial channel $\mathcal N^{\otimes0}$) never affects a $\liminf$ or a limit, so the rates, the achievable and the strong converse rates are the paper's. Auxiliary systems are $\mathbb C^{t}$, $t\in\mathbb N$, which is every finite dimension. $\Phi_M$ is taken in the standard basis; any other fixed choice differs by a local unitary, which LO and LOCC decoders absorb.
-- source:
--   Tomamichel, Wilde, Winter, Strong Converse Rates for Quantum Communication, arXiv:1406.2946v4, Section II-B, Eqs. (12)-(19), p. 4

import Mathlib
import Definitions.hex_6f.hex_27.Def_RainsStrongConverse_Channels

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

noncomputable section

namespace RainsStrongConverse

/-!
# Entanglement generation codes, rates and capacities

Tomamichel, Wilde, Winter, arXiv:1406.2946v4, Section II-B, Eqs. (12)-(19), p. 4.

* An **EG code** `C = (M, E, D)` for a channel `N_{A→B}` (12): `M = |C| ≥ 1`; auxiliary systems
  `Ã = ℂ^{ta}`, `B̃ = ℂ^{tb}` of arbitrary (code-chosen) dimension; `Â = B̂ = ℂ^M`; an encoder
  `E : B(A₀B₀) → B(ÃAB̃)` from the trivial systems `A₀ = B₀ = ℂ` (index type `Unit`) with
  bipartition `ÃA : B̃`; and a decoder `D : B(ÃBB̃) → B(ÂB̂)` with bipartition `Ã : BB̃ → Â : B̂`.
* It is **CPPP assisted** if `E` and `D` are LOCC for these bipartitions, and **unassisted** if
  they are LO.
* The fidelity (14) is `F(C,N) = ⟨Φ_M| ω_{ÂB̂} |Φ_M⟩` with
  `ω = D((id_Ã ⊗ N ⊗ id_B̃)(ρ_{ÃAB̃}))`, `ρ_{ÃAB̃} = E(1)` the prepared state (13), and `Φ_M` the
  fixed maximally entangled vector of Schmidt rank `M` (standard basis).
* A code sequence is `C n`, an EG code for `N^{⊗n}`, `n ∈ ℕ`; its rate is
  `liminf_n (1/n) log₂ |C_n|` in `EReal` (the `n = 0` term never affects a `liminf` or a limit).
* `r ∈ ℝ` is **achievable** if some code sequence of the class has rate `≥ r` and fidelity `→ 1`
  ((15)-(16)); a **strong converse rate** if every code sequence of the class with rate `> r` has
  fidelity `→ 0` (17).
* `Q(N)`, `Q_pp(N)`: supremum of the (CPPP assisted) achievable rates; `Q†(N)`, `Q†_pp(N)`:
  infimum of the (CPPP assisted) strong converse rates, all in `EReal` (`sSup ∅ = ⊥`,
  `sInf ∅ = ⊤`).
-/

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- An entanglement generation code (12) for a channel from `ℂ^a` to `ℂ^b`. -/
structure EGCode (a b : Type) where
  /-- The size `|C| = M` (`Â ≅ B̂ ≅ ℂ^M`). -/
  M : ℕ
  M_pos : 0 < M
  /-- Dimension of Alice's auxiliary system `Ã`. -/
  ta : ℕ
  /-- Dimension of Bob's auxiliary system `B̃`. -/
  tb : ℕ
  /-- The encoder `E_{A₀B₀ → ÃAB̃}` (bipartition `ÃA : B̃`). -/
  enc : QMap (Unit × Unit) ((Fin ta × a) × Fin tb)
  /-- The decoder `D_{ÃBB̃ → ÂB̂}` (bipartitions `Ã : BB̃` and `Â : B̂`). -/
  dec : QMap (Fin ta × (b × Fin tb)) (Fin M × Fin M)

/-- The two code classes of the paper. -/
inductive Assistance
  /-- unassisted codes: `E`, `D` are LO -/
  | unassisted
  /-- classical pre- and post-processing (CPPP) assisted codes: `E`, `D` are LOCC -/
  | cppp

/-- The code is admissible for the class: LO encoder and decoder (unassisted) or LOCC encoder
and decoder (CPPP assisted), for the bipartitions `A₀:B₀ → ÃA:B̃` and `Ã:BB̃ → Â:B̂`. -/
def EGCode.Admissible (C : EGCode a b) : Assistance → Prop
  | .unassisted => IsLO C.enc ∧ IsLO C.dec
  | .cppp => IsLOCC Unit Unit (Fin C.ta × a) (Fin C.tb) C.enc ∧
      IsLOCC (Fin C.ta) (b × Fin C.tb) (Fin C.M) (Fin C.M) C.dec

/-- The fidelity (14) of the code `C` on the channel `N`:
`F(C,N) = ⟨Φ_M| D((id_Ã ⊗ N ⊗ id_B̃)(E(1))) |Φ_M⟩`. -/
def fidelity (C : EGCode a b) (N : QMap a b) : ℝ :=
  let ω := C.dec (midApply (r := Fin C.ta) (s := Fin C.tb) N (C.enc 1))
  (star (maxEntVec C.M) ⬝ᵥ (ω *ᵥ maxEntVec C.M)).re

/-- A code sequence for `N`: `C n` is an EG code for `N^{⊗n}`. -/
abbrev CodeSeq (a b : Type) := ∀ n : ℕ, EGCode (Fin n → a) (Fin n → b)

/-- The rate of a code sequence, `liminf_{n→∞} (1/n) log₂ |C_n|`, in `EReal`. -/
def codeRate (C : CodeSeq a b) : EReal :=
  liminf (fun n : ℕ => ((Real.logb 2 (C n).M / n : ℝ) : EReal)) atTop

/-- The fidelity sequence `F(C_n, N^{⊗n})`. -/
def fidSeq (C : CodeSeq a b) (N : QMap a b) (n : ℕ) : ℝ :=
  fidelity (C n) (tensorPow N n)

/-- `r` is an achievable rate ((15)-(16)) for codes of class `κ`. -/
def IsAchievableRate (κ : Assistance) (N : QMap a b) (r : ℝ) : Prop :=
  ∃ C : CodeSeq a b, (∀ n, (C n).Admissible κ) ∧ (r : EReal) ≤ codeRate C ∧
    Tendsto (fidSeq C N) atTop (𝓝 1)

/-- `r` is a strong converse rate (17) for codes of class `κ`. -/
def IsStrongConverseRate (κ : Assistance) (N : QMap a b) (r : ℝ) : Prop :=
  ∀ C : CodeSeq a b, (∀ n, (C n).Admissible κ) → (r : EReal) < codeRate C →
    Tendsto (fidSeq C N) atTop (𝓝 0)

/-- Capacity: the supremum (in `EReal`) of the achievable rates of class `κ`. -/
def capacity (κ : Assistance) (N : QMap a b) : EReal :=
  sSup ((fun r : ℝ => (r : EReal)) '' {r | IsAchievableRate κ N r})

/-- Strong converse capacity: the infimum (in `EReal`) of the strong converse rates of class `κ`. -/
def strongConverseCapacity (κ : Assistance) (N : QMap a b) : EReal :=
  sInf ((fun r : ℝ => (r : EReal)) '' {r | IsStrongConverseRate κ N r})

/-- The quantum capacity `Q(N)`. -/
def Q (N : QMap a b) : EReal := capacity .unassisted N

/-- The CPPP assisted quantum capacity `Q_pp(N)`. -/
def Qpp (N : QMap a b) : EReal := capacity .cppp N

/-- The strong converse quantum capacity `Q†(N)`. -/
def Qdag (N : QMap a b) : EReal := strongConverseCapacity .unassisted N

/-- The CPPP assisted strong converse quantum capacity `Q†_pp(N)`. -/
def Qdagpp (N : QMap a b) : EReal := strongConverseCapacity .cppp N

end RainsStrongConverse


