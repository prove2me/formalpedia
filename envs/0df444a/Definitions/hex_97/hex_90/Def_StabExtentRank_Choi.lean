-- Prove2me | Definitions.hex_97.hex_90.Def_StabExtentRank_Choi
-- name    : StabExtentRank_Choi
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:42:25.993769+00:00
-- url     : https://prove2.me/theorems/9790dd49-0b4d-5de6-bd45-e11b423bd115
-- title:
--   Balanced cut, normalized Choi map $|A\rangle\rangle$, maximally entangled stabilizer states $M_n$, $\Lambda_M$ and the deficit $a(s)$
-- statement:
--   A vector $w\in\mathcal H_{2n}$ is split by the **balanced cut** into the first $n$ and the last $n$ qubits, $w=\sum_{x,y}w(x,y)|x,y\rangle$; $M_w=(w(x,y))_{x,y}$ is its coefficient matrix.
--
--   **Normalized Choi map** (eq. (4.1)). For $A\in M_N(\mathbb C)$,
--   $$|A\rangle\rangle=(A\otimes I)|\Phi_N\rangle,\qquad|\Phi_N\rangle=N^{-1/2}\sum_x|x,x\rangle,$$
--   so $|A\rangle\rangle(x,y)=A_{xy}/\sqrt N$ and $\||A\rangle\rangle\|^2=\|A\|_F^2/N$.
--
--   **Maximal entanglement and $\Lambda_M$** (Section 4.1). A state is maximally entangled across the cut when its reduced state on the first half is maximally mixed, $M_wM_w^\dagger=I/2^n$. $M_n\subseteq\mathrm{Stab}_{2n}$ is the set of stabilizer states maximally entangled across the cut, and
--   $$\Lambda_M(w)=\min\Big\{\sum_j|c_j|: w=\sum_jc_jm_j,\ m_j\in M_n\Big\}.$$
--
--   **Deficit** (Definition 4.1). For a normalized stabilizer state $s$ on $2n$ qubits with Schmidt rank $\mathrm{SR}(s)=\operatorname{rank}M_s$ across the cut,
--   $$a(s)=n-\log_2\mathrm{SR}(s),$$
--   the number of ebits missing from maximal entanglement.
--
--   These objects carry the Clifford rank–norm argument of Section 4.
--
--   **Formalization Note** A $2n$-qubit vector is a function on bit strings of length $n+n$, the first half being the coordinates $0,\dots,n-1$. $\Lambda_M$ is an infimum over all finite decompositions (attained, as the paper notes).
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Section 4.1, eqs. (4.1)-(4.2), p. 14; Definition 4.1, pp. 14-15

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic

/-!
The balanced cut, the normalized Choi map and the entanglement deficit of Sinha and Lovitz,
*Improved bounds on stabilizer extent and Clifford rank* (arXiv:2610.06819v1), Section 4.1-4.2,
pp. 14-15.

A vector on `2n` qubits is a `QState (n + n)`; the balanced cut is the first `n` qubits versus the
last `n` qubits, i.e. a bit string `w : Bits (n + n)` is `Fin.append x y` with `x, y : Bits n`.
-/

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

variable {n : ℕ}

/-- The first-half bits `x` of `w = (x, y) ∈ Bits (n + n)`. -/
def firstHalf (w : Bits (n + n)) : Bits n := fun i => w (Fin.castAdd n i)

/-- The second-half bits `y` of `w = (x, y) ∈ Bits (n + n)`. -/
def secondHalf (w : Bits (n + n)) : Bits n := fun i => w (Fin.natAdd n i)

/-- The normalized Choi map (eq. (4.1)): `|A⟩⟩ = (A ⊗ I)|Φ_N⟩` with
`|Φ_N⟩ = N^{-1/2} ∑ₓ |x, x⟩`, `N = 2^n`; its amplitude at `(x, y)` is `A x y / √N`. -/
noncomputable def choi (A : Op n) : QState (n + n) := fun w =>
  A (firstHalf w) (secondHalf w) / (Real.sqrt ((2 : ℝ) ^ n) : ℂ)

/-- The coefficient matrix `M_{x y} = w(x, y)` of a `2n`-qubit vector across the balanced cut. -/
def cutMatrix (w : QState (n + n)) : Op n := Matrix.of fun x y => w (Fin.append x y)

/-- Maximal entanglement across the balanced cut: the reduced state on the first `n` qubits,
`ρ_A = M M†`, is maximally mixed, `ρ_A = I / 2^n`. -/
def IsMaxEntangled (w : QState (n + n)) : Prop :=
  cutMatrix w * (cutMatrix w)ᴴ = ((2 : ℂ) ^ n)⁻¹ • (1 : Op n)

/-- The Schmidt rank `SR(w)` across the balanced cut: the rank of the coefficient matrix. -/
noncomputable def schmidtRank (w : QState (n + n)) : ℕ := (cutMatrix w).rank

/-- The entanglement deficit `a(s) = n - log₂ SR(s)` (Definition 4.1), for a normalized stabilizer
state `s` on `2n` qubits. -/
noncomputable def deficit (s : QState (n + n)) : ℝ := (n : ℝ) - Real.logb 2 (schmidtRank s)

/-- `M_n ⊆ Stab_{2n}`: the stabilizer states maximally entangled across the balanced cut
(Section 4.1). -/
def IsMaxEntStab (w : QState (n + n)) : Prop := IsStabilizerState w ∧ IsMaxEntangled w

/-- The coefficient norm `Λ_M(w)` (Section 4.1): the least `∑ⱼ |cⱼ|` over finite decompositions
`w = ∑ⱼ cⱼ mⱼ` into states `mⱼ ∈ M_n`. -/
noncomputable def lamM (w : QState (n + n)) : ℝ :=
  sInf {r : ℝ | ∃ (m : ℕ) (c : Fin m → ℂ) (s : Fin m → QState (n + n)),
    (∀ j, IsMaxEntStab (s j)) ∧ w = ∑ j, c j • s j ∧ r = ∑ j, ‖c j‖}

end StabExtentRank


