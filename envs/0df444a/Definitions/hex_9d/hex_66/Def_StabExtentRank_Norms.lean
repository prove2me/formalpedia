-- Prove2me | Definitions.hex_9d.hex_66.Def_StabExtentRank_Norms
-- name    : StabExtentRank_Norms
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:42:22.320719+00:00
-- url     : https://prove2.me/theorems/9d66f12a-1283-5c93-a187-1aea11ae8246
-- title:
--   Coefficient norms $\Lambda_S,\Lambda_C$, extent $\xi$, Clifford rank $\chi_C$, fidelity $F_S$, approximate rank $\chi_\delta$, bound functions $S,B$, stable rank
-- statement:
--   For a vector $v\in\mathcal H_n$ and an operator $A\in M_N(\mathbb C)$ (Definition 2.10):
--
--   1. the **stabilizer coefficient norm** $\Lambda_S(v)=\min\{\sum_i|c_i|: v=\sum_ic_is_i,\ s_i\in\mathrm{Stab}_n\}$, over finite decompositions with any number of terms, and the **stabilizer extent** $\xi(v)=\Lambda_S(v)^2$;
--   2. the **Clifford rank** $\chi_C(A)=\min\{k: A\in\operatorname{span}(C_1,\dots,C_k),\ C_i\in\mathrm{Cliff}_n\}$;
--   3. the **Clifford coefficient norm** $\Lambda_C(A)=\min\{\sum_j|c_j|: A=\sum_jc_jC_j,\ C_j\in\mathrm{Cliff}_n\}$.
--
--   The zero vector and operator have rank and norm zero. The **stabilizer fidelity** (Definition 2.12) is $F_S(v)=\max_{s\in\mathrm{Stab}_n}|\langle s,v\rangle|^2$ for any vector $v$, and the **approximate stabilizer rank** (Definition 2.14) of $\phi$ at Euclidean error $\delta$ is
--   $$\chi_\delta(\phi)=\min_{\|v-\phi\|\le\delta}\chi(v),$$
--   the approximating $v$ not necessarily normalized.
--
--   The **bound functions** of Corollary 3.6 and Definition 4.8 are $S(0)=B(0)=0$ and
--   $$S(k)=B(k)=2^{12\sqrt{k\log_2(2k)}}\qquad(k\ge1).$$
--   The **stable rank** (Definition 5.1) of $A\ne0$ is $\operatorname{sr}(A)=\|A\|_F^2/\|A\|_{\mathrm{op}}^2$. Finally $\phi^{\otimes n}$ is the $n$-fold tensor power of a one-qubit vector and $|T\rangle=(|0\rangle+e^{i\pi/4}|1\rangle)/\sqrt2$.
--
--   These quantities state every rank–extent and rank–norm bound of the mission.
--
--   **Formalization Note** $\Lambda_S$, $\Lambda_C$ are written as infima over all finite decompositions and $F_S$ as a supremum; the paper notes these are attained, and the sets are nonempty and bounded because stabilizer states (resp. Clifford unitaries) span the space. The approximate Clifford rank $\chi^F_{C,\delta}$ of Definition 2.14 (ii) is not used by any result of the mission and is not defined.
-- source:
--   Sinha and Lovitz, Improved bounds on stabilizer extent and Clifford rank, arXiv:2610.06819v1, Definitions 2.10, 2.12, 2.14, pp. 9-10; Corollary 3.6 p. 14; Definition 4.8 p. 18; Definition 5.1 p. 18; eq. (6.4) p. 21

import Mathlib
import Definitions.hex_93.hex_34.Def_StabilizerRank
import Definitions.hex_28.hex_73.Def_StabExtentRank_Basic

/-!
Coefficient norms, ranks and fidelities of Sinha and Lovitz, *Improved bounds on stabilizer extent
and Clifford rank* (arXiv:2610.06819v1), Section 2.2-2.3 (pp. 9-10), Corollary 3.6 (p. 14),
Definition 4.8 (p. 18), Definition 5.1 (p. 18) and Section 6 (p. 21):

* the stabilizer coefficient norm `Λ_S` and the stabilizer extent `ξ = Λ_S²`;
* the Clifford rank `χ_C` and the Clifford coefficient norm `Λ_C` of an arbitrary operator;
* the stabilizer fidelity `F_S` and the approximate stabilizer rank `χ_δ`;
* the bound functions `S` (Corollary 3.6) and `B` (Definition 4.8);
* the stable rank `sr`;
* tensor powers of a one-qubit state and the `T` state.
-/

open Matrix StabilizerRank
open scoped ComplexConjugate

namespace StabExtentRank

variable {n : ℕ}

/-- The stabilizer coefficient norm `Λ_S(v)` (Definition 2.10 (ii), eq. (2.3)): the least value of
`∑ᵢ |cᵢ|` over all finite decompositions `v = ∑ᵢ cᵢ sᵢ` into stabilizer states `sᵢ`, with any
number of terms. -/
noncomputable def lamS (v : QState n) : ℝ :=
  sInf {r : ℝ | ∃ (m : ℕ) (c : Fin m → ℂ) (s : Fin m → QState n),
    (∀ j, IsStabilizerState (s j)) ∧ v = ∑ j, c j • s j ∧ r = ∑ j, ‖c j‖}

/-- The stabilizer extent `ξ(v) = Λ_S(v)²` (Definition 2.10 (iii)). -/
noncomputable def extent (v : QState n) : ℝ := lamS v ^ 2

/-- The Clifford rank `χ_C(A)` (Definition 2.10 (iv), eq. (2.4)): the least `k` such that `A` is a
linear combination of `k` Clifford unitaries. -/
noncomputable def cliffRank (A : Op n) : ℕ :=
  sInf {k : ℕ | ∃ (c : Fin k → ℂ) (C : Fin k → Op n),
    (∀ j, IsCliffordUnitary (C j)) ∧ A = ∑ j, c j • C j}

/-- The Clifford coefficient norm `Λ_C(A)` (Definition 2.10 (v), eq. (2.5)): the least value of
`∑ⱼ |cⱼ|` over all finite decompositions `A = ∑ⱼ cⱼ Cⱼ` into Clifford unitaries. -/
noncomputable def lamC (A : Op n) : ℝ :=
  sInf {r : ℝ | ∃ (m : ℕ) (c : Fin m → ℂ) (C : Fin m → Op n),
    (∀ j, IsCliffordUnitary (C j)) ∧ A = ∑ j, c j • C j ∧ r = ∑ j, ‖c j‖}

/-- The stabilizer fidelity `F_S(v) = max_{s ∈ Stab_n} |⟨s, v⟩|²` (Definition 2.12), for any
vector `v`. -/
noncomputable def stabFid (v : QState n) : ℝ :=
  sSup {r : ℝ | ∃ s : QState n, IsStabilizerState s ∧ r = ‖inner s v‖ ^ 2}

/-- The approximate stabilizer rank `χ_δ(ϕ) = min_{‖v - ϕ‖ ≤ δ} χ(v)` (Definition 2.14 (i)); the
approximating vector `v` need not be normalized. -/
noncomputable def approxRank (δ : ℝ) (ϕ : QState n) : ℕ :=
  sInf {k : ℕ | ∃ v : QState n, vnorm (v - ϕ) ≤ δ ∧ stabRank v = k}

/-- The state bound function `S` of Corollary 3.6: `S(0) = 0` and
`S(k) = 2^{12 √(k log₂(2k))}` for `k ≥ 1`. -/
noncomputable def boundS (k : ℕ) : ℝ :=
  if k = 0 then 0 else (2 : ℝ) ^ (12 * Real.sqrt ((k : ℝ) * Real.logb 2 (2 * k)))

/-- The operator bound function `B` of Definition 4.8 (eq. (4.10)): `B(0) = 0` and
`B(k) = 2^{12 √(k log₂(2k))}` for `k ≥ 1`. -/
noncomputable def boundB (k : ℕ) : ℝ :=
  if k = 0 then 0 else (2 : ℝ) ^ (12 * Real.sqrt ((k : ℝ) * Real.logb 2 (2 * k)))

/-- The stable rank `sr(A) = ‖A‖_F² / ‖A‖_op²` (Definition 5.1), used for `A ≠ 0`. -/
noncomputable def stableRank (A : Op n) : ℝ := frobSq A / opNorm A ^ 2

/-- The tensor power `ϕ^{⊗n}` of a one-qubit vector `ϕ ∈ ℂ²`:
`(ϕ^{⊗n})(x) = ∏ᵢ ϕ(xᵢ)`. -/
def tensorPow (ϕ : QState 1) (n : ℕ) : QState n := fun x => ∏ i, ϕ (fun _ => x i)

/-- The magic state `|T⟩ = (|0⟩ + e^{iπ/4}|1⟩)/√2` (eq. (6.4)). -/
noncomputable def tState : QState 1 := fun x =>
  if x 0 then Complex.exp (Real.pi / 4 * Complex.I) / Real.sqrt 2 else 1 / Real.sqrt 2

end StabExtentRank


