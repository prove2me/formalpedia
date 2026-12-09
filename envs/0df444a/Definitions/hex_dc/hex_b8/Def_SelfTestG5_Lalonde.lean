-- Prove2me | Definitions.hex_dc.hex_b8.Def_SelfTestG5_Lalonde
-- name    : SelfTestG5_Lalonde
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T03:36:23.079737+00:00
-- url     : https://prove2.me/theorems/dcb8fcad-e448-5c06-9508-2fdb8084d24c
-- title:
--   Lalonde's six-dimensional game in the rotated coordinates (A.4)–(A.5) and the old-answer sets of Table 3
-- statement:
--   In the coordinates $e_0,\dots,e_5$ of (A.4), $D_6=\mathrm{diag}(2,2,2,2,1,1)$, and Lalonde's seven bases have the representatives (A.5), in their original answer order:
--   $\mathcal U^{(6)}_0=(e_0-e_1,e_0+e_1,e_2-e_3,e_2+e_3,e_4,e_5)$, $\mathcal U^{(6)}_1=(e_4,e_5,e_0-e_2,e_0+e_2,e_1-e_3,e_1+e_3)$, $\mathcal U^{(6)}_2=(e_1-e_2,e_1+e_2,e_0-e_4,e_0+e_4,e_3-e_5,e_3+e_5)$, $\mathcal U^{(6)}_3=(e_0-e_3,e_0+e_3,e_2-e_4,e_2+e_4,e_1-e_5,e_1+e_5)$, $\mathcal V^{(6)}_0=(e_0,\dots,e_5)$, $\mathcal V^{(6)}_1=(c_0,c_1,h+e_4,h-e_4,h'+e_5,h'-e_5)$, $\mathcal V^{(6)}_2=(d_0,d_1,k+e_4,k-e_4,k'+e_5,k'-e_5)$, the vectors of (A.2) embedded with zero final coordinates; every displayed vector is normalized separately. Lalonde's predicate is $w_6(x,y,\alpha,\beta)=1$ iff $u^{(6)\mathsf T}_{x\alpha}D_6v^{(6)}_{y\beta}\neq0$. Table 3 gives the old answers contributing to each new answer: Alice $x=0$: $\{0\},\{1\},\{2\},\{3\},\{4\}$; $x=1$: $\{0\},\{2\},\{3\},\{4\},\{5\}$; $x=2,3$: $\{0\},\{1\},\{2\},\{3\},\{4,5\}$; Bob $y=0$: $\{0\},\dots,\{4\}$; $y=1,2$: $\{0\},\{1\},\{2\},\{3\},\{4,5\}$.
--
--   **Formalization Note** The predicate is taken in the rotated coordinates of (A.4)–(A.5), where the paper states Lalonde's bases; the rotation from [6, Appendix A] is quoted, not formalized.
-- source:
--   R. Chen, Robust self-testing of nonmaximal entanglement from a reduced inner product game, arXiv:2609.24349v1, Appendix A.2, Eqs. (A.4)–(A.5), p. 12; Table 3, p. 13

import Mathlib
import Definitions.hex_ad.hex_47.Def_SelfTestG5_Game

/-!
# Lalonde's six-dimensional game in the rotated coordinates, and Table 3

R. Chen, arXiv:2609.24349v1, Appendix A.2, Eqs. (A.4)–(A.5) (p. 12) and Table 3 (p. 13).

* `D6 = diag(2, 2, 2, 2, 1, 1)` (A.4).
* The representatives `U^(6)_x`, `V^(6)_y` of Lalonde's seven bases in the coordinates
  `e0, …, e5` of (A.4) (A.5), in their original answer order; the vectors of (A.2) are embedded in
  `ℝ⁶` with zero last two coordinates. Every displayed vector is normalized separately.
* `w6(x, y, α, β) = 1` iff `u6_xαᵀ D6 v6_yβ ≠ 0` (Lalonde's predicate, in these coordinates).
* `F^A_x(a)`, `F^B_y(b)`: the old answer labels contributing to each reduced answer (Table 3).
-/

open Matrix

namespace SelfTestG5

noncomputable section

/-- The standard basis vector `e_i` of `ℝ⁶`. -/
def e6 (i : Fin 6) : Fin 6 → ℝ := Pi.single i 1

/-- Embed a vector of the first four coordinates into `ℝ⁶`. -/
def emb6 (w : Fin 4 → ℝ) : Fin 6 → ℝ := fun i => if h : i.val < 4 then w ⟨i.val, h⟩ else 0

/-- `D6 = diag(2, 2, 2, 2, 1, 1)` (A.4). -/
def D6 : Matrix (Fin 6) (Fin 6) ℝ := Matrix.diagonal ![2, 2, 2, 2, 1, 1]

/-- Alice's representatives `U^(6)_0, …, U^(6)_3` of (A.5), before normalization. -/
def aliceRaw6 : Fin 4 → Fin 6 → (Fin 6 → ℝ) :=
  ![![e6 0 - e6 1, e6 0 + e6 1, e6 2 - e6 3, e6 2 + e6 3, e6 4, e6 5],
    ![e6 4, e6 5, e6 0 - e6 2, e6 0 + e6 2, e6 1 - e6 3, e6 1 + e6 3],
    ![e6 1 - e6 2, e6 1 + e6 2, e6 0 - e6 4, e6 0 + e6 4, e6 3 - e6 5, e6 3 + e6 5],
    ![e6 0 - e6 3, e6 0 + e6 3, e6 2 - e6 4, e6 2 + e6 4, e6 1 - e6 5, e6 1 + e6 5]]

/-- Bob's representatives `V^(6)_0, …, V^(6)_2` of (A.5), before normalization. -/
def bobRaw6 : Fin 3 → Fin 6 → (Fin 6 → ℝ) :=
  ![![e6 0, e6 1, e6 2, e6 3, e6 4, e6 5],
    ![emb6 c0v, emb6 c1v, emb6 hv + e6 4, emb6 hv - e6 4, emb6 hpv + e6 5, emb6 hpv - e6 5],
    ![emb6 d0v, emb6 d1v, emb6 kv + e6 4, emb6 kv - e6 4, emb6 kpv + e6 5, emb6 kpv - e6 5]]

/-- Lalonde's predicate in the coordinates of (A.4)–(A.5): `w6(x, y, α, β) = 1` iff
`u6_xαᵀ D6 v6_yβ ≠ 0` for the normalized representatives. -/
def win6 (x : Fin 4) (y : Fin 3) (α β : Fin 6) : Prop :=
  normalize (aliceRaw6 x α) ⬝ᵥ (D6 *ᵥ normalize (bobRaw6 y β)) ≠ 0

/-- Table 3, Alice: `F^A_x(a)`, the old answers contributing to the reduced answer `a`. -/
def FA : Fin 4 → Fin 5 → Finset (Fin 6) :=
  ![![{0}, {1}, {2}, {3}, {4}],
    ![{0}, {2}, {3}, {4}, {5}],
    ![{0}, {1}, {2}, {3}, {4, 5}],
    ![{0}, {1}, {2}, {3}, {4, 5}]]

/-- Table 3, Bob: `F^B_y(b)`, the old answers contributing to the reduced answer `b`. -/
def FB : Fin 3 → Fin 5 → Finset (Fin 6) :=
  ![![{0}, {1}, {2}, {3}, {4}],
    ![{0}, {1}, {2}, {3}, {4, 5}],
    ![{0}, {1}, {2}, {3}, {4, 5}]]

end

end SelfTestG5


