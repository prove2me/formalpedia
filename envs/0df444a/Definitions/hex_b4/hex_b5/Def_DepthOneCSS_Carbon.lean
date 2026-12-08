-- Prove2me | Definitions.hex_b4.hex_b5.Def_DepthOneCSS_Carbon
-- name    : DepthOneCSS_Carbon
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:10:00.637092+00:00
-- url     : https://prove2.me/theorems/b4b59326-9b69-5971-9b2b-e8a700cf3085
-- title:
--   The frozen cube, the $[[4,0,2]]$ kernel, the Carbon code, their layers, and the Steane code
-- statement:
--   Frozen cube on qubits 1–8 (Eq. (7)) with logical basis $\bar X_1=X_1X_2X_5X_8$, $\bar X_2=X_1X_3X_4X_8$, $\bar Z_1=Z_2Z_3Z_5Z_8$, $\bar Z_2=Z_1Z_2Z_3Z_4$; the kernel $[[4,0,2]]$ on qubits 9–12 ($X_9X_{12},X_{10}X_{12},X_{11}X_{12},Z_9Z_{10}Z_{11}Z_{12}$); the coupling matrix (12 onto 1, 2; 11 onto 3, 4; 10 onto 5, 6; 9 onto 7, 8); the Carbon code of Eq. (4). Gates $S_a$ (phase $i^{x_a}$), $CS_{pq}$ ($i^{x_px_q}$), $CS^\dagger_{pq}$ ($(-i)^{x_px_q}$); the pair layer $\prod S_aCS^\dagger_{ab}$ and the triangle layer $\prod S_aCS^\dagger_{ab}CS^\dagger_{ac}CS_{bc}$ of Eq. (6), the triangle partition and the two phase exponents. The Steane code: qubits $1..7$ labelled by nonzero vectors of $\mathbb F_2^3$, $S_X=S_Z$ spanned by $\{i:\mu\cdot i=1\}$.
--
--   **Formalization Note** Encoding notes: qubits are finite types; a set of qubits is its indicator vector in 𝔽₂^qubits; distances are ℕ∞-valued with ∞ for an empty minimum.
-- source:
--   Dua, Holmes, Gullans, Albert, arXiv:2610.06730v1, Sec. III pp. 4-5 (Eqs. (4), (6), (7)); Appendix A 6 p. 18

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_7e.hex_7d.Def_DepthOneCSS_Operators
import Definitions.hex_bf.hex_64.Def_DepthOneCSS_Coupling

set_option autoImplicit false

/-!
The frozen cube, the `[[4,0,2]]` kernel and the Carbon code (Dua, Holmes, Gullans, Albert,
arXiv:2610.06730v1, Sec. III, pp. 4-5, Eqs. (4), (6), (7)), and the Steane code of the example
of Appendix A 6 (p. 18).

Qubits carry the paper's labels from one: index `i : Fin n` is qubit `i + 1`. The Carbon code
lives on `Fin 12` (qubits `1, …, 12`), the frozen cube on `Fin 8` (qubits `1, …, 8`) and the
kernel on `Fin 4` (qubits `9, …, 12`, index `j` is qubit `9 + j`).
-/

namespace DepthOneCSS

open Finset Matrix Complex

/-- The frozen cube `[[8,2,2]]` of Eq. (7): stabilizers `X1X3X5X7`, `X2X4X6X8`, `Z1Z6Z7Z8`,
`Z2Z5Z6Z7`, `Z3Z5Z6Z8`, `Z4Z5Z7Z8`. -/
def frozenCube : CSSCode (Fin 8) :=
  CSSCode.ofChecks [lab [1, 3, 5, 7], lab [2, 4, 6, 8]]
    [lab [1, 6, 7, 8], lab [2, 5, 6, 7], lab [3, 5, 6, 8], lab [4, 5, 7, 8]]

/-- Logical X supports of the frozen cube (p. 4): `X̄₁ = X1X2X5X8`, `X̄₂ = X1X3X4X8`. -/
def frozenXbar : Fin 2 → BVec (Fin 8) := ![lab [1, 2, 5, 8], lab [1, 3, 4, 8]]

/-- Logical Z supports of the frozen cube (p. 4): `Z̄₁ = Z2Z3Z5Z8`, `Z̄₂ = Z1Z2Z3Z4`. -/
def frozenZbar : Fin 2 → BVec (Fin 8) := ![lab [2, 3, 5, 8], lab [1, 2, 3, 4]]

/-- The kernel `[[4,0,2]]` on qubits `9, …, 12` (p. 5): stabilizers `X9X12`, `X10X12`, `X11X12`,
`Z9Z10Z11Z12` (index `j` is qubit `9 + j`). -/
def kernel402 : CSSCode (Fin 4) :=
  CSSCode.ofChecks [lab [1, 4], lab [2, 4], lab [3, 4]] [lab [1, 2, 3, 4]]

/-- The coupling of the Carbon code (p. 5): kernel qubit `12` controls CNOTs onto `1, 2`, `11`
onto `3, 4`, `10` onto `5, 6` and `9` onto `7, 8` (triangles `{1,2,12}`, `{3,4,11}`,
`{5,6,10}`, `{7,8,9}`). -/
def carbonM : Matrix (Fin 8) (Fin 4) (ZMod 2) :=
  Matrix.of fun i q =>
    if (i.val / 2 = 0 ∧ q.val = 3) ∨ (i.val / 2 = 1 ∧ q.val = 2) ∨
        (i.val / 2 = 2 ∧ q.val = 1) ∨ (i.val / 2 = 3 ∧ q.val = 0) then 1 else 0

/-- The Carbon code, Eq. (4). -/
def carbon : CSSCode (Fin 12) :=
  CSSCode.ofChecks
    [lab [1, 3, 5, 7], lab [2, 4, 6, 8], lab [1, 2, 7, 8, 9, 12], lab [1, 2, 5, 6, 10, 12],
      lab [1, 2, 3, 4, 11, 12]]
    [lab [1, 6, 7, 8, 10, 12], lab [2, 5, 6, 7, 9, 12], lab [3, 5, 6, 8, 9, 11],
      lab [4, 5, 7, 8, 10, 11], lab [9, 10, 11, 12]]

/-- A frozen-cube support placed on qubits `1, …, 8` of the Carbon code. -/
def toCarbon (v : BVec (Fin 8)) : BVec (Fin 12) :=
  fun i => if h : i.val < 8 then v ⟨i.val, h⟩ else 0

/-- `S_a`: phase `i^{x_a}`. -/
noncomputable def sGateOn {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι) : Op ι :=
  Matrix.diagonal fun x => I ^ (x a).val

/-- `CS_{pq}`: phase `i^{x_p x_q}`. -/
noncomputable def csGateOn {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι) : Op ι :=
  Matrix.diagonal fun x => I ^ ((x p).val * (x q).val)

/-- `CS†_{pq}`: phase `(-i)^{x_p x_q}`. -/
noncomputable def csDagGateOn {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι) : Op ι :=
  Matrix.diagonal fun x => (-I) ^ ((x p).val * (x q).val)

/-- The qubit with paper label `k` in `Fin n` (label `k` is index `k - 1`). -/
def qb (n k : ℕ) (h : k - 1 < n := by decide) : Fin n := ⟨k - 1, h⟩

/-- The pair layer of the frozen cube (p. 5): `S_a CS†_{ab}` on each pair `{a, b}` of
`{1,2}, {3,4}, {5,6}, {7,8}`. -/
noncomputable def frozenPairLayer : Op (Fin 8) :=
  (sGateOn (qb 8 1) * csDagGateOn (qb 8 1) (qb 8 2)) *
    (sGateOn (qb 8 3) * csDagGateOn (qb 8 3) (qb 8 4)) *
    (sGateOn (qb 8 5) * csDagGateOn (qb 8 5) (qb 8 6)) *
    (sGateOn (qb 8 7) * csDagGateOn (qb 8 7) (qb 8 8))

/-- The triangle gate `S_a CS†_{ab} CS†_{ac} CS_{bc}` of Eq. (6). -/
noncomputable def triangleGate (a b c : Fin 12) : Op (Fin 12) :=
  sGateOn a * csDagGateOn a b * csDagGateOn a c * csGateOn b c

/-- The non-Clifford layer of the Carbon code, Eq. (6): the triangle gate on `{1,2,12}`,
`{3,4,11}`, `{5,6,10}`, `{7,8,9}` (`c` the kernel qubit). -/
noncomputable def carbonLayer : Op (Fin 12) :=
  triangleGate (qb 12 1) (qb 12 2) (qb 12 12) * triangleGate (qb 12 3) (qb 12 4) (qb 12 11) *
    triangleGate (qb 12 5) (qb 12 6) (qb 12 10) * triangleGate (qb 12 7) (qb 12 8) (qb 12 9)

/-- The partition of the Carbon qubits into the four triangles (label = triangle number
`0, …, 3` for `{1,2,12}`, `{3,4,11}`, `{5,6,10}`, `{7,8,9}`). -/
def carbonTriangle (i : Fin 12) : Fin 4 :=
  if h : i.val < 8 then ⟨i.val / 2, by omega⟩ else ⟨11 - i.val, by omega⟩

/-- The phase exponent of the frozen-cube pair layer, `∑_{pairs} (s_a − s_a s_b)` (p. 5). -/
def pairExponent (s : BVec (Fin 8)) : ℤ :=
  ∑ p : Fin 4, (((s ⟨2 * p.val, by omega⟩).val : ℤ) -
    ((s ⟨2 * p.val, by omega⟩).val : ℤ) * ((s ⟨2 * p.val + 1, by omega⟩).val : ℤ))

/-- The phase exponent of the Carbon triangle layer on physical bits:
`∑_{triangles} (x_a − x_a x_b − x_a x_c + x_b x_c)` (Eq. (8)). -/
def triangleExponent (x : BVec (Fin 12)) : ℤ :=
  ∑ p : Fin 4,
    let a := ((x ⟨2 * p.val, by omega⟩).val : ℤ)
    let b := ((x ⟨2 * p.val + 1, by omega⟩).val : ℤ)
    let c := ((x ⟨11 - p.val, by omega⟩).val : ℤ)
    a - a * b - a * c + b * c

/-- The Steane code `[[7,1,3]]` (used in the example of Appendix A 6, p. 18): qubits
`i = 1, …, 7` labelled by the nonzero vectors of `𝔽₂³` (`i = i₁ + 2 i₂ + 4 i₃`),
`S_X = S_Z` spanned by the sets `{i : μ · i = 1}`. -/
def steane : CSSCode (Fin 7) :=
  let lbl : Fin 7 → Fin 3 → ZMod 2 := fun i j => (((i.val + 1) / 2 ^ j.val) % 2 : ℕ)
  let checks : List (BVec (Fin 7)) :=
    (List.finRange 3).map fun j => fun i => lbl i j
  CSSCode.ofChecks checks checks

end DepthOneCSS


