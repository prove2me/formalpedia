-- Prove2me | Definitions.hex_f6.hex_84.Def_LeungSmithContinuity_Erasure
-- name    : LeungSmithContinuity_Erasure
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:14.594709+00:00
-- url     : https://prove2.me/theorems/f68495a6-b7aa-55e9-b640-173b8ba30664
-- title:
--   The qubit erasure channel $\mathcal E_p(\rho)=(1-p)\rho+p|2\rangle\langle2|$ (Sec. VI.B)
-- statement:
--   For $p\in[0,1]$ the **erasure channel** $\mathcal E_p$ maps qubit operators to qutrit operators by
--   $$\mathcal E_p(X)=(1-p)\,X\oplus0+p\,\mathrm{Tr}(X)\,|2\rangle\langle2|,$$
--   the qubit being embedded as $\mathrm{span}\{|0\rangle,|1\rangle\}$ and $|2\rangle$ being the erasure flag. Its Kraus operators are $\sqrt{1-p}\,\iota$ ($\iota:\mathbb C^2\to\mathbb C^3$ the inclusion) and $\sqrt p\,|2\rangle\langle j|$, $j=0,1$.
--
--   **Formalization Note.** The paper writes $\mathcal E_p(\rho)=(1-p)\rho+p|2\rangle\langle2|$ on states; the linear extension carries the factor $\mathrm{Tr}(X)$. To have a channel for every real $p$, the parameter is clamped to $[0,1]$; on $[0,1]$ nothing changes.
-- source:
--   Leung, Smith, Continuity of quantum channel capacities, arXiv:0810.4931v2, Sec. VI.B, p. 10

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel

/-!
# The qubit erasure channel `E_p` (Sec. VI.B)

Leung, Smith, *Continuity of quantum channel capacities*, arXiv:0810.4931v2, Sec. VI.B, p. 10:
"The erasure channel of erasure probability `p` acts on qubit states as follows:
`E_p(ρ) = (1 − p)ρ + p|2⟩⟨2|`, where `|2⟩` can be view as an error symbol."

Input: a qubit (`Fin 2`); output: a qutrit (`Fin 3`), the qubit embedded as `span{|0⟩, |1⟩}` and
`|2⟩` the erasure flag. The map is extended linearly, `E_p(X) = (1 − p) X ⊕ 0 + p Tr(X) |2⟩⟨2|`
(on states `Tr ρ = 1`). Kraus operators: `√(1 − p) ι` (`ι` the inclusion `ℂ² → ℂ³`) and
`√p |2⟩⟨j|`, `j = 0, 1`. The family is used for `p ∈ [0, 1]`; to give a channel for every real `p`
the parameter is clamped to `[0, 1]` (this changes nothing on `[0, 1]`).
-/

open Matrix

namespace LeungSmithContinuity

/-- The parameter `p` clamped to `[0, 1]` (equal to `p` for `p ∈ [0, 1]`). -/
noncomputable def clampUnit (p : ℝ) : ℝ := max 0 (min p 1)

lemma clampUnit_nonneg (p : ℝ) : 0 ≤ clampUnit p := le_max_left _ _

lemma clampUnit_le_one (p : ℝ) : clampUnit p ≤ 1 :=
  max_le zero_le_one (min_le_right _ _)

/-- Kraus operators of `E_p`: index `0` is `√(1 − p) ι`, index `j + 1` (`j = 0, 1`) is
`√p |2⟩⟨j|`. -/
noncomputable def erasureKraus (p : ℝ) : Fin 3 → Matrix (Fin 3) (Fin 2) ℂ := fun l =>
  Matrix.of fun i j =>
    if l = 0 then (if i.val = j.val then (Real.sqrt (1 - clampUnit p) : ℂ) else 0)
    else if i = 2 ∧ l.val = j.val + 1 then (Real.sqrt (clampUnit p) : ℂ) else 0

lemma erasureKraus_complete (p : ℝ) :
    ∑ l, (erasureKraus p l)ᴴ * erasureKraus p l = 1 := by
  have h1 : (Real.sqrt (1 - clampUnit p) : ℂ) * (Real.sqrt (1 - clampUnit p) : ℂ) =
      ((1 - clampUnit p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith [clampUnit_le_one p])]
  have h2 : (Real.sqrt (clampUnit p) : ℂ) * (Real.sqrt (clampUnit p) : ℂ) =
      ((clampUnit p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (clampUnit_nonneg p)]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [erasureKraus, Matrix.mul_apply, Fin.sum_univ_three, h1, h2]

/-- The erasure channel `E_p : qubit → qutrit`, `E_p(X) = (1 − p) X ⊕ 0 + p Tr(X) |2⟩⟨2|`, for
`p ∈ [0, 1]` (parameter clamped to `[0, 1]` outside). -/
noncomputable def erasureChannel (p : ℝ) : WildeQIT.QChannel (Fin 2) (Fin 3) where
  ι := Fin 3
  K := erasureKraus p
  complete := erasureKraus_complete p

end LeungSmithContinuity


