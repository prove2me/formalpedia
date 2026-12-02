-- Prove2me | solution 1 for OptimalSGD.LowerBound.eq_9
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-01T13:28:33.707357+00:00
-- url     : https://prove2.me/submissions/e7db2a4c-badc-4c14-8fe5-82a8a1468026

import Mathlib
import Definitions.hex_c8.hex_91.Def_UnderstandingML_Linear
import Definitions.hex_46.hex_d5.Def_OptimalSGD_LowerBound_Model

open OptimalSGD OptimalSGD.LowerBound
open UnderstandingML

variable {d : ℕ} [NeZero d]

/-- The first coordinate of the box projection is the clamp
`x ↦ max (−1) (min 1 x)` (the definition is coordinatewise). -/
theorem projFirst (v : Vec d) :
    boxProj (-1) 1 v 0 = max (-1) (min 1 (v 0)) := by
  simp [boxProj]

/-- The first coordinate of the (unprojected) SGD step on Example B: `oracleB w z`
differs from `w` only in coordinate 0, by the amount
`(z if w 0 ≥ 0 else −7)`, so
`(w − η • oracleB w z) 0 = (1 − η) w 0 − (z η if w 0 ≥ 0 else −7 η)`. -/
theorem firstCoordStep (w : Vec d) (η z : ℝ) :
    (w - η • oracleB w z) 0 =
      (1 - η) * w 0 - (if 0 ≤ w 0 then z * η else -7 * η) := by
  simp [oracleB]
  split_ifs <;> ring

/-- **Eq. (9)** (Rakhlin, Shamir, Sridharan, arXiv:1109.5647v7, App. B.5, p. 16). For SGD on
Example B with `η_t = c/t`, along every noise sequence, the first coordinate obeys
`w_{t+1,1} = Π_{[−1,1]}((1 − c/t) w_{t,1} − (Z_t c/t if w_{t,1} ≥ 0, −7c/t if w_{t,1} < 0))`.
Here index `k` of `runB` is the paper's `w_{k+1}`, so the paper's `t` is `k + 1` and the noise of
round `t` is `Z k`; `Π_{[−1,1]}(x) = max (−1) (min 1 x)`. -/
theorem solution (d : ℕ) [NeZero d] (c : ℝ) (w₁ : Vec d) (Z : ℕ → ℝ) (k : ℕ) :
    runB c w₁ Z (k + 1) 0 =
      max (-1) (min 1
        ((1 - c / ((k : ℝ) + 1)) * runB c w₁ Z k 0
          - (if 0 ≤ runB c w₁ Z k 0 then Z k * (c / ((k : ℝ) + 1))
              else -7 * c / ((k : ℝ) + 1)))) := by
  -- Unfold `runB` to the recursive case of `sgdRun` at `k + 1` (definitionally `A = A`)
  have hstep : runB c w₁ Z (k + 1) =
      boxProj (-1) 1 (runB c w₁ Z k - (c / ((k : ℝ) + 1)) • oracleB (runB c w₁ Z k) (Z k)) := by
    dsimp [runB, sgdRun]
  -- Take the first coordinate: the projection clamps coordinatewise
  rw [hstep, projFirst, firstCoordStep (runB c w₁ Z k) (c / ((k : ℝ) + 1)) (Z k)]
  -- In the `w 0 < 0` branch, `−7 * (c/(k+1)) = (−7 * c)/(k+1)`
  split_ifs <;> ring
