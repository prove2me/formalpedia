-- Prove2me | solution 1 for GlobalTheory.ThA.TorusJac.conj_entry
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:30:23.307465+00:00
-- url     : https://prove2.me/submissions/c124f643-8d8a-4894-a0f5-32411e25c9e7

import Mathlib
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_53.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LebesgueRootCoordinatesMapBesselTorusConj
import Theorems.hex_68.hex_df.Thm_GlobalTheory_ThA_TorusJac_aT_eq
import Theorems.hex_bf.hex_6a.Thm_GlobalTheory_ThA_TorusJac_aT_inv
import Theorems.hex_10.hex_55.Thm_GlobalTheory_ThA_TorusJac_dT_mul
import Theorems.hex_3a.hex_e7.Thm_GlobalTheory_ThA_TorusJac_dT_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt GlobalTheory.ThA MeasureTheory Formalism.QuantumDeterminants Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.ThA GlobalTheory.ThA.TorusJac
variable {k r : ℕ}
theorem solution {α : ℂ} (h : α ≠ 0) (g : B.Mat k r) (i j : Fin (2 * r + k + 1))
    (hg : g i j = if i = j then 1 else 0) :
    (aT k r α * g * (aT k r α)⁻¹) i j = if i = j then 1 else 0 := by
  rw [aT_inv h, aT_eq, aT_eq, Matrix.mul_diagonal, Matrix.diagonal_mul, hg]
  split_ifs with e
  · subst e
    rw [mul_one, dT_mul, mul_inv_cancel₀ h, dT_one]
  · simp
