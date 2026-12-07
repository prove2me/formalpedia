-- Prove2me | solution 2 for PI.UnitaryDimensionFormula.da_row
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T11:32:04.247484+00:00
-- url     : https://prove2.me/submissions/41b9592d-37f8-49c1-8da0-8c94cd0fadc8

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_8f.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxADAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PI PI.UnitaryDimensionFormula
variable {A : Type} [CommRing A] (σ : A →+* A) {n k : ℕ} (J : Matrix (Fin n) (Fin n) A)
theorem solution (y : Fin k → Fin n → A) (j : Fin k) (q : Fin n) :
    (Formalism.UG.cT σ (daB y) * J) j q = hrow σ J (y j) q := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
