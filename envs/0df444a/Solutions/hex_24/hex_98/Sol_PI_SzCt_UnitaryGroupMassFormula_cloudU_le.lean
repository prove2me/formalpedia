-- Prove2me | solution 1 for PI.SzCt.UnitaryGroupMassFormula.cloudU_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:30:54.242166+00:00
-- url     : https://prove2.me/submissions/e1a19d90-d800-49a2-806f-101777c09983

import Definitions.hex_34.hex_35.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeCount_Development
import Definitions.hex_cc.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeCount_BlockRowLe
import Definitions.hex_b9.hex_4b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_SizeCount_FirstCoordinateLeThreeScale

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.G
open scoped BigOperators
open PI PI.SzCt PI.SzCt.UnitaryGroupMassFormula
open PI.SzCt.W
namespace PI.SzCt.UnitaryGroupMassFormula
theorem _root_.solution (D : D7) (L : SizeData₂ D) (u : D.what₂.Word) (τ : D.what₂.Tau) (i : ℕ) (h : i < D.R.k)
    (h1 : 1 ≤ i) : (((D.hcW u τ).u ⟨i, h⟩ : ℚ) : ℝ) ≤ L.Sc := by
  by_cases hi : i + 1 < D.R.k
  · exact (L.cloud_u u τ ⟨i, h⟩ h1 hi).2
  · have hk := five_le_k D
    have hik : i = D.R.k - 1 := by omega
    have hgt := (D.hc τ).v_gt_u ⟨D.R.k - 2, by omega⟩
    have hv := (L.cloud_v τ ⟨D.R.k - 2, by omega⟩).2
    have hlast := D.hcW_last u τ (by omega)
    have e1 : (⟨i, h⟩ : Fin D.R.k) = ⟨D.R.k - 1, by omega⟩ := Fin.ext hik
    have hgt' : (D.hc τ).u ⟨D.R.k - 1, by omega⟩ < (D.hc τ).v ⟨D.R.k - 2, by omega⟩ := by
      have e2 : (⟨D.R.k - 1, by omega⟩ : Fin D.R.k) = ⟨D.R.k - 2 + 1, by omega⟩ :=
        Fin.ext (show D.R.k - 1 = D.R.k - 2 + 1 by omega)
      rw [e2]
      exact hgt
    have hgtR : (((D.hc τ).u ⟨D.R.k - 1, by omega⟩ : ℚ) : ℝ) <
        (((D.hc τ).v ⟨D.R.k - 2, by omega⟩ : ℚ) : ℝ) := by exact_mod_cast hgt'
    rw [e1, hlast]
    linarith
end PI.SzCt.UnitaryGroupMassFormula
