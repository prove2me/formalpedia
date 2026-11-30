-- Prove2me | solution 1 for PI.SzCt.UnitaryGroupMassFormula.first_coordinate_le_three_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:18:39.460138+00:00
-- url     : https://prove2.me/submissions/52653c0f-aaca-422e-900e-d5a7d6a66c79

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
theorem _root_.solution (D : D7) (L : SizeData₂ D) (P : ParameterChoice' D L) (u : D.what₂.Word) (τ : D.what₂.Tau)
    (hτ : (D.eTau τ : D.R.GG) ∉ D.host.topPlaces) :
    (((D.hcW u τ).u ⟨0, by have := five_le_k D; omega⟩ : ℚ) : ℝ) ≤ 3 * L.Sc := by
  have hk := five_le_k D
  have hfirst := D.hcW_first u τ (by omega)
  have h2 := P.cloud_place_bound τ (by omega) hτ
  have hv := (L.cloud_v τ ⟨0, by omega⟩).2
  rw [hfirst]
  push_cast at h2
  linarith
end PI.SzCt.UnitaryGroupMassFormula
