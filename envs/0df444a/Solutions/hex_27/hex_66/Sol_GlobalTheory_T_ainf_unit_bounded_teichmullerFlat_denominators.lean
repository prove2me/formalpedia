-- Prove2me | solution 1 for GlobalTheory.T.ainf_unit_bounded_teichmullerFlat_denominators
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:29:00.334945+00:00
-- url     : https://prove2.me/submissions/0088549e-ec31-4a32-b2e9-7006d599d67d

import Mathlib
import Definitions.hex_70.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfUnitBoundedTeichmullerFlatDenominators
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_84.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfUnitBoundedTeichmullerFlatDenominatorsStatement
import Theorems.hex_b7.hex_b7.Thm_GlobalTheory_BSP_BddDen_main
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix
set_option maxHeartbeats 1000000
theorem solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (a : Ainf l), IsUnit (inclW l a) → ∀ n : ℕ, ∃ (m : ℕ) (t : Ainf l), (l : Ainf l) ^ n ∣ t * a - bk.ev X ^ m := by
  first | exact @GlobalTheory.BSP.BddDen.main | exact GlobalTheory.BSP.BddDen.main | (intros; apply GlobalTheory.BSP.BddDen.main <;> assumption)
