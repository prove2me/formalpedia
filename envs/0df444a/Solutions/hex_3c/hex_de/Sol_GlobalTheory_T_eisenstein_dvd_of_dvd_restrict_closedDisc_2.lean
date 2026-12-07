-- Prove2me | solution 2 for GlobalTheory.T.eisenstein_dvd_of_dvd_restrict_closedDisc
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:10:14.179132+00:00
-- url     : https://prove2.me/submissions/0004a12f-1377-45fc-bc9f-4c8f9981a1e4

import Mathlib
import Definitions.hex_1b.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinDvdOfDvdRestrictClosedDisc
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_cb.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EisensteinDvdOfDvdRestrictClosedDiscStatement
import Theorems.hex_0a.hex_00.Thm_GlobalTheory_BSP_dvd_of_dvd_restrict_discS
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
set_option maxHeartbeats 1000000
theorem solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (ρ : ℝ≥0), bk.ρ₀ ≤ ρ → ρ < 1 → ∀ R : bk.DS ρ →+* bk.DS bk.ρ₀, IsDiscMap (RingHom.id bk.S) R → ∀ y, toDisc l (X : bk.S) bk.ρ₀ bk.E ∣ R y → toDisc l (X : bk.S) ρ bk.E ∣ y := by
  first | exact @GlobalTheory.BSP.dvd_of_dvd_restrict_discS | exact GlobalTheory.BSP.dvd_of_dvd_restrict_discS | (intros; apply GlobalTheory.BSP.dvd_of_dvd_restrict_discS <;> assumption)
