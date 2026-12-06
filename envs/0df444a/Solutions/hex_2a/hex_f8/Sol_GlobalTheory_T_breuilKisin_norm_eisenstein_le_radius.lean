-- Prove2me | solution 1 for GlobalTheory.T.breuilKisin_norm_eisenstein_le_radius
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:45:57.382673+00:00
-- url     : https://prove2.me/submissions/8f0c0b23-1ee3-4c1f-a16c-2d71d0e42186

import Mathlib
import Definitions.hex_ef.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinNormEisensteinLeRadius
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_79.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinNormEisensteinLeRadiusStatement
import Theorems.hex_03.hex_92.Thm_GlobalTheory_BSP_norm_E_le_radius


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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (A : Type) [CommRing A] (s : bk.S →+* A), 0 < bk.ρ₀ ∧ bk.ρ₀ < 1 ∧ ((l : ℝ)⁻¹ ≤ bk.ρ₀) ∧ ‖toDisc l (s X) bk.ρ₀ (s bk.E)‖ ≤ (l : ℝ)⁻¹ := by
  first | exact @GlobalTheory.BSP.norm_E_le_radius | exact GlobalTheory.BSP.norm_E_le_radius | (intros; apply GlobalTheory.BSP.norm_E_le_radius <;> assumption)
end _root_.GlobalTheory.T
