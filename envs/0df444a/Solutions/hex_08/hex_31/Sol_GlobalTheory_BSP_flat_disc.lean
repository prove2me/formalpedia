-- Prove2me | solution 1 for GlobalTheory.BSP.flat_disc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:58:51.826723+00:00
-- url     : https://prove2.me/submissions/acb0ce96-c7e8-4db2-9c78-8a2689dff871

import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_c7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinFlatRadiusIdealFacts
import Theorems.hex_94.hex_b5.Thm_GlobalTheory_BSP_FlatDisc_flat_ne_zero
import Theorems.hex_53.hex_e6.Thm_GlobalTheory_BSP_FlatDisc_not_isUnit_flat
import Theorems.hex_ab.hex_fa.Thm_GlobalTheory_BSP_FlatDisc_rho_spec
import Theorems.hex_02.hex_85.Thm_GlobalTheory_BSP_FlatDisc_J_eq
import Theorems.hex_4d.hex_2a.Thm_GlobalTheory_BKReal_PiSys_flat_ne_zero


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
namespace GlobalTheory.BSP
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K), bk.flat ≠ 0 ∧ ¬ IsUnit bk.flat ∧
    (0 < bk.ρ₀ ∧ bk.ρ₀ < 1 ∧ bk.ρ₀ ^ bk.Ep.natDegree = (l : ℝ≥0)⁻¹) ∧
    Ideal.span {(l : bk.S)} ⊔ Ideal.span {(X : bk.S) ^ bk.Ep.natDegree} = bk.J :=
  fun _ _ _ bk => ⟨FlatDisc.flat_ne_zero bk, FlatDisc.not_isUnit_flat bk, FlatDisc.rho_spec bk, FlatDisc.J_eq bk⟩
end GlobalTheory.BSP
