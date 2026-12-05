-- Prove2me | solution 1 for GlobalTheory.BSP.AinfDiv.complete
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:25:37.984487+00:00
-- url     : https://prove2.me/submissions/b1e3db4f-953f-45a7-b06d-7b5568b21aad

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_f8.hex_36.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NormLeOneOfMemOL
import Definitions.hex_15.hex_40.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NilpotentOfNotIsUnit
import Definitions.hex_41.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfDivisibilityBreuilKisinFacts
import Theorems.hex_22.hex_03.Thm_GlobalTheory_BSP_AinfDiv_flat_haus
import Theorems.hex_cb.hex_22.Thm_GlobalTheory_BSP_AinfDiv_flat_nil
import Theorems.hex_80.hex_1f.Thm_GlobalTheory_Per_AinfComplete_perfection_tails
import Theorems.hex_86.hex_71.Thm_GlobalTheory_Per_AinfComplete_precomplete_of_summ
import Theorems.hex_b9.hex_4d.Thm_GlobalTheory_Per_AinfComplete_summ_of_tails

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
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.AinfDiv
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l} (bk : BK K)
theorem solution : IsAdicComplete (Ideal.span {bk.flat}) (OCb l) := by
  exact {
    haus' x hx := by
      refine flat_haus bk x fun n => ?_
      have := hx n
      simp only [Ideal.span_singleton_pow, smul_eq_mul, Ideal.mul_top, SModEq.zero] at this
      exact Ideal.mem_span_singleton.1 this
    prec' := (GlobalTheory.Per.AinfComplete.precomplete_of_summ
      (GlobalTheory.Per.AinfComplete.summ_of_tails (GlobalTheory.Per.AinfComplete.perfection_tails (flat_nil bk)))).prec' }
