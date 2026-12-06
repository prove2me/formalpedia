-- Prove2me | solution 2 for GlobalTheory.BSP.SatMod.exists_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T20:44:19.495643+00:00
-- url     : https://prove2.me/submissions/f4ebc471-edda-4480-a957-75c73e591931

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_13.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinEvWIsUnitInjectiveDvd
import Definitions.hex_41.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfDivisibilityBreuilKisinFacts
import Definitions.hex_41.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinOEModPrimeLaurentField
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIntegralityWittTiltAinf
import Definitions.hex_6e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmodEqIffDvd
import Definitions.hex_7c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfClosedMembershipLimit
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_22.hex_03.Thm_GlobalTheory_BSP_AinfDiv_flat_haus
import Theorems.hex_39.hex_0a.Thm_GlobalTheory_FrobInt_valuationRing_tilt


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
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.SatMod
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l} (bk : BK K)
namespace GlobalTheory.BSP.SatMod
theorem _root_.solution (x : Cb l) : ∃ (c : ℕ) (o : OCb l),
    algebraMap (OCb l) (Cb l) bk.flat ^ c * x = algebraMap (OCb l) (Cb l) o := by
  haveI := GlobalTheory.FrobInt.valuationRing_tilt l
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := OCb l) x
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  have : ∃ c, b ∣ bk.flat ^ c := by
    by_contra h
    push_neg at h
    exact hb0 (AinfDiv.flat_haus bk b fun n => (ValuationRing.dvd_total _ _).resolve_right (h n))
  obtain ⟨c, q, hq⟩ := this
  refine ⟨c, q * a, ?_⟩
  have hb1 : algebraMap (OCb l) (Cb l) b ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hb0
  rw [← map_pow, hq, map_mul, map_mul]
  field_simp
end GlobalTheory.BSP.SatMod
