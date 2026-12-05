-- Prove2me | solution 1 for GlobalTheory.BSP.SatMod.mem_range_eo
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:07:59.875561+00:00
-- url     : https://prove2.me/submissions/04f6f2bd-4e34-4ef6-ba27-a0e9bbc9d27d

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_13.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinEvWIsUnitInjectiveDvd
import Definitions.hex_41.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfDivisibilityBreuilKisinFacts
import Definitions.hex_41.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinOEModPrimeLaurentField
import Definitions.hex_12.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusIntegralityWittTiltAinf
import Definitions.hex_6e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmodEqIffDvd
import Definitions.hex_7c.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfClosedMembershipLimit
import Theorems.hex_cb.hex_f5.Thm_GlobalTheory_BSP_AinfDiv_flat_not_unit
import Theorems.hex_aa.hex_be.Thm_GlobalTheory_BSP_BK_flat_ne_zero
import Theorems.hex_0c.hex_b7.Thm_GlobalTheory_BSP_SatMod_eo_X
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
theorem solution (m : ℕ) : ∀ (o : OCb l) (r : (Fq l bk.a)⟦X⟧), bk.flat ^ m * o = eo bk r → ∃ r', o = eo bk r' := by
  induction m with
  | zero => intro o r h; exact ⟨r, by simpa using h⟩
  | succ m ih =>
    intro o r h
    have hX : X ∣ r := by
      rw [X_dvd_iff]
      by_contra h0
      have hu : IsUnit (eo bk r) := (isUnit_iff_constantCoeff.2 (Ne.isUnit h0)).map _
      rw [← h, pow_succ', mul_assoc] at hu
      exact AinfDiv.flat_not_unit bk (isUnit_of_mul_isUnit_left hu)
    obtain ⟨r', rfl⟩ := hX
    refine ih o r' (mul_left_cancel₀ bk.flat_ne_zero ?_)
    rw [map_mul, eo_X] at h
    rw [← h]; ring
