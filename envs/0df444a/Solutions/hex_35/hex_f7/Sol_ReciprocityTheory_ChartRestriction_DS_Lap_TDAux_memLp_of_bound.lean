-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.TDAux.memLp_of_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T16:40:52.168169+00:00
-- url     : https://prove2.me/submissions/aecb32bc-22df-4ec5-9c6e-e35a4997d42a

import Definitions.hex_7b.hex_41.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_FrobTranslateLe
import Definitions.hex_8c.hex_7a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_GapNeed
import Definitions.hex_b4.hex_7f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_DecDeriv
import Definitions.hex_c0.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IntegrVGA
import Definitions.hex_08.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_MeasurePreservingMulRight
import Definitions.hex_1e.hex_bc.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_LaplaceEstimates_SmoothMatrixMaps_MemLpOfBound
import Theorems.hex_6e.hex_13.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_frob_rpow_sq
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_9f.hex_3c.Thm_Formalism_REAL_dim_le_frobenius
import Theorems.hex_e1.hex_1f.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_frob_pos
import Theorems.hex_a6.hex_9c.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_TDAux_n_pos
import Theorems.hex_5b.hex_75.Thm_ReciprocityTheory_ChartRestriction_DS_S7_exists_signVG
import Theorems.hex_ee.hex_e4.Thm_ReciprocityTheory_ChartRestriction_DS_S7_integrable_of_decayVG
import Theorems.hex_86.hex_ed.Thm_ReciprocityTheory_ChartRestriction_DS_memLp_muG_of_haar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
open ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
theorem _root_.solution {F : Mat k r → ℂ} (hs : Formalism.REAL.SmoothOnG ε F) {a C : ℝ}
    (ha : ((2 * r + k + 1 : ℕ) : ℝ) * (S7.q0 ε : ℝ) < a - 1)
    (hb : ∀ g, Formalism.REAL.inUJ ε g → ‖F g‖ ≤ C * frob g ^ (1 - a)) :
    MemLp (fun g : Formalism.REAL.UJ ε => F (Formalism.MainNotions.S.umat g)) 2 (Formalism.REAL.muG ε) := by
  apply memLp_muG_of_haar ε F 2
  intro ν hν
  have hc : Continuous (fun g : S7.UJ ε => F (S7.toM g)) := Formalism.REAL.continuous_smooth_on_group_eval hs
  rw [memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable]
  obtain ⟨s, hsq⟩ := S7.exists_signVG ε
  have hn1 : (1 : ℝ) ≤ ((2 * r + k + 1 : ℕ) : ℝ) := by exact_mod_cast n_pos
  have hq0 : (0 : ℝ) ≤ (S7.q0 ε : ℝ) := Nat.cast_nonneg _
  have ha1 : 1 - a ≤ 0 := by nlinarith
  set C' := max C 0 with hC'
  have hb' : ∀ g : S7.UJ ε, ‖F (S7.toM g)‖ ^ 2 ≤ C' ^ 2 * Formalism.REAL.hs (S7.toM g) ^ (1 - a) := by
    intro g
    have hg : Formalism.REAL.inUJ ε (S7.toM g) := g.2
    have hF := hb _ hg
    have h1 : ‖F (S7.toM g)‖ ≤ C' * frob (S7.toM g) ^ (1 - a) :=
      hF.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg (frob_pos n_pos hg).le _))
    calc ‖F (S7.toM g)‖ ^ 2 ≤ (C' * frob (S7.toM g) ^ (1 - a)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = C' ^ 2 * Formalism.REAL.hs (S7.toM g) ^ (1 - a) := by rw [mul_pow, frob_rpow_sq]
  have hhs : ∀ g : S7.UJ ε, ((2 * r + k + 1 : ℕ) : ℝ) ≤ Formalism.REAL.hs (S7.toM g) :=
    fun g => Formalism.REAL.dim_le_frobenius (ε := ε) g.2
  have hC2 : 0 ≤ C' ^ 2 := sq_nonneg _
  refine S7.integrable_of_decayVG ε s ν _ (hc.norm.pow 2).aestronglyMeasurable (C' ^ 2) ?_ (2 * (a - 1)) ?_ ?_
  · intro g _
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine (hb' g).trans ?_
    calc C' ^ 2 * Formalism.REAL.hs (S7.toM g) ^ (1 - a) ≤ C' ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_one_of_one_le_of_nonpos (hn1.trans (hhs g)) ha1) hC2
      _ = C' ^ 2 := mul_one _
  · rw [hsq]
    push_cast at ha ⊢
    linarith
  · intro g _
    have hpos : 0 < Formalism.REAL.hs (S7.toM g) := lt_of_lt_of_le one_pos (hn1.trans (hhs g))
    have hnpos : (0 : ℝ) < ((2 * r + k + 1 : ℕ) : ℝ) := lt_of_lt_of_le one_pos hn1
    set t := Real.log (Formalism.REAL.hs (S7.toM g) / ((2 * r + k + 1 : ℕ) : ℝ)) / 2 with ht
    have he : ((2 * r + k + 1 : ℕ) : ℝ) * Real.exp (2 * t) = Formalism.REAL.hs (S7.toM g) := by
      rw [ht, show 2 * (Real.log (Formalism.REAL.hs (S7.toM g) / ((2 * r + k + 1 : ℕ) : ℝ)) / 2) =
        Real.log (Formalism.REAL.hs (S7.toM g) / ((2 * r + k + 1 : ℕ) : ℝ)) by ring,
        Real.exp_log (div_pos hpos hnpos)]
      field_simp
    refine ⟨t, le_of_eq he.symm, ?_⟩
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine (hb' g).trans ?_
    rw [← he, Real.mul_rpow hnpos.le (Real.exp_pos _).le, ← Real.exp_mul]
    have hn' : ((2 * r + k + 1 : ℕ) : ℝ) ^ (1 - a) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 ha1
    have e2 : 2 * t * (1 - a) = -(2 * (a - 1) * t) := by ring
    rw [e2]
    calc C' ^ 2 * (((2 * r + k + 1 : ℕ) : ℝ) ^ (1 - a) * Real.exp (-(2 * (a - 1) * t))) ≤
        C' ^ 2 * (1 * Real.exp (-(2 * (a - 1) * t))) := by
          gcongr
      _ = C' ^ 2 * Real.exp (-(2 * (a - 1) * t)) := by rw [one_mul]
end ReciprocityTheory.ChartRestriction.DS.Lap.TDAux
