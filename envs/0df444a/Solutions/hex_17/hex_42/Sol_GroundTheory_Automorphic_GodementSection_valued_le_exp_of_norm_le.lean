-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.valued_le_exp_of_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:32:57.640274+00:00
-- url     : https://prove2.me/submissions/fd107b56-d1cd-4b4b-878f-1bd9adc0a678

import Mathlib
import Definitions.hex_31.hex_e3.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionUnramified
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
import Definitions.hex_b4.hex_40.Def_GroundTheory_GlobalFields_KummerTheory_LocalIndexAtPlace
import Definitions.hex_61.hex_aa.Def_GroundTheory_AutomorphicForms_GL2_FiniteIdeleDecomp
import Definitions.hex_9e.hex_f6.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionFactor
import Theorems.hex_32.hex_b8.Thm_GroundTheory_Global_normalizedAbv_apply
import Theorems.hex_d8.hex_1c.Thm_GroundTheory_Global_normalizedAbv_eq_zpow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum MeasureTheory Matrix Filter
  Topology
open scoped NumberField.AdeleRing Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Automorphic.GodementSection
theorem _root_.solution {v : HeightOneSpectrum (𝓞 K)} {y : v.adicCompletion K} {n : ℕ}
    (hy : ‖y‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ n) :
    Valued.v y ≤ WithZero.exp (n : ℤ) := by
  by_cases h0 : y = 0
  · rw [h0, map_zero]; exact zero_le
  have hN : (1 : ℝ) < Ideal.absNorm v.asIdeal := by
    exact_mod_cast HeightOneSpectrum.one_lt_absNorm v
  have hv0 : Valued.v y ≠ 0 := (Valued.v).ne_zero_iff.2 h0
  have h1 := normalizedAbv_eq_zpow v h0
  rw [normalizedAbv_apply] at h1
  rw [h1, ← zpow_natCast] at hy
  have h2 : WithZero.log (Valued.v y) ≤ n := (zpow_le_zpow_iff_right₀ hN).1 hy
  exact (WithZero.log_le_iff_le_exp hv0).1 h2
end GroundTheory.Automorphic.GodementSection
