-- Prove2me | solution 1 for GroundTheory.Global.differentiableOn_artinLogL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:31:31.544479+00:00
-- url     : https://prove2.me/submissions/d122f6bd-a105-498e-a550-6f846e74ff01

import Mathlib
import Definitions.hex_6c.hex_cc.Def_GroundTheory_GlobalFields_Artin_MemInvariantsCompSubtypeIff
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
import Theorems.hex_b8.hex_23.Thm_GroundTheory_Global_norm_artinTerm_le
import Theorems.hex_da.hex_86.Thm_GroundTheory_Global_summable_artinMajorant
import Theorems.hex_a5.hex_c8.Thm_GroundTheory_Global_exists_norm_le
import Theorems.hex_94.hex_ed.Thm_GroundTheory_Global_hasSum_artinTerm_artinLogL
import Theorems.hex_de.hex_7f.Thm_GroundTheory_Global_differentiable_artinTerm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsDedekindDomain NumberField Filter Topology ComplexConjugate
open GroundTheory GroundTheory.Global
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
namespace GroundTheory.Global
theorem _root_.solution (f : Gal(L/K) → ℂ) :
    DifferentiableOn ℂ (artinLogL K L f) {s | 1 < s.re} := by
  obtain ⟨C, hC⟩ := exists_norm_le f
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 1)
  intro s hs
  have hs' : 1 < s.re := hs
  set σ : ℝ := (1 + s.re) / 2 with hσdef
  have hσ : 1 < σ := by rw [hσdef]; linarith
  have hσs : σ < s.re := by rw [hσdef]; linarith
  set U : Set ℂ := {z | σ < z.re} with hUdef
  have hU : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hD : DifferentiableOn ℂ
      (fun z => ∑' p : HeightOneSpectrum (𝓞 K) × ℕ, artinTerm K L f z p.1 p.2) U :=
    Complex.differentiableOn_tsum_of_summable_norm (summable_artinMajorant hC0 hσ)
      (fun p => (differentiable_artinTerm f p.1 p.2).differentiableOn) hU
      (fun p z hz => norm_artinTerm_le f hC hσ.le (le_of_lt hz) p.1 p.2)
  have hEq : Set.EqOn (artinLogL K L f)
      (fun z => ∑' p : HeightOneSpectrum (𝓞 K) × ℕ, artinTerm K L f z p.1 p.2) U :=
    fun z hz => (hasSum_artinTerm_artinLogL f (hσ.trans hz)).tsum_eq.symm
  exact ((hD.congr hEq).differentiableAt (hU.mem_nhds hσs)).differentiableWithinAt
end GroundTheory.Global
