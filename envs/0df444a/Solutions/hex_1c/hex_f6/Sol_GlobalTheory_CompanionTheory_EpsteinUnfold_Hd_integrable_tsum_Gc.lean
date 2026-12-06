-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EpsteinUnfold.Hd.integrable_tsum_Gc
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:54:39.252875+00:00
-- url     : https://prove2.me/submissions/b77b9da5-55fc-4a2d-ba01-d88d7d477a64

import Mathlib
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_3c.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNormTheta2TailLeOfLeOne
import Definitions.hex_aa.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearChangeMemSchwartzBruhatPiStatement
import Definitions.hex_ab.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSummableMajorantLatticeSumStatement
import Definitions.hex_5a.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSubValueZeroRapidDecayStatement
import Definitions.hex_bd.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ThetaCScalCEq
import Definitions.hex_c1.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SchwartzBruhatMajorants_ExistsSchwartzBruhatPiMajorant
import Theorems.hex_17.hex_d9.Thm_GlobalTheory_CompanionTheory_EpsteinUnfold_Hd_continuous_Gc
import Theorems.hex_33.hex_56.Thm_GlobalTheory_CompanionTheory_EpsteinUnfold_Hd_countable_proj
import Theorems.hex_c2.hex_76.Thm_GlobalTheory_CompanionTheory_EpsteinUnfold_Hd_integrable_Gc
import Theorems.hex_b6.hex_47.Thm_GlobalTheory_CompanionTheory_EpsteinUnfold_Hd_summable_integral_norm_Gc
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
set_option synthInstance.maxSize 1000
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.He2M1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix IdeleGroup PositivityTheory.RgEis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EpsteinUnfold GlobalTheory.CompanionTheory.EpsteinUnfold.Hd
open NumberField.mixedEmbedding
open scoped SchwartzMap Classical
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem solution (w : InfinitePlace k) {F : (ι → 𝔸[k]) → ℂ}
    (hF : F ∈ schwartzBruhatPi k ι) (ω : HeckeCharacter k) {z : ℂ}
    (hz : (Fintype.card ι : ℝ) < z.re) (hz1 : 1 < z.re) :
    Integrable (fun x ↦ ∑' l : Projectivization k (ι → k), Gc F ω z l x) (ideleMeasure k) := by
  haveI := countable_proj (k := k) (ι := ι)
  have hs := summable_integral_norm_Gc w hF ω hz hz1
  have hint := integrable_Gc hF ω hz1
  have hmeas : ∀ c, AEMeasurable (fun x ↦ ‖Gc F ω z c x‖ₑ) (ideleMeasure k) := fun c ↦
    (hint c).aemeasurable.enorm
  have hlin : ∫⁻ x, ∑' c, ‖Gc F ω z c x‖ₑ ∂ideleMeasure k ≠ ⊤ := by
    rw [lintegral_tsum hmeas]
    have : ∀ c, ∫⁻ x, ‖Gc F ω z c x‖ₑ ∂ideleMeasure k =
        ENNReal.ofReal (∫ x, ‖Gc F ω z c x‖ ∂ideleMeasure k) := fun c ↦
      (ofReal_integral_norm_eq_lintegral_enorm (hint c)).symm
    simp_rw [this]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun c ↦ integral_nonneg fun _ ↦ norm_nonneg _) hs]
    exact ENNReal.ofReal_ne_top
  refine ⟨(Measurable.tsum fun c ↦ (continuous_Gc hF ω z c).measurable).aestronglyMeasurable, ?_⟩
  exact lt_of_le_of_lt (lintegral_mono fun x ↦ enorm_tsum_le_tsum_enorm)
    (lt_top_iff_ne_top.2 hlin)
