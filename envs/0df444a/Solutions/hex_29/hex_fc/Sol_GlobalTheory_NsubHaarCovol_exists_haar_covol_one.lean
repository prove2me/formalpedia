-- Prove2me | solution 1 for GlobalTheory.NsubHaarCovol.exists_haar_covol_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:36:49.179132+00:00
-- url     : https://prove2.me/submissions/8bf54382-e76a-4a2f-a005-a6eb072329ef

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_c0.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeightedMeasureSplitting_T2SpaceGeneralLinearGroup
import Definitions.hex_09.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NsubCocompact
import Definitions.hex_71.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FundamentalDomainCovol
import Definitions.hex_61.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHaarMeasureUnipotentRadicalCovolumeOne
import Theorems.hex_48.hex_a0.Thm_GlobalTheory_ClosedSubgroupCovol_fundamentalDomain_covol
import Theorems.hex_22.hex_c2.Thm_GlobalTheory_UnipFlagCore_nsub_cocompact
import Theorems.hex_db.hex_c5.Thm_PI_VolSemiDirect_W_isClosed_Nsub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.NsubHaarCovol
namespace GlobalTheory.NsubHaarCovol
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (P : Frame E n r) (T : F), P.IsStd σ J T → ∃ μ : Measure (Nsub (AF F) σ J P), μ.IsHaarMeasure ∧ covol μ = 1 := by
  intro F E _ _ _ _ _ σ hCM n J hJ r P T hP
  have hcl : IsClosed (Nsub (AF F) σ J P : Set (HA (AF F) σ J)) :=
    PI.UnitaryGroupMassFormula.MeasWCore.isClosed_Nsub (AF F) σ J P
  let μ0 : Measure (Nsub (AF F) σ J P) := Measure.haar
  have hμ0 : μ0.IsHaarMeasure := inferInstance
  obtain ⟨⟨𝓕, h𝓕⟩, hall, hscale⟩ :=
    GlobalTheory.ClosedSubgroupCovol.fundamentalDomain_covol F E σ hCM n J hJ _ hcl μ0 hμ0
  obtain ⟨Kc, hKc, hcov⟩ := GlobalTheory.UnipFlagCore.nsub_cocompact F E σ hCM n J hJ r P T hP
  obtain ⟨hcv, hne, hle⟩ := hall 𝓕 h𝓕
  have hfin : μ0 𝓕 ≠ ∞ :=
    ((hle Kc hKc.isClosed.measurableSet hcov).trans_lt hKc.measure_lt_top).ne
  have hpos : 0 < (μ0 𝓕).toReal := ENNReal.toReal_pos hne hfin
  have hc0 : ((μ0 𝓕).toNNReal)⁻¹ ≠ 0 := inv_ne_zero (by
    intro h; rw [ENNReal.toNNReal_eq_zero_iff] at h; exact h.elim hne hfin)
  refine ⟨((μ0 𝓕).toNNReal)⁻¹ • μ0, Measure.IsHaarMeasure.nnreal_smul _ hc0, ?_⟩
  rw [hscale _ hc0, hcv, NNReal.coe_inv, ENNReal.coe_toNNReal_eq_toReal]
  exact inv_mul_cancel₀ hpos.ne'
end GlobalTheory.NsubHaarCovol
