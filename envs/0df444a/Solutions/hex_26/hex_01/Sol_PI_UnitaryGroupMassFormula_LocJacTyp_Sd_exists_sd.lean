-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.LocJacTyp.Sd.exists_sd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:35:26.742182+00:00
-- url     : https://prove2.me/submissions/995e341f-7fc0-4242-9b8a-c38f2050ec1f

import Mathlib
import Definitions.hex_5c.hex_b5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_DiagonalPhaseFirstVector
import Definitions.hex_7a.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalJacobianType_IsCompactDbox
import Theorems.hex_25.hex_a8.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_scale_prod
import Theorems.hex_11.hex_44.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_coe_Mk
import Theorems.hex_76.hex_a8.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_ann_Mk
import Theorems.hex_40.hex_bb.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_isCompact_dbox
import Theorems.hex_2b.hex_5b.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_isOpen_dbox
import Theorems.hex_74.hex_82.Thm_PI_OmFibreUniq_W_SdCore_selfDual_of_pairs
import Theorems.hex_30.hex_11.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_chi_add_left
import Theorems.hex_14.hex_99.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_chi_symm
import Theorems.hex_75.hex_20.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_continuous_psiV_of
import Theorems.hex_a5.hex_7a.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_continuous_tr
import Theorems.hex_ca.hex_3b.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_isCompact_obox
import Theorems.hex_05.hex_d6.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_isOpen_obox
import Theorems.hex_4f.hex_76.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_norm_psiV_of
import Theorems.hex_f6.hex_b1.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_piu_ne
import Theorems.hex_ac.hex_f5.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_piu_tendsto
import Theorems.hex_7c.hex_30.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_tube
import Theorems.hex_c5.hex_02.Thm_PI_UnitaryGroupMassFormula_LocJacTyp_Sd_zero_mem_obox
import Theorems.hex_b7.hex_86.Thm_PI_VolStabSW_locallyCompact_Fv
import Theorems.hex_ff.hex_7a.Thm_PI_VolStabSW_secondCountable_Fv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.LocJacTyp PI.UnitaryGroupMassFormula.LocJacTyp.Sd
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory NumberField IsDedekindDomain Topology Filter PI.LocJacTyp
open PI.VolStabSW.SdUniqW
open scoped TensorProduct
attribute [local instance] PI.VolStabSW.secondCountable_Fv PI.VolStabSW.locallyCompact_Fv finDim
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F)) (ψ : AddChar (AF F) ℂ)
variable (hK : OpenKer v ψ) (hnt : ∃ r, psiV F ψ v r ≠ 1)
include hK hnt
namespace PI.UnitaryGroupMassFormula.LocJacTyp.Sd
theorem _root_.solution (ι : Type) [Fintype ι] :
    ∃ μ : Measure (ι → Fv F v ⊗[F] E), SelfDual μ (chi (E := E) v ψ ι) := by
  have hpk : ∀ k : ℕ, piu v ^ k ≠ 0 := fun k => pow_ne_zero k (piu_ne v)
  have hψc := continuous_psiV_of v ψ hK
  have hA : MeasurableSet (Obox (E := E) v ι) := (isOpen_obox v ι).measurableSet
  have hB : MeasurableSet (Dbox (E := E) v ψ ι) := (isOpen_dbox v ψ hK ι).measurableSet
  set μ0 : Measure (ι → Fv F v ⊗[F] E) := Measure.addHaar
  have hA0 : μ0 (Obox (E := E) v ι) ≠ 0 :=
    (isOpen_obox v ι).measure_ne_zero μ0 ⟨0, zero_mem_obox v ι⟩
  have hAt : μ0 (Obox (E := E) v ι) ≠ ⊤ := (isCompact_obox v ι).measure_lt_top.ne
  refine PI.OmFibreUniq.W.SdCore.selfDual_of_pairs (chi (E := E) v ψ ι) ?_ (chi_add_left v ψ ι)
    (chi_symm v ψ ι) (fun x y => norm_psiV_of v ψ hK _) (Mk (E := E) v ι) (fun k => ?_)
    (fun k => ?_) (fun k => ?_) (fun k => ?_) (fun y => ?_) (fun U hU => ?_) μ0 (fun k => ?_)
  · exact hψc.comp (continuous_finsetSum _ fun i _ => (continuous_tr v).comp
      (((continuous_apply i).comp continuous_fst).mul ((continuous_apply i).comp continuous_snd)))
  · rw [coe_Mk]
    exact (Homeomorph.smulOfNeZero (α := ι → Fv F v ⊗[F] E) _ (hpk k)).isCompact_preimage.2
      (isCompact_obox v ι)
  · rw [coe_Mk]
    exact (isOpen_obox v ι).preimage (continuous_const_smul _)
  · rw [ann_Mk]
    exact (Homeomorph.smulOfNeZero (α := ι → Fv F v ⊗[F] E) _ (inv_ne_zero (hpk k))).isCompact_preimage.2
      (isCompact_dbox v ψ hK hnt ι)
  · rw [ann_Mk]
    exact (isOpen_dbox v ψ hK ι).preimage (continuous_const_smul _)
  · have ht : Tendsto (fun k : ℕ => piu v ^ k • y) atTop (𝓝 0) := by
      simpa using (piu_tendsto v).smul_const y
    filter_upwards [ht ((isOpen_obox v ι).mem_nhds (zero_mem_obox v ι))] with k hk
    rw [← SetLike.mem_coe, coe_Mk]
    exact hk
  · filter_upwards [tube v (isCompact_dbox v ψ hK hnt ι) hU] with k hk
    rw [ann_Mk]
    intro y hy
    have := hk _ hy
    rwa [smul_smul, mul_inv_cancel₀ (hpk k), one_smul] at this
  · rw [ann_Mk, ann_Mk, coe_Mk, coe_Mk, scale_prod v μ0 _ (hpk k) _ _ hA hB hA0 hAt,
      scale_prod v μ0 _ (hpk 0) _ _ hA hB hA0 hAt]
end PI.UnitaryGroupMassFormula.LocJacTyp.Sd
