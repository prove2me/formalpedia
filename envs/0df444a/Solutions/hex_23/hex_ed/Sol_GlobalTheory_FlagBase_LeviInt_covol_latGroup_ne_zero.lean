-- Prove2me | solution 1 for GlobalTheory.FlagBase.LeviInt.covol_latGroup_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:20:06.164273+00:00
-- url     : https://prove2.me/submissions/440fe437-99ca-47d9-99f7-6005dbea8072

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
import Definitions.hex_9b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryLatticeStabilizerDetRoot
import Definitions.hex_cb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralRpowNegChangeOfVariable
import Definitions.hex_6f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeftQuotientCovolumeWithDensityDetNormSqStatement
import Definitions.hex_19.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagLeviRealPlacesProductMeasureStatement
import Definitions.hex_92.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamentalStatement
import Definitions.hex_75.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LeviFactorIntegralModIntegralPointsLe
import Theorems.hex_8f.hex_aa.Thm_GlobalTheory_FlagBase_LeviInt_covol_ne_zero
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_1e.hex_19.Thm_GlobalTheory_CongTop_adelic_topology
import Theorems.hex_1b.hex_a4.Thm_GlobalTheory_LeviIso_SublevelLe_mono
import Theorems.hex_1c.hex_3f.Thm_GlobalTheory_RatDiscrete_countable_GFset
import Theorems.hex_66.hex_00.Thm_GlobalTheory_RatDiscrete_finite_inter


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open GlobalTheory GlobalTheory.FlagBase GlobalTheory.FlagBase.LeviInt
namespace GlobalTheory.FlagBase.LeviInt
theorem _root_.solution (I : AutInst) (xf : I.Gf) :
    covol (latGroup I xf) (Measure.pi fun v => Formalism.REAL.muG (I.ε v)) Set.univ ≠ 0 := by
  obtain ⟨-, -, -, hKc, -, ⟨Ksub, hKsub⟩, -⟩ := GlobalTheory.CongTop.adelic_topology I
  refine covol_ne_zero _ (latGroup I xf) ?_ ?_ ?_
  · refine ((GlobalTheory.RatDiscrete.countable_GFset I).image Prod.fst).mono ?_
    rintro g ⟨γ, hγ, h1, -⟩
    exact ⟨γ, hγ, h1⟩
  · rintro x ⟨γ, hγ, rfl, hγK⟩ y ⟨δ, hδ, rfl, hδK⟩
    refine ⟨γ⁻¹ * δ, (GlobalTheory.RatDiscrete.ratSub I).mul_mem ((GlobalTheory.RatDiscrete.ratSub I).inv_mem hγ) hδ,
      rfl, ?_⟩
    rw [← hKsub] at hγK hδK ⊢
    have h : xf⁻¹ * (γ⁻¹ * δ).2 * xf = (xf⁻¹ * γ.2 * xf)⁻¹ * (xf⁻¹ * δ.2 * xf) := by
      rw [Prod.snd_mul, Prod.snd_inv]
      group
    rw [h]
    exact Ksub.mul_mem (Ksub.inv_mem hγK) hδK
  · intro C hC
    have hC' : IsCompact (C ×ˢ ((fun k => xf * k * xf⁻¹) '' I.Kset)) :=
      hC.prod (hKc.image ((continuous_const.mul continuous_id).mul continuous_const))
    refine ((GlobalTheory.RatDiscrete.finite_inter I hC').image Prod.fst).subset ?_
    rintro g ⟨⟨γ, hγ, rfl, hγK⟩, hgC⟩
    refine ⟨γ, ⟨⟨hgC, xf⁻¹ * γ.2 * xf, hγK, ?_⟩, hγ⟩, rfl⟩
    group
end GlobalTheory.FlagBase.LeviInt
