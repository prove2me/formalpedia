-- Prove2me | solution 1 for PositivityTheory.ThKF.unimodularity_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T15:51:38.833419+00:00
-- url     : https://prove2.me/submissions/6c97e381-d2c2-4c44-960d-0b0acba5fde4

import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_16.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AdelicUnitaryGroupStabilisersUnimodular
import Definitions.hex_62.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryRationalPointsCountableDiscreteFundDomain
import Definitions.hex_6a.hex_fb.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_Unimod
import Theorems.hex_b6.hex_97.Thm_PositivityTheory_ThKF_unimodLC
import Theorems.hex_3a.hex_80.Thm_PositivityTheory_ThKF_countable_ratU
import Theorems.hex_d4.hex_7c.Thm_PositivityTheory_ThKF_discrete_ratU
import Theorems.hex_37.hex_1c.Thm_GlobalTheory_RationalUnitaryDomains_isDiscreteWithDomains_of_discrete


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKF
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace PositivityTheory.ThKF
theorem _root_.solution : Unimod := by
  intro F E _ _ _ _ _ σ h n J ε hJ hd
  obtain ⟨h1, h2, h3, h4, h5, ⟨μ, hμ⟩, h7⟩ := unimodLC h hJ hd
  haveI := countable_ratU σ J
  haveI := discrete_ratU h hJ hd
  obtain ⟨𝓕, -, h𝓕⟩ := (GlobalTheory.RationalUnitaryDomains.isDiscreteWithDomains_of_discrete (ratU σ J)).2.2 μ hμ
  exact ⟨inferInstance, ⟨μ, 𝓕, hμ, h𝓕⟩, h7⟩
end PositivityTheory.ThKF
