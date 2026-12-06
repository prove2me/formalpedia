-- Prove2me | solution 1 for GlobalTheory.SliceSob.realAd_smul_archInc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:50:14.94027+00:00
-- url     : https://prove2.me/submissions/02517eb5-1144-45de-89d0-9618e579f7e6

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_af.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DHRealAdSmul
import Definitions.hex_6e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSlice
import Definitions.hex_5c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralCompactLe
import Definitions.hex_84.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SqIntervalIntegralLeMulIntervalIntegralSq
import Definitions.hex_b6.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevPointwiseBoundWords
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThetaDecay
open scoped TensorProduct NNReal Matrix
open scoped Classical
open GlobalTheory GlobalTheory.SliceSob
open GlobalTheory.SobClass
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
namespace GlobalTheory.SliceSob
theorem _root_.solution (t : ℝ) (e : κ → mixedEmbedding.mixedSpace F) :
    realAd F t • archInc F e = archInc F (t • e) := by
  funext i
  refine Prod.ext ?_ ?_
  · change (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (algebraMap ℝ _ t) *
      (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (e i) =
      (InfiniteAdeleRing.ringEquiv_mixedSpace F).symm (t • e i)
    rw [← map_mul, Algebra.smul_def]
  · change (0 : FiniteAdeleRing (𝓞 F) F) * 0 = 0
    rw [mul_zero]
end GlobalTheory.SliceSob
