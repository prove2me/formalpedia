-- Prove2me | solution 1 for GlobalTheory.FacSmall.augAt_le_SB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:42:58.827269+00:00
-- url     : https://prove2.me/submissions/bbc73b3d-f4f8-4096-9984-bc6a6743de8a

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_b2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSpaceStatement
import Definitions.hex_cf.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatLocalApproximationStatement
import Definitions.hex_1a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterAtUniformizerNotRootOfUnityStatement
import Definitions.hex_7a.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalThetaGoodPlaceLatticeStatement
import Definitions.hex_64.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaLatticeSum
import Definitions.hex_19.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearBarFunctionalGoodPlace
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_3d.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralLinearStatement
import Definitions.hex_9c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleUnipotentPeriodIntegralStatement
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleUnipotentPeriodIntegralTwo
import Definitions.hex_fc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFactorizationAwayBaseStatement
import Definitions.hex_bf.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFactorizationBasePlaceStatement
import Definitions.hex_03.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantLocalFunctionalUniqueStatement
import Definitions.hex_46.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSchwartzStableUnderW
import Definitions.hex_20.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AugAtStableWUnitaryStatement
import Definitions.hex_79.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentThetaPeriod
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.FacSmall
namespace GlobalTheory.FacSmall
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (om : Rep σ X W) (v : Pl F) : augAt om v ≤ SB _ := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨g, -, φ, hφ, φ₁, hφ₁, -, rfl⟩
  exact sub_mem hφ₁ hφ
end GlobalTheory.FacSmall
