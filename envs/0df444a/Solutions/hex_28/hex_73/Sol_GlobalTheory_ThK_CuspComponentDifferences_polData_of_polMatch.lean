-- Prove2me | solution 1 for GlobalTheory.ThK.CuspComponentDifferences.polData_of_polMatch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:57:47.280856+00:00
-- url     : https://prove2.me/submissions/97d7f7f2-079a-45ec-b44b-e7da340bf266

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_89.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactPolDataPairStatement
import Definitions.hex_41.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataWittFrameScaledStatement
import Definitions.hex_ca.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolDataSoWittFrameStatement
import Definitions.hex_08.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicLinearCombinationConstStatement
import Definitions.hex_b1.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactConjugateStatement
import Definitions.hex_66.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicConjMaxCompactStatement
import Definitions.hex_a1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermLinearContinuousStatement
import Definitions.hex_1b.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedDiffsHermitianTwist
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_b0.hex_2e.Thm_Formalism_FourierDecayAlt_P_StationaryPhaseModel_Sym_subset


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.ThK.SquareIntegrability
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.CuspComponentDifferences
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.CuspComponentDifferences
theorem _root_.solution
    {B : Base F E} {a a' : ℕ} {G : Geo σ a a'} {X : Chars F E} {R : RealMaps F a a'} {Rf : FinMaps F a a'} {Φ Φ'}
    (h : PolMatch B G X R Rf Φ Φ') : Φ ∈ GlobalTheory.ThK.PolData B G.M ∧ Φ' ∈ GlobalTheory.ThK.PolData B G.M' := by
  obtain ⟨T, -, m, m', f, φ, f', φ', hi, hj, rfl, rfl, -⟩ := h
  refine ⟨Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨f i, (hi i).1, φ i, (hi i).2.1, ?_, rfl⟩,
    Submodule.sum_mem _ fun j _ => Submodule.subset_span ⟨f' j, (hj j).1, φ' j, (hj j).2.1, ?_, rfl⟩⟩
  · exact Filter.eventually_cofinite.2 (T.finite_toSet.subset fun v hv => by_contra fun hT => hv ((hi i).2.2 v hT))
  · exact Filter.eventually_cofinite.2 (T.finite_toSet.subset fun v hv => by_contra fun hT => hv ((hj j).2.2 v hT))
end GlobalTheory.ThK.CuspComponentDifferences
