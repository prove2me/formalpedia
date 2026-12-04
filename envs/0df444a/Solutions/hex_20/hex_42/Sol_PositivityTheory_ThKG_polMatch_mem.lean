-- Prove2me | solution 1 for PositivityTheory.ThKG.polMatch_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T21:42:49.727165+00:00
-- url     : https://prove2.me/submissions/8b2c5451-5b5c-4071-a38c-541bbef1eb6c

import Definitions.hex_41.hex_40.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PolDense
import Definitions.hex_f8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatMulIntegralOfIsCompact
import Definitions.hex_eb.hex_0f.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_IsLocallyConstantFinprodEvalV
import Definitions.hex_2a.hex_3c.Def_Development_WeilBound_ThetaLifts_ConeHypotheses_PureEqPureA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {a a' : ℕ}
variable {B : Base F E} {G : Geo σ a a'} {X : Chars F E} {om : Rep σ G.V G.W} {om' : Rep σ G.V' G.W}
variable {R : RealMaps F a a'} {Rf : FinMaps F a a'}
namespace PositivityTheory.ThKG
theorem _root_.solution {Φ Φ'} (h : PolMatch B G X R Rf Φ Φ') : Φ ∈ PolData B G.M ∧ Φ' ∈ PolData B G.M' := by
  obtain ⟨T, -, m, m', f, φ, f', φ', h1, h2, rfl, rfl, -⟩ := h
  have cof : ∀ {P : Pl F → Prop}, (∀ v ∉ T, P v) → ∀ᶠ v in cofinite, P v := fun {P} hP =>
    Filter.eventually_cofinite.2 (T.finite_toSet.subset fun v hv => by
      by_contra h'
      exact hv (hP v h'))
  exact ⟨Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨f i, (h1 i).1, φ i, (h1 i).2.1, cof (h1 i).2.2, rfl⟩,
    Submodule.sum_mem _ fun i _ => Submodule.subset_span ⟨f' i, (h2 i).1, φ' i, (h2 i).2.1, cof (h2 i).2.2, rfl⟩⟩
end PositivityTheory.ThKG
