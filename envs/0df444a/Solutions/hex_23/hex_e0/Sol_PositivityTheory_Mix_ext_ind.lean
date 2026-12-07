-- Prove2me | solution 1 for PositivityTheory.Mix.ext_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:21:02.570079+00:00
-- url     : https://prove2.me/submissions/71fac716-b314-4c8f-8c6e-b4be6fe2b73f

import Definitions.hex_a5.hex_90.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PlaneC
import Definitions.hex_7a.hex_2c.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_Vaceigen
import Definitions.hex_82.hex_1b.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfActs
import Definitions.hex_56.hex_9a.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_AdaptedIndexVectorCompatibility
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
open PositivityTheory PositivityTheory.Mix
open Adapt GlobalTheory.LatVac
open scoped GlobalTheory.VacAny
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {B : Base F E}
  {n n₁ d j₀ j₁ r s r' s' : ℕ} {X : Spc F E n} {X₁ : Spc F E n₁} {W : Spc F E d} {H : Plane E n n₁}
namespace PositivityTheory.Mix
theorem _root_.solution {α β : Type} {j : α → β} {P : β → Prop} (h1 : ∀ a, P (j a)) (h2 : ∀ k, (¬ ∃ a, j a = k) → P k) (k : β) : P k := by
  by_cases h : ∃ a, j a = k
  · obtain ⟨a, rfl⟩ := h
    exact h1 a
  · exact h2 k h
end PositivityTheory.Mix
