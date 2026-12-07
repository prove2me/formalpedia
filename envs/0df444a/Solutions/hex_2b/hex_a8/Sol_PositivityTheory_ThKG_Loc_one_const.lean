-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.one_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:30:05.014058+00:00
-- url     : https://prove2.me/submissions/9035f2b2-e010-4a15-9f12-9beb8c13c09f

import Definitions.hex_d2.hex_5c.Def_Development_WeilBound_ThetaLifts_LocalTheory_MemPolData
import Definitions.hex_4d.hex_38.Def_Development_WeilBound_ThetaLifts_LocalTheory_StepFacEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.ThKF
open scoped Classical
variable {B : Base F E}
namespace PositivityTheory.ThKG.Loc
theorem _root_.solution {ι A : Type*} (Dat : ι → Prop) (Co : ι → A → Prop) (Rel : A → ℂ → Prop) (Out : ι → ℂ → Prop)
    (h1 : ∀ i, Dat i → ∃ L c, c ≠ 0 ∧ Co i L ∧ Rel L c ∧ Out i c) (h2 : ∀ i j L L', Dat i → Dat j → Co i L → Co j L' → L = L')
    (h3 : ∀ i, Dat i → ∀ L c c', Rel L c → Rel L c' → c = c') : ∃ c, c ≠ 0 ∧ ∀ i, Dat i → Out i c := by
  by_cases h : ∃ i, Dat i
  · obtain ⟨i, hi⟩ := h
    obtain ⟨L, c, hc, a, b, -⟩ := h1 i hi
    refine ⟨c, hc, fun j hj => ?_⟩
    obtain ⟨L', c', -, a', b', o⟩ := h1 j hj
    obtain rfl := h2 i j L L' hi hj a a'
    rwa [h3 i hi L c c' b b']
  · exact ⟨1, one_ne_zero, fun i hi => absurd ⟨i, hi⟩ h⟩
end PositivityTheory.ThKG.Loc
