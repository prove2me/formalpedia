-- Prove2me | solution 1 for PositivityTheory.ThKF0.w_inc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T23:43:46.009266+00:00
-- url     : https://prove2.me/submissions/cdc8abec-f0f8-4dd5-ab78-675c70f293cc

import Definitions.hex_f4.hex_a8.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvModel
import Definitions.hex_0b.hex_81.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvFrame
import Theorems.hex_db.hex_dd.Thm_PositivityTheory_Mix_Adapt_incM_mul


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
open PositivityTheory PositivityTheory.ThKF0
open PositivityTheory.Mix.Adapt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {B : Base F E}
namespace PositivityTheory.ThKF0
theorem _root_.solution {α β α' β' : Type} [Fintype α] [Fintype β] (Q : Matrix α' α E) (Q' : Matrix β' β E) (x : Matrix α β E) :
    incM F Q * incM F x * (incM F Q')ᵀ = incM F (Q * x * Q'ᵀ) := by
  rw [incM_mul, incM_mul]
  rfl
end PositivityTheory.ThKF0
