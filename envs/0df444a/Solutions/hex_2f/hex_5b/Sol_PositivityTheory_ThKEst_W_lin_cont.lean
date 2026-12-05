-- Prove2me | solution 1 for PositivityTheory.ThKEst.W.lin_cont
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:45:26.262637+00:00
-- url     : https://prove2.me/submissions/73a50682-e795-4aeb-8db9-4e333af2303b

import Mathlib
import Definitions.hex_e7.hex_a9.Def_Development_WeilBound_ThetaLifts_FrameEstimates_ContinuousMixedSymm
import Definitions.hex_0c.hex_2a.Def_Development_WeilBound_ThetaLifts_FrameEstimates_FinBound
import Definitions.hex_d9.hex_71.Def_Development_WeilBound_ThetaLifts_FrameEstimates_LatCpt
import Definitions.hex_51.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsOpenNsmulAdelicCompletionOfVectorSet
import Definitions.hex_1b.hex_a6.Def_Development_WeilBound_ThetaLifts_FrameEstimates_CoefBd
import Theorems.hex_05.hex_76.Thm_PositivityTheory_ThKEst_LatticeQuotientCompactness_topRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK NumberField.mixedEmbedding
open GlobalTheory.EmbChart (atPlace atPlace_mul_right evFin_atPlace)
open scoped TensorProduct ENNReal NNReal Classical
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open PositivityTheory.ThKEst.W
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
variable {E : Type} [Field E] [NumberField E] [Algebra F E] {n d : ℕ}
theorem solution (m : ((κ → AF F) × (κ → AF F)) →ₗ[AF F] Ten F E n d) : Continuous m := by
  have := PositivityTheory.ThKEst.LatticeQuotientCompactness.topRing (F := F) (E := E)
  have hm : ∀ x : (κ → AF F) × (κ → AF F), m x =
      ∑ i, x.1 i • m (Pi.single i 1, 0) + ∑ i, x.2 i • m (0, Pi.single i 1) := by
    intro x
    have hx : x = ∑ i, x.1 i • ((Pi.single i 1 : κ → AF F), (0 : κ → AF F)) +
        ∑ i, x.2 i • ((0 : κ → AF F), (Pi.single i 1 : κ → AF F)) := by
      ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    simp only [map_add, map_sum, map_smul]
  have hc : Continuous fun x : (κ → AF F) × (κ → AF F) =>
      (∑ i, x.1 i • m (Pi.single i 1, 0) + ∑ i, x.2 i • m (0, Pi.single i 1) : Matrix (Fin n) (Fin d) (AE F E)) := by
    fun_prop
  have he : (⇑m : (κ → AF F) × (κ → AF F) → Ten F E n d) = fun x =>
      (∑ i, x.1 i • m (Pi.single i 1, 0) + ∑ i, x.2 i • m (0, Pi.single i 1) : Matrix (Fin n) (Fin d) (AE F E)) :=
    funext hm
  rw [he]
  exact hc
