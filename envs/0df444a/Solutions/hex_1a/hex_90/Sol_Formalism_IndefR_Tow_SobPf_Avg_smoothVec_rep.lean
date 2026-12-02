-- Prove2me | solution 1 for Formalism.IndefR.Tow.SobPf.Avg.smoothVec_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:27:47.710944+00:00
-- url     : https://prove2.me/submissions/783685f5-237c-423e-bce6-76425bb37118

import Definitions.hex_96.hex_36.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ContOnPIterAvgTerm
import Definitions.hex_49.hex_9c.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_ArvOSobPfAvg
import Theorems.hex_dd.hex_b1.Thm_Formalism_IndefR_Tow_SobPf_Avg_contDiff_avgTerm
import Theorems.hex_3c.hex_35.Thm_Formalism_IndefR_Tow_SobPf_smooth_oneProd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult
  MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexOrder
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.SobPf
open Formalism.IndefR.Tow.SobPf.Avg
variable {X F : Type*} [TopologicalSpace X] [SecondCountableTopology X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [NormedAddCommGroup F]
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
namespace Formalism.IndefR.Tow.SobPf.Avg
theorem _root_.solution {G : Matrix (Fin n) (Fin n) ℂ} (hG : IsUnit G.det) {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
    (hπ : IsGRep G π) {w : H} (hw : SmoothVec (lieG G) π w) {k : Fin n → Fin n → ℂ}
    (hk : Matrix.of k ∈ Formalism.QuantumDeterminants.UH G) : SmoothVec (lieG G) π (π (Matrix.of k) w) := by
  intro d Xs hXs
  have h := contDiff_avgTerm (p := fun _ => (1 : ℂ)) hG hπ hw hXs hk
  show ContDiff ℝ ∞ fun t => π (oneProd Xs t) (π (Matrix.of k) w)
  have e : (fun t => π (oneProd Xs t) (π (Matrix.of k) w)) = fun t => avgTerm π (fun _ => (1 : ℂ)) w Xs t k := by
    funext t
    show π (oneProd Xs t) (π (Matrix.of k) w) = (1 : ℂ) • π (oneProd Xs t * Matrix.of k) w
    rw [one_smul, hπ.2.1 _ (smooth_oneProd hπ hw Xs hXs t).2 _ hk]
    rfl
  rw [e]
  exact h
end Formalism.IndefR.Tow.SobPf.Avg
