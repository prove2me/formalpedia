-- Prove2me | solution 1 for GlobalTheory.T.topDensity_cutoff_eventually_eq_smoothCoefficient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:09:16.904295+00:00
-- url     : https://prove2.me/submissions/fa729736-4627-43b6-ae16-1ad325225041

import Mathlib
import Definitions.hex_9a.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TopDensityCutoffEventuallyEqSmoothCoefficient
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_11.hex_df.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TopDensityCutoffEventuallyEqSmoothCoefficientStatement
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_41.hex_92.Thm_GlobalTheory_TopVec_Ew_cutF_eventually_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] (P : M.Par) (p : KB.Pl P Wp Wq) (Cb : ℝ) (f : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (χ : ℝ → ℝ) (w : List C.Letter), KB.InDDplus2 P p.l0 p.T.base Cb p.Θ → C6.IsCut0 χ → B.CkOn ⊤ (B.GV P.k P.r) f → KB.CutWord P p.l0 w → ∀ᵐ c : Fin (P.r + 1) → ℂ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), TBB.Ew p (fun _ => 1) (D.cutF p.T.base χ f ε) (P.r + 1) w (TBB.bigPt P.r c) = TBB.Ew p (fun _ => 1) f (P.r + 1) w (TBB.bigPt P.r c) := by
  first | exact @GlobalTheory.TopVec.Ew_cutF_eventually_eq | exact GlobalTheory.TopVec.Ew_cutF_eventually_eq | (intros; apply GlobalTheory.TopVec.Ew_cutF_eventually_eq <;> assumption)
end _root_.GlobalTheory.T
