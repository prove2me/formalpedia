-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.QQA.t_zero_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:57:38.717244+00:00
-- url     : https://prove2.me/submissions/2254c151-1266-4265-a8a8-0bd60ffa40d9

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Definitions.hex_ab.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentSpec
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_2f.hex_9a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGCoreGTRadAdj
import Definitions.hex_37.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDSQQAdj
import Theorems.hex_10.hex_f7.Thm_Formalism_FourierDecayAlt_P_CutSE_QQA_smoothLev_mono
import Theorems.hex_e9.hex_a4.Thm_Formalism_FourierDecayAlt_P_CutSE_QQA_tL_eq_zero_local
import Theorems.hex_fb.hex_55.Thm_Formalism_FourierDecayAlt_P5_radSp_zero_off
import Theorems.hex_5b.hex_9f.Thm_Formalism_FourierDecayAlt_P_Qx8_Dp_open
import Theorems.hex_79.hex_b9.Thm_Formalism_FourierDecayAlt_P_Qx8_slice_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix ContDiff InnerProductSpace ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE Formalism.FourierDecayAlt.P.CutSE.QQA
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P.CutSE
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
  {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
namespace Formalism.FourierDecayAlt.P.CutSE.QQA
theorem _root_.solution (X : ActualOps k r z z' π π') (Ψ : RadSp k r z z' π π') (Y : ℂ) (a b : Fin 2)
    {x : (Fin r → ℂ) × Mx k r} {O : Set (Mx k r)} (hO : IsOpen O) (hxO : x.2 ∈ O)
    (h0 : ∀ g ∈ Glev k r (Fin.last r) ∩ O, (Ψ : Fn k r (Wq →L[ℂ] Wp)) x.1 g = 0) :
    (X.t Y a b Ψ : Fn k r (Wq →L[ℂ] Wp)) x.1 x.2 = 0 := by
  by_cases hx : x ∈ DomR k r z z'
  · rw [X.t_apply Y a b Ψ x hx]
    exact tL_eq_zero_local (hO.inter (Qx5.Dp_open k r z z'))
      (smoothLev_mono Set.inter_subset_right (Qx5.slice_smooth Ψ.2 hx.1))
      (fun g hg => h0 g ⟨hg.1, hg.2.1⟩) Y a b ⟨hx.2.1, hxO, hx.2.2⟩
  · exact Formalism.FourierDecayAlt.P5.radSp_zero_off _ hx
end Formalism.FourierDecayAlt.P.CutSE.QQA
