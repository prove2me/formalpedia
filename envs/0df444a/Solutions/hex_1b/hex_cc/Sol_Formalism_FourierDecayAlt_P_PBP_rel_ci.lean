-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBP.rel_ci
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:15:13.235875+00:00
-- url     : https://prove2.me/submissions/61c413d2-8b04-4600-bcad-246524ad471d

import Definitions.hex_20.hex_e1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentiableAtOfPuncturedSmooth
import Definitions.hex_33.hex_46.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockRelationTwistedHeight
import Definitions.hex_d2.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasePointMemDomain
import Theorems.hex_f3.hex_ed.Thm_Formalism_FourierDecayAlt_P_PBP_rel_mulop
import Theorems.hex_71.hex_1c.Thm_Formalism_FourierDecayAlt_P_PBH_diff_rad
import Theorems.hex_10.hex_a9.Thm_Formalism_FourierDecayAlt_P_PBI_Sm_cd_inv
import Theorems.hex_f4.hex_a8.Thm_Formalism_FourierDecayAlt_P_PBP_operators_at_base_point
import Theorems.hex_b4.hex_c0.Thm_Formalism_FourierDecayAlt_P_PBP_pointWithZeroSecondCoord_mem_chart_of_restricted
import Theorems.hex_8e.hex_25.Thm_Formalism_FourierDecayAlt_P_Qx7_Rep_ci


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ComplexConjugate ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBP
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.PBH Formalism.FourierDecayAlt.P.LevelPointCoordinates
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k n ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable {π : Mx k n → (Wp →L[ℂ] Wp)} {π' : Mx k n → (Wq →L[ℂ] Wq)}
variable (hn : 1 + ρ = n) {z z' : Fin (2 * n + k + 1) → ℂ} (y : (Fin ρ → ℂ) × Mx k ρ) (hc : y.1 ∈ OmX ρ)
  (hdom : ∀ τ : ℂ, τ ≠ 0 → (pt0 hn y.1 τ, D.castM hn (ιLev k 1 ρ y.2)) ∈ DomR k n z z')
  (X : ActualOps k n z z' π π')
include hc
namespace Formalism.FourierDecayAlt.P.PBP
theorem _root_.solution : Rel (rdL hn y hdom) (mkP (X.op ⟨0, by omega⟩ 2) (X.op ⟨0, by omega⟩ 5))
    (site1 (E := Wq →L[ℂ] Wp) (kapM n k)).ci :=
  rel_mulop hn y hc hdom X 2 5 _ _ cd_inv cd_conjinv
    (fun Φ τ hτ => (operators_at_base_point hn hc hτ _ (PBH.diff_rad Φ.2 _ (pointWithZeroSecondCoord_mem_chart_of_restricted hn hc hτ))).2.2.1)
    (fun Φ τ hτ => (operators_at_base_point hn hc hτ _ (PBH.diff_rad Φ.2 _ (pointWithZeroSecondCoord_mem_chart_of_restricted hn hc hτ))).2.2.2.2.2)
end Formalism.FourierDecayAlt.P.PBP
