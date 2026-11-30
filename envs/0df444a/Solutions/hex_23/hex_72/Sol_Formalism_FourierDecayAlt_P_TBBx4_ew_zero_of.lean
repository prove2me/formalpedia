-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TBBx4.ew_zero_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T05:17:43.18227+00:00
-- url     : https://prove2.me/submissions/5c306675-7aa8-4af3-9a35-b05fb47cccbb

import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_45.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TriangleInequalityAtPlace
import Definitions.hex_ad.hex_b6.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_BlockMinorSumCounterexample
import Definitions.hex_04.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularityAtPlaceOfSubadditive
import Theorems.hex_24.hex_2b.Thm_Formalism_FourierDecayAlt_P_TBBx4_ew_not_loc
import Theorems.hex_df.hex_64.Thm_Formalism_FourierDecayAlt_P_TBBx4_V_zero
import Theorems.hex_51.hex_48.Thm_Formalism_FourierDecayAlt_P_TBBx2_Tri_Ew_top
import Theorems.hex_32.hex_f0.Thm_Formalism_FourierDecayAlt_P_TBBx2_Tri_hsVec_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TBBx4
open MeasureTheory Filter Topology Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TBB
open scoped ENNReal ComplexConjugate
noncomputable section
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq] {P : M.Par}
namespace Formalism.FourierDecayAlt.P.TBBx4
theorem _root_.solution (p : KB.Pl P Wp Wq) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) {γ : C.LPt}
    (hγ : ¬ (D.IsLocPt γ (P.r + 1) ∧ 0 < Gp p γ)) : Ew p (fun _ => 1) F (P.r + 1) [] γ = 0 := by
  by_cases hl : D.IsLocPt γ (P.r + 1)
  · rw [TBBx2.Tri.Ew_top p F hl, V_zero p F hγ, TBBx2.Tri.hsVec_zero]
    simp
  · exact ew_not_loc p F hl
end Formalism.FourierDecayAlt.P.TBBx4
