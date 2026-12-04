-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TBBx5.wv_ew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T21:02:40.637451+00:00
-- url     : https://prove2.me/submissions/627eee5f-0a6a-4255-ad12-f96ecccc5f80

import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_81.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftDegreeLemmas
import Definitions.hex_a3.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SizeAtMinusW
import Definitions.hex_d9.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeNeZeroComplex
import Definitions.hex_54.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PairingTriangular
import Definitions.hex_bc.hex_16.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OnePointBasisFundamentalDomainVolume
import Theorems.hex_34.hex_f7.Thm_Formalism_FourierDecayAlt_P_TBBx5_li_ew
import Theorems.hex_fb.hex_3b.Thm_Formalism_FourierDecayAlt_P_TBBx5_wv_nPt
import Theorems.hex_8b.hex_cb.Thm_Formalism_FourierDecayAlt_P_TBBx5_weighted_auxiliary_norm_nonneg
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TBBx5
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate ENNReal ComplexOrder
noncomputable section
open Classical
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.TBBx5
theorem _root_.solution (p : KB.Pl P Wp Wq) (nn : ℝ → ℝ) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (j : ℕ) (hj : j ≤ P.r)
    (w' : List C.Letter) (h : C.LPt) (hh : D.IsLocPt h j) :
    TBB.Ew p nn F j w' h = (C.nAux P.k P.r 0 (fun _ _ => 1) 1 h / TBB.normC nn w') *
      (p.form j hj w' (KB.slv p.T F j hj w' h hh.2) (KB.slv p.T F j hj w' h hh.2)).re := by
  rw [li_ew p nn F j hj w' h hh, wv_nPt p j hj h hh, Real.mul_self_sqrt (weighted_auxiliary_norm_nonneg P j hj h hh)]
end Formalism.FourierDecayAlt.P.TBBx5
