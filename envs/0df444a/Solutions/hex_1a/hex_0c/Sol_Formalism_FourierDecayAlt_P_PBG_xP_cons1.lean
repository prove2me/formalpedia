-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBG.xP_cons1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:06:15.164761+00:00
-- url     : https://prove2.me/submissions/e755f76d-692b-4838-bb64-bf7895c9a7ea

import Definitions.hex_e6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave
import Definitions.hex_ba.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LagrangeExtraction
import Definitions.hex_f2.hex_10.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGDegW
import Theorems.hex_32.hex_1d.Thm_Formalism_FourierDecayAlt_P_PBG_waveG_cons1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBG
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
variable {P : M.Par} (p : KB.Pl P Wp Wq) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (j : ℕ) (hj : j ≤ P.r)
  (w : List C.Letter) (h h' : C.LPt) (hh : D.ptSize h = j) (hh' : D.ptSize h' = j) (s : ℂ)
  (Mo : (Wd.Ix (Fin w.length) → B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp)) →ₗ[ℂ]
      (Wd.Ix (Fin w.length) → B.Mat P.k (P.r - j) → (Wq →L[ℂ] Wp)))
namespace Formalism.FourierDecayAlt.P.PBG
theorem _root_.solution (t : ℝ) (ys : List ℝ) :
    (fun e' => xP p F j hj w h hh s Mo (t :: ys) (Fin.cons 1 e')) =
      KB.waveG (p.T.bs j) s (KB.plusW ys w) (KB.onOld (⇑Mo) ys
        (fun a => KB.slv p.T F j hj ((true, t) :: KB.plusW ys w) h hh (Fin.cons 1 a))) +
      s • KB.waveG (p.T.bs j) s (KB.plusW ys w) (KB.onOld (⇑Mo) ys
        (fun a => KB.slv p.T F j hj ((true, t) :: KB.plusW ys w) h hh (Fin.cons 0 a))) := by
  funext e'
  exact waveG_cons1 (p.T.bs j) s t (KB.plusW ys w) _ e'
end Formalism.FourierDecayAlt.P.PBG
