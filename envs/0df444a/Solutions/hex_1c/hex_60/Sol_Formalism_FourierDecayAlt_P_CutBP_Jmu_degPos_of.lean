-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.Jmu.degPos_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:41:37.348062+00:00
-- url     : https://prove2.me/submissions/f47e6e05-5386-48a9-a5c8-5a1b4c04377c

import Definitions.hex_d5.hex_c7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmuDeg
import Definitions.hex_1c.hex_c3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJmuHC
import Definitions.hex_7d.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UhMeasurableSet
import Definitions.hex_3c.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DegreeBoundOfHolomorphicContinuation
import Theorems.hex_f0.hex_33.Thm_Formalism_FourierDecayAlt_P_DDSmoothness_fdeg_eq
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutBP.Jmu
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData MeasureTheory Finset
open scoped ENNReal
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutBP.Jmu
theorem _root_.solution [CompleteSpace Wp] [CompleteSpace Wq] (hSch : SchurH) (p : KB.Pl P Wp Wq)
    (F : JFam P.k P.r Wp Wq) (lam0 : Fin (2 * P.r + P.k + 1) → ℤ) (q0 : ℕ) (hF : F.Good p.T.base lam0 q0) :
    DegPos p F lam0 q0 := by
  intro μ hμ hp
  have hG := hF μ hμ hp.1
  obtain ⟨d, hd, hS⟩ := hSch _ _ F.ε (lamOf F.sh μ) (F.A μ).H (F.A μ).σ p.T.base.μG hG.1.1 hG.1.2.1
    hG.1.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨P0, -, hw1, -⟩ := hG.1.2.2.2.2.1
  have hw0 : (F.A μ).w0 ≠ 0 := fun h => by rw [h, norm_zero] at hw1; exact zero_ne_one hw1
  show 0 < PI.BesselPeriodGGP.fdegH p.T.base.μG (F.A μ).σ (F.A μ).w0
  rw [Formalism.FourierDecayAlt.P.DDSmoothness.fdeg_eq hd hS hw0]
  exact hd
end Formalism.FourierDecayAlt.P.CutBP.Jmu
