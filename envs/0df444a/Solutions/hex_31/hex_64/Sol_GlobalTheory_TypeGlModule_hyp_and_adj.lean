-- Prove2me | solution 1 for GlobalTheory.TypeGlModule.hyp_and_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T08:02:38.800298+00:00
-- url     : https://prove2.me/submissions/57e5f225-fe21-4063-a15f-7da228d98dc6

import Mathlib
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_9c.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DiagonalTransferAction
import Definitions.hex_f3.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HypAndAdj
import Theorems.hex_d9.hex_e2.Thm_Formalism_FourierDecayAlt_P5_Kfp_EB_adj
import Theorems.hex_ba.hex_67.Thm_Formalism_FourierDecayAlt_P_FrameExtension_prod_Icc_fin
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_b0.hex_ef.Thm_Formalism_FourierDecayAlt_P_frame_general_linear
import Theorems.hex_8f.hex_cd.Thm_Formalism_FourierDecayAlt_P_lie_stabilizer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
open Formalism.REAL (qdet GlRel IsHW)
open GlobalTheory GlobalTheory.TypeGlModule
namespace GlobalTheory.TypeGlModule
theorem _root_.solution :
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (n r : ℕ)
      (z : (Fin (2 * r + (n + 1) + 1) → ℂ)) (π : Mx (n + 1) r → (V →L[ℂ] V)) (u : ℕ → ℝ) (β : ℂ)
      (L : Fin (n + 1) → ℤ) (B : Fin (n + 1) → (Fin (2 * r + (n + 1) + 1) → ℂ)),
      inWb (n + 1) r z → 0 < Tz (n + 1) r z → IsType (n + 1) r z π u → StrictAnti L →
      (∀ j : Fin (n + 1), (u ((j : ℕ) + 1) : ℂ) - ((n + 1 : ℕ) : ℂ) / 2 + 1 / 2 = β + (L j : ℂ)) →
      IsFrameOf (n + 1) r [z] B →
      Hyp (EB π B) β L ∧ ∀ a b x y, inner ℂ (EB π B a b x) y = inner ℂ x (EB π B b a y) := by
  intro V _ _ _ n r z π u β L B hz hT hty hL hu hB
  obtain ⟨hnt, hrep, hcont, hunit, hirr, hcap⟩ := hty
  have hR : IsRepW (n + 1) r z π := ⟨hrep, hcont⟩
  obtain ⟨hgl, hq⟩ := Formalism.FourierDecayAlt.P.frame_general_linear V (n + 1) r (n + 1) z π B hR hB
  refine ⟨?_, fun a b x y => Formalism.FourierDecayAlt.P5.Kfp.EB_adj hrep hcont hunit hB a b x y⟩
  refine ⟨hgl, ⟨hnt, fun S hS =>
    hirr S (Formalism.FourierDecayAlt.P.lie_stabilizer V (n + 1) r z π B hz hT hR hB S hS)⟩, hL, ?_⟩
  intro w v
  rw [← hq w v, hcap B hB w v, Formalism.FourierDecayAlt.P.FrameExtension.prod_Icc_fin]
  congr 1
  unfold cpol shf
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [← hu j]
  ring
end GlobalTheory.TypeGlModule
