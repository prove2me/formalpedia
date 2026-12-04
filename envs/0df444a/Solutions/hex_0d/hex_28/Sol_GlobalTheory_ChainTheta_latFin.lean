-- Prove2me | solution 1 for GlobalTheory.ChainTheta.latFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:41:17.117915+00:00
-- url     : https://prove2.me/submissions/ac9adfde-f3aa-43b0-83ab-cd111a70cdea

import Mathlib
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_57.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteQuotOfReps
import Theorems.hex_c4.hex_55.Thm_GlobalTheory_ChainTheta_semilocal_reps
import Theorems.hex_b4.hex_d4.Thm_GlobalTheory_ChainTheta_finite_quot_of_reps
import Theorems.hex_14.hex_9d.Thm_GlobalTheory_ChainTheta_homG_fg
import Theorems.hex_8c.hex_80.Thm_GlobalTheory_ChainTheta_homG_le
import Theorems.hex_b6.hex_db.Thm_GlobalTheory_ChainTheta_homAt_clear
import Theorems.hex_ed.hex_e4.Thm_GlobalTheory_ChainTheta_homAt_div

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.ChainTheta
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
variable {E : Type} [Field E] [NumberField E]
variable [StarRing E] {a b : ℕ}
namespace GlobalTheory.ChainTheta
theorem _root_.solution (X : Fields) (a b : ℕ) (Sall : Finset (HeightOneSpectrum (𝓞 X.E))) : LatFin (X := X) a b Sall := by
  intro N N' c c' hN hN' _ hc'
  obtain ⟨F, hF, hFM⟩ := semilocal_reps Sall (homG N N') (homAt Sall N N') (homG_fg N N' hN.1 hN'.1) (homG_le Sall N N')
    (fun x hx P hP => homAt_clear Sall N N' hN.1.fg x hx P hP) c' hc' (fun x hx j hj => homAt_div Sall N N' c' hc' x hx j hj)
  exact finite_quot_of_reps _ c c' F hF hFM
end GlobalTheory.ChainTheta
