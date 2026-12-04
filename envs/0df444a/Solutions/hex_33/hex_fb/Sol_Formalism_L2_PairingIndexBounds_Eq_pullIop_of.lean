-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.pullIop_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:36:47.563482+00:00
-- url     : https://prove2.me/submissions/e4315af0-578b-4781-af93-2b77be0b71dd

import Definitions.hex_59.hex_dd.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_GMConjTranspose
import Definitions.hex_96.hex_16.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_PullIopOf
import Theorems.hex_d5.hex_7c.Thm_Formalism_L2_PairingIndexBounds_Eq_la_img
import Theorems.hex_b9.hex_a3.Thm_Formalism_L2_PairingIndexBounds_Eq_pull_eq
import Theorems.hex_0d.hex_fb.Thm_Formalism_L2_PairingIndexBounds_Eq_al_phi
import Theorems.hex_a0.hex_03.Thm_Formalism_L2_PairingIndexBounds_Eq_pull_core
import Theorems.hex_06.hex_e8.Thm_Formalism_L2_PairingIndexBounds_Eq_phiL_isom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Matrix
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq
open Formalism.MainNotions Formalism.L2.Th1.H
variable {D : D7}
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
namespace Formalism.L2.PairingIndexBounds.Eq
theorem _root_.solution {B : Ker.Base D cc δ} (hL : B.LatAll) : PullIop D B.tor := by
  letI := D.host.cmStar
  intro N N' L L₁ L' L₁' γ γ' hN hN' s1 s2 s3 s4 G hG
  have h1 : star (γ : Matrix (Fin N) (Fin N) D.host.E) * γ = 1 := Matrix.mem_unitaryGroup_iff'.mp γ.2
  have h2 : (γ : Matrix (Fin N) (Fin N) D.host.E) * star (γ : Matrix (Fin N) (Fin N) D.host.E) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp γ.2
  have h1' : star (γ' : Matrix (Fin N') (Fin N') D.host.E) * γ' = 1 := Matrix.mem_unitaryGroup_iff'.mp γ'.2
  have h2' : (γ' : Matrix (Fin N') (Fin N') D.host.E) * star (γ' : Matrix (Fin N') (Fin N') D.host.E) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp γ'.2
  have hc := pull_core hL (phiL _ _ h1 h2 h1' h2') (phiL_isom _ _ h1 h2 h1' h2' _) (al_phi _ _ h1 h2 h1' h2')
    (⟨hN, hN', s1, s3⟩ : TaylorLogMetric.admitted D N N' L L') (⟨hN, hN', s2, s4⟩ : TaylorLogMetric.admitted D N N' L₁ L₁')
    (la_img _ _ h1 h2 h1' h2' L L') (la_img _ _ h1 h2 h1' h2' L₁ L₁') G hG
  rw [pull_eq _ _ h1 h2 h1' h2']
  exact hc
end Formalism.L2.PairingIndexBounds.Eq
