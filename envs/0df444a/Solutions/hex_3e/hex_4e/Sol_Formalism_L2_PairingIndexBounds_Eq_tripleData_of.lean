-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.tripleData_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T18:15:01.840767+00:00
-- url     : https://prove2.me/submissions/750fb691-e84a-49e1-a151-fdd0c0eb300c

import Definitions.hex_0e.hex_bf.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_EqPOf
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_1c.hex_bf.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_RightMoveTrianglesOfUnit
import Theorems.hex_c7.hex_73.Thm_P2M_Formalism_L2_PairingIndexBounds_Eq_formV_herm__a8053097d681


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq
open Formalism.MainNotions Formalism.L2.Th1.H
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
namespace Formalism.L2.PairingIndexBounds.Eq
theorem _root_.solution {B : Ker.Base D cc δ} (hL : B.LatAll) {N N' : ℕ}
    {L₁ L₂ L₃ : Submodule (𝓞 D.host.E) (Fin N → D.host.E)} {L₁' L₂' L₃' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)}
    (a1 : TaylorLogMetric.admitted D N N' L₁ L₁') (a2 : TaylorLogMetric.admitted D N N' L₂ L₂') (a3 : TaylorLogMetric.admitted D N N' L₃ L₃') :
    TripleData (Ker.formV (TaylorLogMetric.area (TaylorLogMetric.lamOf D cc δ)) D.what₂.Tau N N') (TaylorLogMetric.al D B.tor)
      (TaylorLogMetric.La D B.tor L₁ L₁') (TaylorLogMetric.La D B.tor L₂ L₂') (TaylorLogMetric.La D B.tor L₃ L₃') where
  herm := formV_herm' _ _ _ _
  sd₁ := (hL.1 N N' _ _ a1).1
  sd₂ := (hL.1 N N' _ _ a2).1
  sd₃ := (hL.1 N N' _ _ a3).1
  sc₁ := (hL.1 N N' _ _ a1).2
  sc₂ := (hL.1 N N' _ _ a2).2
  sc₃ := (hL.1 N N' _ _ a3).2
  i₁₂ := (hL.2 N N' _ _ _ _ a1 a2).1
  i₂₁ := (hL.2 N N' _ _ _ _ a1 a2).2
  i₁₃ := (hL.2 N N' _ _ _ _ a1 a3).1
  i₃₁ := (hL.2 N N' _ _ _ _ a1 a3).2
  i₂₃ := (hL.2 N N' _ _ _ _ a2 a3).1
  i₃₂ := (hL.2 N N' _ _ _ _ a2 a3).2
end Formalism.L2.PairingIndexBounds.Eq
