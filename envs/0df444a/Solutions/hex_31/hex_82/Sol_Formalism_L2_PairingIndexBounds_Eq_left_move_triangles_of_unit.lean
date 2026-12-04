-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.left_move_triangles_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:26:49.406001+00:00
-- url     : https://prove2.me/submissions/5d2858e9-12e5-4cd5-ad3c-9b6293e0ce15

import Definitions.hex_0e.hex_bf.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_EqPOf
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_1c.hex_bf.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_RightMoveTrianglesOfUnit
import Theorems.hex_3e.hex_4e.Thm_Formalism_L2_PairingIndexBounds_Eq_tripleData_of
import Theorems.hex_33.hex_fa.Thm_Formalism_L2_PairingIndexBounds_Eq_admissible_of_integral_conj_le
import Theorems.hex_e8.hex_40.Thm_Formalism_L2_PairingIndexBounds_Eq_sd0
import Theorems.hex_b0.hex_87.Thm_Formalism_L2_Th1_H_tripleFormula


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
theorem _root_.solution {B : Ker.Base D cc δ} (hL : B.LatAll) (hM : MuOneL B) : Tr0L D B.tor := by
  intro N N' L L₁ hN hN' h1 h2 G hG
  obtain ⟨S₂, S₃, hS₂, hS₃, hμ⟩ := hM N N' L L₁ hN hN' h1 h2
  have hT := tripleData_of hL (admissible_of_integral_conj_le hN hN' (sd0 N) (sd0 N')) (admissible_of_integral_conj_le hN hN' h1 (sd0 N')) (admissible_of_integral_conj_le hN hN' h2 (sd0 N'))
  funext v
  have := tripleFormula _ _ _ _ _ _ hT S₂ S₃ hS₂ hS₃ G (fun x hx z => hG.2 x hx z) v
  rw [hμ, one_mul] at this
  exact this
end Formalism.L2.PairingIndexBounds.Eq
