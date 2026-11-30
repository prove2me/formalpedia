-- Prove2me | solution 1 for GlobalTheory.MomOne.UW.equation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:53:50.402021+00:00
-- url     : https://prove2.me/submissions/16391e00-12bf-4b49-b904-69869acc115d

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_76.hex_25.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_WeierstrassPAddOfNeOfDerivNeZero
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Theorems.hex_25.hex_34.Thm_P2M_GlobalTheory_MomOne_UW_g__eq_fd841f1df521
import Theorems.hex_06.hex_3c.Thm_P2M_GlobalTheory_MomOne_UW_g__eq_88f0ad0491de
import Theorems.hex_e1.hex_68.Thm_GlobalTheory_MomOne_UW_charpoly_eq_of_isIso
import Theorems.hex_ab.hex_f2.Thm_P2M_GlobalTheory_MomOne_UW_P__eq_839f542315db

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne Filter PeriodPair
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.UW
variable {q : ℕ} [Fact q.Prime] (M : Mdl q)
namespace GlobalTheory.MomOne.UW
theorem _root_.solution (h : M.Ok) {z : ℂ} (hz : z ∉ M.L.lattice) :
    M.y z ^ 2 + M.ι.symm M.W.a₁ * M.x z * M.y z + M.ι.symm M.W.a₃ * M.y z =
      M.x z ^ 3 + M.ι.symm M.W.a₂ * M.x z ^ 2 + M.ι.symm M.W.a₄ * M.x z + M.ι.symm M.W.a₆ := by
  have hc : M.c ≠ 0 := h.1
  have key := M.L.derivWeierstrassP_sq z hz
  rw [P'_eq M h z, charpoly_eq_of_isIso M h z, g₂_eq M h, g₃_eq M h] at key
  have h4 : (4 * M.c ^ 6) * ((M.y z ^ 2 + M.ι.symm M.W.a₁ * M.x z * M.y z + M.ι.symm M.W.a₃ * M.y z) -
      (M.x z ^ 3 + M.ι.symm M.W.a₂ * M.x z ^ 2 + M.ι.symm M.W.a₄ * M.x z + M.ι.symm M.W.a₆)) = 0 := by
    linear_combination key
  have h46 : (4 * M.c ^ 6) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 6 hc)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left h46)
end GlobalTheory.MomOne.UW
