-- Prove2me | solution 1 for GlobalTheory.MomOne.UW.hasDerivAt_y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:24:07.843973+00:00
-- url     : https://prove2.me/submissions/625567cd-1444-4032-97a9-10b8c58b768a

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_76.hex_25.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_WeierstrassPAddOfNeOfDerivNeZero
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Theorems.hex_25.hex_34.Thm_P2M_GlobalTheory_MomOne_UW_g__eq_fd841f1df521
import Theorems.hex_e1.hex_68.Thm_GlobalTheory_MomOne_UW_charpoly_eq_of_isIso
import Theorems.hex_2b.hex_0a.Thm_GlobalTheory_MomOne_UW_hasDerivAt_x_of_not_mem_lattice
import Theorems.hex_2f.hex_21.Thm_GlobalTheory_hasDerivAt_derivWeierstrassP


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
    HasDerivAt M.y (M.c * (3 * M.x z ^ 2 + 2 * M.ι.symm M.W.a₂ * M.x z + M.ι.symm M.W.a₄ -
      M.ι.symm M.W.a₁ * M.y z)) z := by
  have hc : M.c ≠ 0 := h.1
  have hx := hasDerivAt_x_of_not_mem_lattice M h hz
  have hd := ((((GlobalTheory.hasDerivAt_derivWeierstrassP M.L hz).div_const (M.c ^ 3)).sub
    (hx.const_mul (M.ι.symm M.W.a₁))).sub_const (M.ι.symm M.W.a₃)).div_const 2
  refine hd.congr_deriv ?_
  rw [charpoly_eq_of_isIso M h z, g₂_eq M h]
  field_simp
  ring
end GlobalTheory.MomOne.UW
