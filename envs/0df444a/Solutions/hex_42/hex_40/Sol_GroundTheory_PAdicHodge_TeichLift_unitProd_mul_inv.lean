-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.unitProd_mul_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:36:51.599125+00:00
-- url     : https://prove2.me/submissions/51123c17-ddee-402a-9170-12d632a43c59

import Mathlib
import Definitions.hex_f6.hex_91.Def_GroundTheory_PAdicHodge_IsUnitOfRadOfMultEqZero
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_9d.hex_77.Thm_GroundTheory_PAdicHodge_TeichLift_normUnit_mul_inv
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
variable {ρ0 : Set.Ioo (0 : ℝ) 1}
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (l : List T.Pt) : T.unitProd ρ0 l * T.unitProdInv ρ0 l = 1 := by
  induction l with
  | nil => simp [unitProd, unitProdInv]
  | cons P l ih =>
    simp only [unitProd, unitProdInv, List.map_cons, List.prod_cons] at ih ⊢
    rw [show T.normUnit P.2 ρ0 * (l.map fun P => T.normUnit P.2 ρ0).prod *
      (T.normUnitInv (ξ := P.1) ρ0 * (l.map fun P => T.normUnitInv (ξ := P.1) ρ0).prod) =
      (T.normUnit P.2 ρ0 * T.normUnitInv (ξ := P.1) ρ0) *
      ((l.map fun P => T.normUnit P.2 ρ0).prod * (l.map fun P => T.normUnitInv (ξ := P.1) ρ0).prod)
      by ring, T.normUnit_mul_inv, ih, one_mul]
end GroundTheory.PAdicHodge.TeichLift
