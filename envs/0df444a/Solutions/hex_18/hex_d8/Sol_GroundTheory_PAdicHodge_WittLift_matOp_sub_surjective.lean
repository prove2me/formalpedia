-- Prove2me | solution 1 for GroundTheory.PAdicHodge.WittLift.matOp_sub_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:36:06.97765+00:00
-- url     : https://prove2.me/submissions/65af7586-34e6-4d36-a876-036179eaea9e

import Mathlib
import Definitions.hex_02.hex_80.Def_GroundTheory_PAdicHodge_SemilinearResidue
import Definitions.hex_f0.hex_42.Def_GroundTheory_PAdicHodge_WittLift
import Theorems.hex_ac.hex_99.Thm_GroundTheory_PAdicHodge_WittLift_surjective_of_mod_p
import Theorems.hex_51.hex_2f.Thm_GroundTheory_PAdicHodge_WittLift_matOp_p_smul
import Theorems.hex_c7.hex_55.Thm_GroundTheory_PAdicHodge_WittLift_resOp_smul
import Theorems.hex_f1.hex_4f.Thm_GroundTheory_PAdicHodge_WittLift_red_matOp
import Theorems.hex_36.hex_a6.Thm_GroundTheory_PAdicHodge_WittLift_red_sub
import Theorems.hex_3e.hex_20.Thm_GroundTheory_PAdicHodge_WittLift_exists_eq_p_smul_of_red
import Theorems.hex_10.hex_c4.Thm_GroundTheory_PAdicHodge_WittLift_exists_lift
import Theorems.hex_b0.hex_cf.Thm_GroundTheory_PAdicHodge_SemilinearResidue_exists_sub_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.WittLift
open WittVector Finset Matrix
variable {p : ℕ} [hp : Fact p.Prime] {k : Type*}
local notation "𝕎" => WittVector p
variable [Field k] [IsAlgClosed k] [CharP k p] {ι : Type*} [Fintype ι] {e : ℕ}
namespace GroundTheory.PAdicHodge.WittLift
theorem _root_.solution (he : 0 < e) (A : Matrix ι ι (𝕎 k)) {τ : 𝕎 k →+* 𝕎 k}
    (hτ : ∀ y, (τ y).coeff 0 = y.coeff 0 ^ p ^ e) (z : ι → 𝕎 k) :
    ∃ x, matOp A τ x - x = z := by
  obtain ⟨x, hx⟩ := surjective_of_mod_p (matOp A τ - AddMonoidHom.id _)
    (fun x => by simp [matOp_p_smul, smul_sub]) (fun z => by
      obtain ⟨xb, hxb⟩ := SemilinearResidue.exists_sub_eq (p := p) he (resOp_smul (p := p) (e := e) A) (red z)
      obtain ⟨x, rfl⟩ := exists_lift (p := p) xb
      obtain ⟨y, hy⟩ := exists_eq_p_smul_of_red (z - (matOp A τ x - x)) (by
        rw [red_sub, red_sub, red_matOp A hτ, hxb, sub_self])
      exact ⟨x, y, by simp [← hy]⟩) z
  exact ⟨x, by simpa using hx⟩
end GroundTheory.PAdicHodge.WittLift
