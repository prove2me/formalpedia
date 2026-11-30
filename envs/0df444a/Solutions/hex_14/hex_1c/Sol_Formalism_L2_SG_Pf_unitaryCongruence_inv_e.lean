-- Prove2me | solution 1 for Formalism.L2.SG.Pf.unitaryCongruence.inv_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:15:36.25826+00:00
-- url     : https://prove2.me/submissions/db716880-30df-4a1b-a03c-a42bc0a440a7

import Mathlib
import Definitions.hex_51.hex_fa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_HidaSetting
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Theorems.hex_e3.hex_49.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_inv
import Theorems.hex_c1.hex_69.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_mv
import Theorems.hex_aa.hex_4f.Thm_Formalism_L2_SG_Pf_unitaryCongruence_Mo_mono
import Theorems.hex_fe.hex_e3.Thm_Formalism_L2_SG_Pf_unitaryCongruence_sub_Mo
import Theorems.hex_5d.hex_19.Thm_Formalism_L2_SG_Pf_unitaryCongruence_mL_Mo
import Theorems.hex_6b.hex_d5.Thm_Formalism_L2_SG_Pf_unitaryCongruence_mv_mem
import Theorems.hex_55.hex_86.Thm_Formalism_L2_SG_Pf_unitaryCongruence_mL_mv
import Theorems.hex_e4.hex_47.Thm_Formalism_L2_SG_Pf_unitaryCongruence_inv_id
import Theorems.hex_2f.hex_78.Thm_Formalism_L2_SG_Pf_unitaryCongruence_lt_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.unitaryCongruence
open MeasureTheory NumberField Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable (I : AutInst) (g : ℕ) {r k : ℕ} (e0 : Fin r → VA I) (z0 : VA I) (bw : Fin k → VA I)
namespace Formalism.L2.SG.Pf.unitaryCongruence
theorem _root_.solution {x : I.Gf} (hx : x ∈ I.Kset)
    (hc : ∀ a : Fin r, (I.fmat x - 1) *ᵥ e0 a ∈ Mo I g (e0 '' {b | b.1 < a.1})) :
    ∀ a : Fin r, (I.fmat x⁻¹ - 1) *ᵥ e0 a ∈ Mo I g (e0 '' {b | b.1 < a.1}) := by
  have hxi : x⁻¹ ∈ I.Kset := K_inv I hx
  have key : ∀ m : ℕ, ∀ v ∈ Mo I g (e0 '' {b | b.1 < m}),
      I.fmat x⁻¹ *ᵥ v ∈ Mo I g (e0 '' {b | b.1 < m}) := by
    intro m
    induction m using Nat.strong_induction_on with
    | h m ih =>
      refine mv_mem I _ g _ _ ?_ (mL_mv I (fun y hy => K_mv I hxi hy) g (mL_Mo I))
      rintro _ ⟨b, hb, rfl⟩
      have h1 : I.fmat x⁻¹ *ᵥ e0 b = e0 b + (I.fmat x⁻¹ - 1) *ᵥ e0 b := by
        rw [Matrix.sub_mulVec, Matrix.one_mulVec]
        abel
      rw [h1, inv_id]
      refine add_mem (sub_Mo I (Set.mem_image_of_mem e0 hb)) (neg_mem ?_)
      exact Mo_mono I (Set.image_mono (lt_sub hb.le)) (ih b.1 hb _ (hc b))
  intro a
  rw [inv_id]
  exact neg_mem (key a.1 _ (hc a))
end Formalism.L2.SG.Pf.unitaryCongruence
