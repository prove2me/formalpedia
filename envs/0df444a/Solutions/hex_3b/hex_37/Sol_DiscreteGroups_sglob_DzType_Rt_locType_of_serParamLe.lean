-- Prove2me | solution 1 for DiscreteGroups.sglob.DzType.Rt.locType_of_serParamLe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:14:50.759149+00:00
-- url     : https://prove2.me/submissions/3f61d8b2-14f2-49cc-9cda-0d1c06f3769b

import Mathlib
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
import Definitions.hex_e8.hex_08.Def_Development_DiscreteGroups_GlobalIrreducibility_LocTypeOfSerParamLe
import Theorems.hex_bd.hex_44.Thm_DiscreteGroups_sglob_DzType_Rt_one_le_nV
import Theorems.hex_75.hex_95.Thm_GlobalTheory_SerSys_ActsThrough_exists_parVec
import Theorems.hex_bb.hex_1c.Thm_GlobalTheory_SerSys_Loc_charIn_pow
import Theorems.hex_b4.hex_fe.Thm_GlobalTheory_SerSys_Loc_exists_charIn
import Theorems.hex_84.hex_7d.Thm_GlobalTheory_SerSys_Loc_has_det
import Theorems.hex_c0.hex_4c.Thm_GlobalTheory_SerSys_Loc_irrSm_det
import Theorems.hex_77.hex_0a.Thm_GlobalTheory_SerSys_Loc_prod_linear


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzType DiscreteGroups.sglob.DzType.Rt
open Polynomial GlobalTheory.GLq GlobalTheory.GLp Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders GlobalTheory.SerSys
open scoped Classical
attribute [local instance] GlobalTheory.SerSys.factTypePrime
variable {g : ℕ} [Fact g.Prime]
namespace DiscreteGroups.sglob.DzType.Rt
theorem _root_.solution {D : D7} {S : ∀ k, Sys (D.host.g k)} {rc : Corr D} (hC : LocComp D rc)
    (hP : ∀ k v, SerParamLe D.R.nV (S k).e (D.ntypes.teichC k) fun n π => D.naut.inePol (rc k v n π) (D.ntypes.tg k v)) :
    LocType D S := by
  intro i P k v
  obtain ⟨μ, χ, hμ, h1, h2⟩ := hC.2 i k v
  obtain ⟨π, hπ, h3, h4⟩ := h2 P
  obtain ⟨f, hf, hm, hd, -⟩ := Loc.exists_charIn (S k) χ 1
  obtain ⟨c, rfl⟩ : ∃ c, f = X - C c := ⟨-f.coeff 0, by rw [C_neg, sub_neg_eq_add]; exact hm.eq_X_add_C hd⟩
  refine ⟨π, χ, c, fun F hF a ha h0 => h4.exists_parVec hF ha h0, Loc.charIn_pow _ χ hf _, ?_,
    fun f' hf' => h3 ▸ hP k v _ le_rfl π hπ f' hf'⟩
  rw [h1, ← Loc.prod_linear]
  exact hP k v 1 (one_le_nV D) _ (Loc.irrSm_det hμ) _ ((Loc.has_det hμ (S k) _).2 hf)
end DiscreteGroups.sglob.DzType.Rt
