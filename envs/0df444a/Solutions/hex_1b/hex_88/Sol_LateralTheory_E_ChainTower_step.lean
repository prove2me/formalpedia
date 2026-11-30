-- Prove2me | solution 1 for LateralTheory.E.ChainTower.step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:12:35.162868+00:00
-- url     : https://prove2.me/submissions/665c8e4d-43a6-4631-8296-020c60f77347

import Definitions.hex_a7.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafLevelPf
import Definitions.hex_18.hex_69.Def_Development_EtaleCohomology_EtaleSheaves_LeafRelPf
import Definitions.hex_a5.hex_b6.Def_Development_EtaleCohomology_EtaleSheaves_ChainTower
import Theorems.hex_f7.hex_65.Thm_P2M_LateralTheory_E_ChainTower___top_1909ede9c266
import Theorems.hex_75.hex_41.Thm_LateralTheory_E_ChainTower_comp_ofHom_v
import Theorems.hex_6a.hex_76.Thm_LateralTheory_E_ChainTower_V_single
import Theorems.hex_a2.hex_c6.Thm_P2M_LateralTheory_E_ChainTower_V___02ff70c779a8
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC LateralTheory.E.LeafRelPf
open LateralTheory LateralTheory.E LateralTheory.E.ChainTower
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C]
namespace LateralTheory.E.ChainTower
theorem _root_.solution {A B : CochainComplex C ℤ} (φ : A ⟶ B) (M : CochainComplex C ℤ) (k m n s : ℤ) (hk : k + 1 = m)
    (hm : m + 1 = n) (hE : El (φ.f s) M (s + k) (s + m) (s + n)) (h : Rs φ M k m n (s - 1)) : Rs φ M k m n s := by
  intro α β vα vβ hβ hα
  obtain ⟨a, b, h1, h2⟩ := hE (α.v s _ rfl) (β.v s _ rfl) (by
      rw [← δ_top rfl β s _ (s + n + 1) rfl (by omega) (fun _ _ => Or.inl (vβ _ _ _ (by omega))), hβ]; rfl) (by
      rw [← δ_top hm α s _ _ rfl rfl (fun _ _ => Or.inl (vα _ _ _ (by omega))), hα, comp_ofHom_v])
  have va := V_single a k
  have vb := V_single b m
  obtain ⟨a', b', h3, h4⟩ := h (α - (δ k m (Cochain.single a k) + (Cochain.ofHom φ).comp (Cochain.single b m) (zero_add m)))
    (β - δ m n (Cochain.single b m)) (by
      intro p q hpq hp
      rw [Cochain.sub_v, Cochain.add_v, comp_ofHom_v]
      rcases lt_or_eq_of_le (show s ≤ p by omega) with h' | h'
      · rw [vα _ _ _ h', V_δ hk s _ va _ _ _ h', vb _ _ _ h']; simp
      · subst h' hpq
        rw [δ_top hk _ s _ _ rfl rfl (fun _ _ => Or.inl (va _ _ _ (by omega))), Cochain.single_v, Cochain.single_v, h2,
          sub_self]) (by
      intro p q hpq hp
      rw [Cochain.sub_v]
      rcases lt_or_eq_of_le (show s ≤ p by omega) with h' | h'
      · rw [vβ _ _ _ h', V_δ hm s _ vb _ _ _ h']; simp
      · subst h' hpq
        rw [δ_top hm _ s _ _ rfl rfl (fun _ _ => Or.inl (vb _ _ _ (by omega))), Cochain.single_v, h1, sub_self])
    (by rw [δ_sub, δ_δ, hβ, sub_zero])
    (by rw [δ_sub, δ_add, δ_δ, zero_add, δ_ofHom_comp, hα, Cochain.comp_sub])
  refine ⟨a' + Cochain.single a k, b' + Cochain.single b m, ?_, ?_⟩
  · rw [δ_add, h3]; abel
  · rw [δ_add, Cochain.comp_add, add_add_add_comm, h4]; abel
end LateralTheory.E.ChainTower
