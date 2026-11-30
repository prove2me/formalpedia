-- Prove2me | solution 1 for GlobalTheory.RootExch.exchange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:26:08.298457+00:00
-- url     : https://prove2.me/submissions/a5d89179-0e3b-43b8-b12e-a2e9942c7918

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_b9.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PatternGroupSubgroupOrderCharacterStatement
import Definitions.hex_77.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotypicTraceEqOfOneDoubleCosetStatement
import Definitions.hex_6f.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhIUnionTrans
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_RootExch_patChar_val
import Theorems.hex_7a.hex_6b.Thm_GlobalTheory_RootExch_tr_ePat
import Theorems.hex_f4.hex_31.Thm_GlobalTheory_RootExch_exists_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_80.hex_2d.Thm_GlobalTheory_T_isotypic_trace_eq_of_one_double_coset
import Theorems.hex_c7.hex_76.Thm_GlobalTheory_T_patternGroup_subgroup_order_character
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
noncomputable section
namespace GlobalTheory.RootExch
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
private theorem card_filter_fst_eq_and_snd (W : Fin N → Prop) (p : Fin N) :
    (Finset.univ.filter fun r : Fin N × Fin N => r.1 = p ∧ W r.2).card = (Finset.univ.filter W).card := by
  refine Finset.card_bij' (fun r _ => r.2) (fun w _ => (p, w)) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hr.2
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact hw
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact Prod.ext hr.1.symm rfl
  · intro w _
    rfl
private theorem card_filter_fst_and_snd_eq (W : Fin N → Prop) (q : Fin N) :
    (Finset.univ.filter fun r : Fin N × Fin N => W r.1 ∧ r.2 = q).card = (Finset.univ.filter W).card := by
  refine Finset.card_bij' (fun r _ => r.1) (fun w _ => (w, q)) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hr.1
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨hw, trivial⟩
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    exact Prod.ext rfl hr.2.symm
  · intro w _
    rfl
section Combinatorics
variable {k s i : ℕ}
end Combinatorics
end GlobalTheory.RootExch
end
end

set_option autoImplicit false
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.RootExch
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
namespace GlobalTheory.RootExch
theorem _root_.solution (ψ : AddChar (ZMod g) ℂ) (hψ : ψ ≠ 1) (Φ₁ Φ₂ E : Fin N → Fin N → Prop) (W : Fin N → Prop)
    (p q : Fin N) (hE : ∀ a, ¬ E a a) (hpq : E p q) (hp : ¬ W p) (hq : ¬ W q)
    (i1 : ∀ a, ¬ Φ₁ a a) (i2 : ∀ a, ¬ Φ₂ a a)
    (t1 : ∀ a b c, Φ₁ a b → Φ₁ b c → Φ₁ a c) (t2 : ∀ a b c, Φ₂ a b → Φ₂ b c → Φ₂ a c)
    (t0 : ∀ a b c, (Φ₁ a b ∨ Φ₂ a b) → (Φ₁ b c ∨ Φ₂ b c) → (Φ₁ a c ∨ Φ₂ a c))
    (e1 : ∀ a b c, Φ₁ a b → Φ₁ b c → ¬ E a c) (e2 : ∀ a b c, Φ₂ a b → Φ₂ b c → ¬ E a c)
    (d1 : ∀ a b, (Φ₁ a b ∧ ¬ Φ₂ a b) ↔ (a = p ∧ W b)) (d2 : ∀ a b, (Φ₂ a b ∧ ¬ Φ₁ a b) ↔ (W a ∧ b = q))
    (c1 : ∀ w, W w → ∀ x y, (x = p ∨ (Φ₁ x p ∨ Φ₂ x p)) → (w = y ∨ (Φ₁ w y ∨ Φ₂ w y)) →
      Φ₁ x y ∧ (E x y → x = p ∧ y = q))
    (c2 : ∀ w, W w → ∀ x y, (x = w ∨ (Φ₁ x w ∨ Φ₂ x w)) → (q = y ∨ (Φ₁ q y ∨ Φ₂ q y)) →
      Φ₂ x y ∧ (E x y → x = p ∧ y = q))
    (χ : Gn g N → ℂ) (hχ : IsClass χ) : tr (ePat g N Φ₁ E ψ) χ = tr (ePat g N Φ₂ E ψ) χ := by
  obtain ⟨⟨H₁, hH₁, hc₁⟩, hu₁, ha₁⟩ := GlobalTheory.T.patternGroup_subgroup_order_character g N Φ₁ i1 t1
  obtain ⟨⟨H₂, hH₂, hc₂⟩, hu₂, ha₂⟩ := GlobalTheory.T.patternGroup_subgroup_order_character g N Φ₂ i2 t2
  obtain ⟨⟨H, hH, -⟩, -, -⟩ :=
    GlobalTheory.T.patternGroup_subgroup_order_character g N (fun a b => Φ₁ a b ∨ Φ₂ a b) (fun a h => h.elim (i1 a) (i2 a)) t0
  have hm₁ : ∀ x y : H₁, sumAt E (((x : Gn g N) : Mt g N) * ((y : Gn g N) : Mt g N)) =
      sumAt E ((x : Gn g N) : Mt g N) + sumAt E ((y : Gn g N) : Mt g N) :=
    fun x y => ha₁ E e1 hE _ _ ((hH₁ _).1 x.2) ((hH₁ _).1 y.2)
  have hm₂ : ∀ x y : H₂, sumAt E (((x : Gn g N) : Mt g N) * ((y : Gn g N) : Mt g N)) =
      sumAt E ((x : Gn g N) : Mt g N) + sumAt E ((y : Gn g N) : Mt g N) :=
    fun x y => ha₂ E e2 hE _ _ ((hH₂ _).1 x.2) ((hH₂ _).1 y.2)
  have hle₁ : H₁ ≤ H := fun x hx => (hH x).2 fun a b hab => (hH₁ x).1 hx a b fun h' => hab (Or.inl h')
  have hle₂ : H₂ ≤ H := fun x hx => (hH x).2 fun a b hab => (hH₂ x).1 hx a b fun h' => hab (Or.inr h')
  have hsplit : ∀ A B : Fin N → Fin N → Prop,
      (Finset.univ.filter fun r : Fin N × Fin N => A r.1 r.2).card =
        (Finset.univ.filter fun r : Fin N × Fin N => A r.1 r.2 ∧ B r.1 r.2).card +
          (Finset.univ.filter fun r : Fin N × Fin N => A r.1 r.2 ∧ ¬ B r.1 r.2).card := by
    intro A B
    rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun r : Fin N × Fin N => A r.1 r.2)
      (fun r : Fin N × Fin N => B r.1 r.2), Finset.filter_filter, Finset.filter_filter]
  have hcount : (Finset.univ.filter fun r : Fin N × Fin N => Φ₁ r.1 r.2).card =
      (Finset.univ.filter fun r : Fin N × Fin N => Φ₂ r.1 r.2).card := by
    rw [hsplit Φ₁ Φ₂, hsplit Φ₂ Φ₁]
    congr 1
    · congr 1
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_comm
    · have e₁ : (Finset.univ.filter fun r : Fin N × Fin N => Φ₁ r.1 r.2 ∧ ¬ Φ₂ r.1 r.2) =
          Finset.univ.filter fun r : Fin N × Fin N => r.1 = p ∧ W r.2 :=
        Finset.filter_congr fun r _ => d1 r.1 r.2
      have e₂ : (Finset.univ.filter fun r : Fin N × Fin N => Φ₂ r.1 r.2 ∧ ¬ Φ₁ r.1 r.2) =
          Finset.univ.filter fun r : Fin N × Fin N => W r.1 ∧ r.2 = q :=
        Finset.filter_congr fun r _ => d2 r.1 r.2
      rw [e₁, e₂, card_filter_fst_eq_and_snd, card_filter_fst_and_snd_eq]
  have hcard : Nat.card H₁ = Nat.card H₂ := by rw [hc₁, hc₂, hcount]
  have heq : ∀ (a : H₁) (b : H₂), (a : Gn g N) = b → patChar ψ E hE H₁ hm₁ a = patChar ψ E hE H₂ hm₂ b :=
    fun a b hab => Units.ext (by rw [patChar_val, patChar_val, hab])
  have hx₁ : ∀ h ∈ H, h ∉ H₁ → ∃ a a' : H₁, (a' : Gn g N) = h⁻¹ * a * h ∧
      patChar ψ E hE H₁ hm₁ a' ≠ patChar ψ E hE H₁ hm₁ a := by
    intro h hh hh₁
    have hB := (hH h).1 hh
    have hA := (hH h⁻¹).1 (H.inv_mem hh)
    obtain ⟨w, hw, hwq⟩ : ∃ w, W w ∧ (h : Mt g N) w q ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hh₁
      rw [hH₁]
      intro a b hab
      by_cases h2 : Φ₂ a b
      · obtain ⟨ha, rfl⟩ := (d2 a b).1 ⟨h2, hab⟩
        rw [hc a ha, Matrix.one_apply_ne fun e => hq (by rw [← e]; exact ha)]
      · exact hB a b fun h' => h'.elim hab h2
    have hpp : ((h⁻¹ : Gn g N) : Mt g N) p p = 1 := by
      rw [hA p p fun h' => h'.elim (i1 p) (i2 p), Matrix.one_apply_eq]
    exact exists_conj (Φ := fun a b => Φ₁ a b ∨ Φ₂ a b) ψ hψ hE hpq (c1 w hw) hu₁
      (Or.inr fun e => hq (by rw [← e]; exact hw)) H₁ hH₁ hm₁ h hA hB (by rw [hpp, one_mul]; exact hwq)
  have hx₂ : ∀ h ∈ H, h ∉ H₂ → ∃ b b' : H₂, (b' : Gn g N) = h⁻¹ * b * h ∧
      patChar ψ E hE H₂ hm₂ b' ≠ patChar ψ E hE H₂ hm₂ b := by
    intro h hh hh₂
    have hB := (hH h).1 hh
    have hA := (hH h⁻¹).1 (H.inv_mem hh)
    obtain ⟨w, hw, hpw⟩ : ∃ w, W w ∧ ((h⁻¹ : Gn g N) : Mt g N) p w ≠ 0 := by
      by_contra hc
      push Not at hc
      apply hh₂
      rw [← inv_mem_iff, hH₂]
      intro a b hab
      by_cases h1 : Φ₁ a b
      · obtain ⟨rfl, hb⟩ := (d1 a b).1 ⟨h1, hab⟩
        rw [hc b hb, Matrix.one_apply_ne fun e => hp (by rw [e]; exact hb)]
      · exact hA a b fun h' => h'.elim h1 hab
    have hqq : (h : Mt g N) q q = 1 := by
      rw [hB q q fun h' => h'.elim (i1 q) (i2 q), Matrix.one_apply_eq]
    exact exists_conj (Φ := fun a b => Φ₁ a b ∨ Φ₂ a b) ψ hψ hE hpq (c2 w hw) hu₂
      (Or.inl fun e => hp (by rw [e]; exact hw)) H₂ hH₂ hm₂ h hA hB (by rw [hqq, mul_one]; exact hpw)
  rw [tr_ePat ψ Φ₁ E H₁ hH₁ χ, tr_ePat ψ Φ₂ E H₂ hH₂ χ]
  have key := GlobalTheory.T.isotypic_trace_eq_of_one_double_coset (Gn g N) H H₁ H₂ (patChar ψ E hE H₁ hm₁) (patChar ψ E hE H₂ hm₂)
    hle₁ hle₂ hcard heq hx₁ hx₂ χ hχ
  simpa only [Units.val_inv_eq_inv_val, patChar_val] using key
end GlobalTheory.RootExch
