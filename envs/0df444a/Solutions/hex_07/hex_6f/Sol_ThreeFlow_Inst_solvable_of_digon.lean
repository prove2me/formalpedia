-- Prove2me | solution 1 for ThreeFlow.Inst.solvable_of_digon
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:16:06.913078+00:00
-- url     : https://prove2.me/submissions/82d15395-87c6-4668-b430-f30b0e9465d4

module
public import Definitions.hex_92.hex_e2.Def_ThreeFlowLib_ThreeFlowContract
public import Definitions.hex_41.hex_1e.Def_ThreeFlowLib_ThreeFlowSplit
public import Theorems.hex_7a.hex_a1.Thm_ThreeFlow_sum_bd_congr_cut
public import Theorems.hex_54.hex_d3.Thm_P2M_ThreeFlow_bd_update__889dee6f8f4a
public import Theorems.hex_3c.hex_17.Thm_ThreeFlow_zmod3_two_flips
public import Theorems.hex_fb.hex_83.Thm_SixFlow_MG_mem_cut
public import Theorems.hex_5c.hex_12.Thm_ThreeFlow_Inst_contrW_good
public import Theorems.hex_b7.hex_94.Thm_ThreeFlow_Inst_contrW_lift
public import Theorems.hex_c1.hex_af.Thm_ThreeFlow_Inst_contrW_measure
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_05.hex_ff.Thm_ThreeFlow_Inst_z_not_mem_of
public import Theorems.hex_35.hex_74.Thm_ThreeFlow_bd_congr_at
attribute [local simp] ThreeFlow.Inst.contrW_z



set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
namespace ThreeFlow.Inst
theorem _root_.solution {I : Inst V E} (ih : I.IH) (hI : I.Good) {u v : V} (huv : u ≠ v)
    (hu : u ∈ I.W) (hv : v ∈ I.W) {e1 e2 : E} (h12 : e1 ≠ e2) (he1 : e1 ∈ I.M.act)
    (he2 : e2 ∈ I.M.act)
    (hends1 : (I.M.src e1 = u ∧ I.M.tgt e1 = v) ∨ (I.M.src e1 = v ∧ I.M.tgt e1 = u))
    (hends2 : (I.M.src e2 = u ∧ I.M.tgt e2 = v) ∨ (I.M.src e2 = v ∧ I.M.tgt e2 = u)) :
    I.Solvable := by
  set A : Finset V := {u, v} with hAdef
  have ha : u ∈ A := by simp [A]
  have hAW : A ⊆ I.W := by
    intro w hw
    simp only [A, mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hu
    · exact hv
  have h2 : 2 ≤ A.card := by rw [card_pair huv]
  obtain ⟨f1, hf1⟩ := ih _ (contrW_good hI ha hAW) (contrW_measure hI ha hAW h2)
  obtain ⟨hf0, hfD, hfout, hfA⟩ := contrW_lift ha hAW hf1
  have hin1 : Inside I.M A e1 := by
    rcases hends1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by simp [A, h1], by simp [A, h2]⟩
  have hin2 : Inside I.M A e2 := by
    rcases hends2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by simp [A, h1], by simp [A, h2]⟩
  let f0 : E → ZMod 3 := fun e => if Inside I.M A e then 1 else f1 e
  have hs : ∀ e, ((I.M.src e = u ∧ I.M.tgt e = v) ∨ (I.M.src e = v ∧ I.M.tgt e = u)) →
      e ∈ I.M.act → kappa I.M (fun _ => 1) u e = 1 ∨ kappa I.M (fun _ => 1) u e = -1 := by
    intro e he hea
    rcases he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · right
      simp [kappa, hea, h1, h2, Ne.symm huv]
    · left
      simp [kappa, hea, h1, h2, huv, Ne.symm huv]
  obtain ⟨x1, x2, hx1, hx2, hx⟩ := zmod3_two_flips _ _ (I.β u - I.M.bd f0 u)
    (hs e1 hends1 he1) (hs e2 hends2 he2)
  let f : E → ZMod 3 := Function.update (Function.update f0 e1 x1) e2 x2
  have hfi : ∀ e, ¬ Inside I.M A e → f e = f1 e := by
    intro e he
    have h1 : e ≠ e1 := fun h => he (h ▸ hin1)
    have h2 : e ≠ e2 := fun h => he (h ▸ hin2)
    simp [f, f0, Function.update_of_ne h1, Function.update_of_ne h2, he]
  have hnotA : ∀ w, w ∉ A → ∀ e ∈ I.M.cut {w}, ¬ Inside I.M A e := by
    intro w hw e he hin
    rw [MG.mem_cut] at he
    simp only [mem_singleton] at he
    rcases he.2 with ⟨h1, -⟩ | ⟨-, h1⟩
    · exact hw (h1 ▸ hin.1)
    · exact hw (h1 ▸ hin.2)
  have hcutA : ∀ e ∈ I.M.cut A, ¬ Inside I.M A e := by
    intro e he hin
    rw [MG.mem_cut] at he
    rcases he.2 with ⟨-, h1⟩ | ⟨h1, -⟩
    · exact h1 hin.2
    · exact h1 hin.1
  have hbu : I.M.bd f u = I.β u := by
    have k1 := bd_update' I.M (Function.update f0 e1 x1) e2 x2 u
    have k2 := bd_update' I.M f0 e1 x1 u
    have k3 : Function.update f0 e1 x1 e2 = 1 := by
      rw [Function.update_of_ne (Ne.symm h12)]
      simp [f0, hin2]
    have k4 : f0 e1 = 1 := by simp [f0, hin1]
    change I.M.bd (Function.update (Function.update f0 e1 x1) e2 x2) u = I.β u
    rw [k1, k2, k3, k4]
    linear_combination hx
  refine ⟨f, fun e he => ?_, fun e he => ?_, ?_⟩
  · by_cases hin : Inside I.M A e
    · by_cases h1 : e = e2
      · subst h1
        simp only [f, Function.update_self]
        rcases hx2 with h | h <;> rw [h] <;> decide
      by_cases h1' : e = e1
      · subst h1'
        simp only [f, Function.update_of_ne h1, Function.update_self]
        rcases hx1 with h | h <;> rw [h] <;> decide
      · simp [f, f0, Function.update_of_ne h1, Function.update_of_ne h1', hin]
    · rw [hfi e hin]
      exact hf0 e he hin
  · have hz : I.z ∉ A := z_not_mem_of hAW
    rw [hfi e (hnotA I.z hz e he)]
    exact hfD e he
  · funext w
    by_cases hw : w ∈ A
    · simp only [A, mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hbu
      · have hsum : ∑ x ∈ A, I.M.bd f x = ∑ x ∈ A, I.M.bd f1 x :=
          sum_bd_congr_cut I.M fun e he => hfi e (hcutA e he)
        rw [hfA, sum_pair huv, hbu] at hsum
        simp only [bs, A, sum_pair huv] at hsum
        exact add_left_cancel hsum
    · rw [← hfout w hw]
      exact bd_congr_at I.M fun e he => hfi e (hnotA w hw e he)
end ThreeFlow.Inst
