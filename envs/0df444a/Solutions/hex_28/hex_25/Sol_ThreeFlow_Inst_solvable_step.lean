-- Prove2me | solution 1 for ThreeFlow.Inst.solvable_step
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:52:05.545019+00:00
-- url     : https://prove2.me/submissions/e08df85f-16e3-4796-a687-ba81bd2832c5

module
public import Definitions.hex_bb.hex_76.Def_ThreeFlowLib_ThreeFlowStuck
public import Definitions.hex_29.hex_29.Def_ThreeFlowLib_ThreeFlowMain
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm
public import Theorems.hex_78.hex_28.Thm_ThreeFlow_Inst_bs_singleton
public import Theorems.hex_45.hex_55.Thm_ThreeFlow_Inst_d_W
public import Theorems.hex_e0.hex_06.Thm_ThreeFlow_Inst_exists_wEdge
public import Theorems.hex_a8.hex_e9.Thm_ThreeFlow_Inst_mem_W
public import Theorems.hex_3b.hex_73.Thm_ThreeFlow_Inst_solvable_of_W_card_le_one
public import Theorems.hex_07.hex_6f.Thm_ThreeFlow_Inst_solvable_of_digon
public import Theorems.hex_c0.hex_48.Thm_ThreeFlow_Inst_solvable_of_forty
public import Theorems.hex_e7.hex_6b.Thm_ThreeFlow_Inst_solvable_of_loop
public import Theorems.hex_ec.hex_7b.Thm_ThreeFlow_Inst_solvable_of_move
public import Theorems.hex_3e.hex_f2.Thm_ThreeFlow_Inst_solvable_of_reduced
public import Theorems.hex_b6.hex_af.Thm_ThreeFlow_Inst_solvable_of_tight
public import Theorems.hex_fe.hex_f6.Thm_ThreeFlow_ends_other
public import Theorems.hex_17.hex_7e.Thm_ThreeFlow_roomy_of_cutOK


set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
open ThreeFlow.Inst
variable {V E : Type*} [Fintype V]
namespace ThreeFlow.Inst
theorem _root_.solution {I : Inst V E} (ih : I.IH) (hI : I.Good) : I.Solvable := by
  by_cases hW : I.W.card ≤ 1
  · exact solvable_of_W_card_le_one I hI hW
  have hW2 : 2 ≤ I.W.card := by omega
  by_cases hl : ∃ e ∈ I.M.act, I.M.src e = I.M.tgt e
  · obtain ⟨e, he, hloop⟩ := hl
    exact solvable_of_loop ih hI he hloop
  have hloop : I.NoLoop := fun e he h => hl ⟨e, he, h⟩
  by_cases ht : ∃ A ⊆ I.W, 2 ≤ A.card ∧ A ≠ I.W ∧ RootOK (I.d A) (-I.bs A)
  · obtain ⟨A, hAW, h2, hne, htight⟩ := ht
    exact solvable_of_tight ih hI hAW h2 hne htight
  have hR : I.NoTight := fun A hAW h2 hne =>
    roomy_of_cutOK (hI.cuts A hAW (card_pos.mp (by omega)) hne) fun h => ht ⟨A, hAW, h2, hne, h⟩
  by_cases hd : I.NoDigon
  swap
  · unfold NoDigon at hd
    push Not at hd
    obtain ⟨e1, e2, h12, u, hu, v, hv, huv, he1, he2⟩ := hd
    exact solvable_of_digon ih hI huv hu hv h12 he1.1 he2.1 he1.2 he2.2
  by_cases h4 : ∃ u ∈ I.W, I.d {u} = 4 ∧ I.β u = 0
  · obtain ⟨u, hu, h4, hβ⟩ := h4
    exact solvable_of_forty ih hI hR hloop hd hW2 hu h4 hβ
  have h40 : ∀ u ∈ I.W, ¬ (I.d {u} = 4 ∧ I.β u = 0) := fun u hu h => h4 ⟨u, hu, h⟩
  by_cases hdef : Deficient (I.d {I.z}) (I.β I.z)
  · obtain ⟨u, hu⟩ : I.W.Nonempty := card_pos.mp (by omega)
    have hcu : CutOK (I.d {u}) (I.β u) := by
      have := hI.cuts {u} (singleton_subset_iff.mpr hu) (singleton_nonempty u) (fun h => by
        rw [← h, card_singleton] at hW2
        omega)
      rwa [bs_singleton] at this
    have hdu : 5 ≤ I.d {u} := by
      rcases hcu with h | ⟨h, -⟩ | ⟨h, hb⟩
      · omega
      · omega
      · exact absurd ⟨h, hb⟩ (h40 u hu)
    have hdz : I.d I.W ≤ 5 := by
      rw [d_W hI]
      unfold Deficient at hdef
      omega
    obtain ⟨q, hq⟩ := exists_wEdge hI hW2 hu (by omega)
    have hqc : q ∈ I.M.cut {u} := (mem_filter.mp hq).1
    obtain ⟨hends, hne⟩ := ends_other hqc
    have huv : EdgeUV I q u (other I.M u q) :=
      ⟨hends.1, hne.symm, (mem_W.mp hu).1, (mem_filter.mp hq).2, hends.2⟩
    exact solvable_of_move ih hI hR hdef huv hu (h40 u hu)
  exact solvable_of_reduced ih hI hR hd hW2 h40 hdef
end ThreeFlow.Inst
