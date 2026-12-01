-- Prove2me | solution 1 for ThreeFlow.Inst.solvable_of_reduced
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T22:51:00.645606+00:00
-- url     : https://prove2.me/submissions/e996e5ca-3ce6-4de0-b607-b0883a857a72

module
public import Definitions.hex_bc.hex_6e.Def_ThreeFlowLib_ThreeFlowFive
public import Definitions.hex_bb.hex_76.Def_ThreeFlowLib_ThreeFlowStuck
public import Theorems.hex_21.hex_04.Thm_ThreeFlow_Inst_solvable_of_stuckP
public import Theorems.hex_d7.hex_e8.Thm_ThreeFlow_Inst_kappa_neg
public import Theorems.hex_da.hex_f1.Thm_ThreeFlow_Inst_deficient_neg
public import Theorems.hex_9f.hex_d4.Thm_ThreeFlow_Inst_neg_good
public import Theorems.hex_c6.hex_2b.Thm_ThreeFlow_Inst_solvable_of_neg
public import Theorems.hex_f2.hex_0a.Thm_ThreeFlow_Inst_neg_noTight
public import Theorems.hex_80.hex_0a.Thm_ThreeFlow_Ends_eq_of_crosses
public import Theorems.hex_b2.hex_26.Thm_ThreeFlow_Inst_acc_cases
public import Theorems.hex_1d.hex_5d.Thm_ThreeFlow_Inst_typeP_not_typeN
public import Theorems.hex_46.hex_41.Thm_ThreeFlow_Inst_typeN_neg
public import Theorems.hex_fb.hex_83.Thm_SixFlow_MG_mem_cut
public import Theorems.hex_64.hex_31.Thm_ThreeFlow_Ends_mem_cut
public import Theorems.hex_82.hex_e2.Thm_ThreeFlow_Ends_not_mem_cut
public import Theorems.hex_cf.hex_16.Thm_ThreeFlow_Ends_of_src_tgt
public import Theorems.hex_b5.hex_5d.Thm_ThreeFlow_Ends_symm
public import Theorems.hex_78.hex_28.Thm_ThreeFlow_Inst_bs_singleton
public import Theorems.hex_70.hex_38.Thm_ThreeFlow_Inst_contrRoot_z
public import Theorems.hex_cb.hex_a4.Thm_ThreeFlow_Inst_contrW_z
public import Theorems.hex_45.hex_55.Thm_ThreeFlow_Inst_d_W
public import Theorems.hex_ad.hex_83.Thm_ThreeFlow_Inst_flip_M
public import Theorems.hex_0b.hex_46.Thm_ThreeFlow_Inst_flip_S
public import Theorems.hex_c1.hex_7d.Thm_ThreeFlow_Inst_flip_z
public import Theorems.hex_06.hex_5d.Thm_ThreeFlow_Inst_forty_z
public import Theorems.hex_a8.hex_e9.Thm_ThreeFlow_Inst_mem_W
public import Theorems.hex_3d.hex_1c.Thm_ThreeFlow_Inst_other_mem_W
public import Theorems.hex_23.hex_9e.Thm_ThreeFlow_Inst_outVal_spec
public import Theorems.hex_9a.hex_e8.Thm_ThreeFlow_Inst_solvable_of_delete_roomy
public import Theorems.hex_83.hex_48.Thm_ThreeFlow_cut_union_disjoint
public import Theorems.hex_fe.hex_f6.Thm_ThreeFlow_ends_other
public import Theorems.hex_42.hex_f5.Thm_ThreeFlow_kappa_congr_val
public import Theorems.hex_53.hex_82.Thm_ThreeFlow_kappa_ne_zero_of_crosses
public import Theorems.hex_eb.hex_4e.Thm_ThreeFlow_mem_cut_iff_crosses
public import Theorems.hex_6e.hex_26.Thm_ThreeFlow_rootOK_le
public import Theorems.hex_c1.hex_7f.Thm_ThreeFlow_zmod3_ne_zero
attribute [local simp] ThreeFlow.Inst.contrRoot_z
attribute [local simp] ThreeFlow.Inst.contrW_z
attribute [local simp] ThreeFlow.Inst.flip_M
attribute [local simp] ThreeFlow.Inst.flip_S
attribute [local simp] ThreeFlow.Inst.flip_z
attribute [local simp] ThreeFlow.Inst.forty_z



set_option autoImplicit true
@[expose] public section
public section
open Finset
attribute [local instance low] Classical.propDecidable
open ThreeFlow
open SixFlow
variable {V E : Type*} [Fintype V]
open ThreeFlow.Inst
variable {I : Inst V E}
namespace ThreeFlow.Inst
theorem _root_.solution (ih : I.IH) (hI : I.Good) (hR : I.NoTight) (hdig : I.NoDigon)
    (hW2 : 2 ≤ I.W.card) (h40 : ∀ u ∈ I.W, ¬ (I.d {u} = 4 ∧ I.β u = 0))
    (hndef : ¬ Deficient (I.d {I.z}) (I.β I.z)) : I.Solvable := by
  by_cases hdel : ∃ e ∈ I.M.act, ∃ s : ZMod 3, s ≠ 0 ∧ (e ∈ I.M.cut {I.z} → s = I.D e) ∧
      ∀ u ∈ I.W, Crosses I.M {u} e → CutOK (I.d {u} - 1) (I.β u - kappa I.M (fun _ => s) u e)
  · obtain ⟨e, he, s, hs, hsD, hsing⟩ := hdel
    exact solvable_of_delete_roomy ih hI hR he hs hsD hsing
  push Not at hdel
  -- acceptance at the end of a root edge
  have hroot : ∀ u ∈ I.W, ∀ e ∈ I.M.cut {u}, e ∈ I.M.cut {I.z} →
      ¬ CutOK (I.d {u} - 1) (I.β u - kappa I.M I.D u e) := by
    intro u hu e heu hez hacc
    have huz : u ≠ I.z := (mem_W.mp hu).1
    obtain ⟨hends, hne⟩ := ends_other heu
    have hoz : other I.M u e = I.z := by
      by_contra h
      exact hends.not_mem_cut (Ne.symm huz) (Ne.symm h) hez
    rw [hoz] at hends
    obtain ⟨w, hw, hcw, hnot⟩ := hdel e hends.1 (I.D e) (hI.D_ne e hez) (fun _ => rfl)
    rcases hends.eq_of_crosses hcw with rfl | rfl
    · rw [kappa_congr_val (g := fun _ => I.D e) (h := I.D) rfl] at hnot
      exact hnot hacc
    · exact (mem_W.mp hw).1 rfl
  -- acceptance at the ends of a non-root edge
  have hpair : ∀ u ∈ I.W, ∀ v ∈ I.W, ∀ q, u ≠ v → Ends I.M q u v →
      ¬ (CutOK (I.d {u} - 1) (I.β u - -1) ∧ CutOK (I.d {v} - 1) (I.β v - 1)) := by
    intro u hu v hv q huv hq ⟨hau, hav⟩
    obtain ⟨hs, hsu, hsv⟩ := outVal_spec hq huv
    obtain ⟨w, hw, hcw, hnot⟩ := hdel q hq.1 (outVal I.M u q) hs (fun h => absurd h
      (hq.not_mem_cut (Ne.symm (mem_W.mp hu).1) (Ne.symm (mem_W.mp hv).1)))
    rcases hq.eq_of_crosses hcw with rfl | rfl
    · rw [hsu] at hnot
      exact hnot hau
    · rw [hsv] at hnot
      exact hnot hav
  have hcut1 : ∀ u ∈ I.W, CutOK (I.d {u}) (I.β u) := by
    intro u hu
    have := hI.cuts {u} (singleton_subset_iff.mpr hu) (singleton_nonempty u) (fun h => by
      rw [← h, card_singleton] at hW2
      omega)
    rwa [bs_singleton] at this
  have hacc := fun u hu => acc_cases (hcut1 u hu) (h40 u hu)
  -- every non-root vertex is a single acceptor
  have hsingle : ∀ u ∈ I.W, TypeP (I.d {u}) (I.β u) ∨ TypeN (I.d {u}) (I.β u) := by
    intro u hu
    rcases hacc u hu with ⟨h1, h2⟩ | ⟨hP, -⟩ | ⟨hN, -⟩
    · exfalso
      obtain ⟨e, he⟩ : (I.M.cut {u}).Nonempty := by
        rw [← card_pos]
        have := hcut1 u hu
        unfold CutOK at this
        simp only [d] at this
        omega
      obtain ⟨hends, hne⟩ := ends_other he
      by_cases hoz : other I.M u e = I.z
      · rw [hoz] at hends
        have hk := hroot u hu e he (hends.symm.mem_cut (Ne.symm (mem_W.mp hu).1))
        have hk0 : kappa I.M I.D u e ≠ 0 := by
          have := kappa_ne_zero_of_crosses (A := {u}) (mem_cut_iff_crosses.mp he)
            (hI.D_ne e (hends.symm.mem_cut (Ne.symm (mem_W.mp hu).1)))
          rwa [sum_singleton] at this
        rcases zmod3_ne_zero hk0 with h | h <;> rw [h] at hk
        · exact hk h1
        · exact hk h2
      · have hv := other_mem_W hI he hoz
        have n1 := hpair u hu _ hv e hne.symm hends
        have n2 := hpair _ hv u hu e hne hends.symm
        rcases hacc _ hv with ⟨h3, h4⟩ | ⟨-, h3, -⟩ | ⟨-, h3, -⟩
        · exact n1 ⟨h2, h3⟩
        · exact n1 ⟨h2, h3⟩
        · exact n2 ⟨h3, h1⟩
    · exact Or.inl hP
    · exact Or.inr hN
  -- no edge joins the two kinds
  have hPN : ∀ u ∈ I.W, ∀ v ∈ I.W, ∀ q, TypeP (I.d {u}) (I.β u) → TypeN (I.d {v}) (I.β v) →
      ¬ Ends I.M q u v := by
    intro u hu v hv q hP hN hq
    have huv : u ≠ v := fun h => typeP_not_typeN hP (h ▸ hN)
    have hu1 : CutOK (I.d {u} - 1) (I.β u - 1) := by
      rcases hacc u hu with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨hN', -⟩
      · exact h
      · exact h
      · exact (typeP_not_typeN hP hN').elim
    have hv1 : CutOK (I.d {v} - 1) (I.β v - -1) := by
      rcases hacc v hv with ⟨-, h⟩ | ⟨hP', -⟩ | ⟨-, h, -⟩
      · exact h
      · exact (typeP_not_typeN hP' hN).elim
      · exact h
    exact hpair v hv u hu q huv.symm hq.symm ⟨hv1, hu1⟩
  have hk0 : ∀ u ∈ I.W, ∀ e ∈ I.M.cut {u}, e ∈ I.M.cut {I.z} → kappa I.M I.D u e ≠ 0 := by
    intro u hu e he hez
    have := kappa_ne_zero_of_crosses (A := {u}) (mem_cut_iff_crosses.mp he) (hI.D_ne e hez)
    rwa [sum_singleton] at this
  set P := I.W.filter fun u => TypeP (I.d {u}) (I.β u)
  set N := I.W.filter fun u => TypeN (I.d {u}) (I.β u)
  by_cases hNe : N = ∅
  · -- all non-root vertices have type `(5, 1)` or `(6, -1)`
    have htype : ∀ w ∈ I.W, TypeP (I.d {w}) (I.β w) := by
      intro w hw
      rcases hsingle w hw with h | h
      · exact h
      · have : w ∈ N := mem_filter.mpr ⟨hw, h⟩
        rw [hNe] at this
        exact absurd this (notMem_empty w)
    refine solvable_of_stuckP ih hI hR hdig hW2 htype (fun u hu e he hez => ?_) hndef
    have hk := hroot u hu e he hez
    rcases zmod3_ne_zero (hk0 u hu e he hez) with h | h
    · rcases hacc u hu with ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨hN', -⟩
      · exact absurd (h ▸ h1) hk
      · exact absurd (h ▸ h1) hk
      · exact (typeP_not_typeN (htype u hu) hN').elim
    · exact h
  by_cases hPe : P = ∅
  · -- all non-root vertices have type `(5, -1)` or `(6, 1)`: negate
    have htype : ∀ w ∈ I.W, TypeN (I.d {w}) (I.β w) := by
      intro w hw
      rcases hsingle w hw with h | h
      · have : w ∈ P := mem_filter.mpr ⟨hw, h⟩
        rw [hPe] at this
        exact absurd this (notMem_empty w)
      · exact h
    refine solvable_of_neg (solvable_of_stuckP (I := I.neg) ih (neg_good hI) (neg_noTight hR)
      hdig hW2 (fun w hw => typeN_neg (htype w hw)) (fun u hu e he hez => ?_) ?_)
    · change kappa I.M (-I.D) u e = -1
      rw [kappa_neg]
      have hk := hroot u hu e he hez
      rcases zmod3_ne_zero (hk0 u hu e he hez) with h | h
      · rw [h]
      · rcases hacc u hu with ⟨-, h1⟩ | ⟨hP', -⟩ | ⟨-, h1, -⟩
        · exact absurd (h ▸ h1) hk
        · exact (typeP_not_typeN hP' (htype u hu)).elim
        · exact absurd (h ▸ h1) hk
    · change ¬ Deficient (I.d {I.z}) (-I.β I.z)
      rwa [deficient_neg]
  -- both kinds occur: the root has too large a degree
  exfalso
  have hdisj : Disjoint P N := by
    rw [disjoint_left]
    intro u hP hN
    exact typeP_not_typeN (mem_filter.mp hP).2 (mem_filter.mp hN).2
  have hunion : P ∪ N = I.W := by
    ext u
    simp only [P, N, mem_union, mem_filter]
    constructor
    · rintro (h | h)
      · exact h.1
      · exact h.1
    · intro hu
      rcases hsingle u hu with h | h
      · exact Or.inl ⟨hu, h⟩
      · exact Or.inr ⟨hu, h⟩
  have hc := cut_union_disjoint I.M hdisj
  have heb : ebtw I.M P N = 0 := by
    unfold ebtw
    rw [card_eq_zero, filter_eq_empty_iff]
    intro e he h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact hPN _ (mem_filter.mp h1).1 _ (mem_filter.mp h2).1 e (mem_filter.mp h1).2
        (mem_filter.mp h2).2 (Ends.of_src_tgt he)
    · exact hPN _ (mem_filter.mp h2).1 _ (mem_filter.mp h1).1 e (mem_filter.mp h2).2
        (mem_filter.mp h1).2 (Ends.of_src_tgt he).symm
  rw [hunion, heb] at hc
  have hPW : P ⊆ I.W := filter_subset _ _
  have hNW : N ⊆ I.W := filter_subset _ _
  have hPne : P ≠ I.W := fun h => by
    obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr hNe
    exact disjoint_left.mp hdisj (h ▸ hNW hw) hw
  have hNne : N ≠ I.W := fun h => by
    obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr hPe
    exact disjoint_left.mp hdisj hw (h ▸ hPW hw)
  have c1 := hI.cuts P hPW (nonempty_iff_ne_empty.mpr hPe) hPne
  have c2 := hI.cuts N hNW (nonempty_iff_ne_empty.mpr hNe) hNne
  have hz := rootOK_le hI.root
  rw [← d_W hI] at hz
  unfold CutOK at c1 c2
  simp only [d] at c1 c2 hz
  omega
end ThreeFlow.Inst
