-- Prove2me | solution 1 for NUS.DepartingSystem.isolatedLive_card_le_anchor
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T04:39:27.567562+00:00
-- url     : https://prove2.me/submissions/90ca32c4-ac54-48af-bf70-e6476fd27788

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
import Definitions.hex_d2.hex_72.Def_NUSLean_CommonCut
import Definitions.hex_f4.hex_bd.Def_NUSLean_Contraction
import Definitions.hex_64.hex_d4.Def_NUSLean_Compression
import Theorems.hex_bc.hex_ef.Thm_NUS_DepartingSystem_isolated_mem_easy_or_proper
import Theorems.hex_95.hex_80.Thm_NUS_DepartingSystem_isolated_proper_type_injective
import Theorems.hex_26.hex_98.Thm_NUS_Bernoulli_optionOutcome_none
import Theorems.hex_31.hex_61.Thm_NUS_Bernoulli_optionOutcome_some
import Theorems.hex_75.hex_33.Thm_NUS_Bernoulli_piOptionEquivProd_symm_apply
attribute [local simp] NUS.Bernoulli.optionOutcome_none
attribute [local simp] NUS.Bernoulli.optionOutcome_some
attribute [local simp] NUS.Bernoulli.piOptionEquivProd_symm_apply



set_option autoImplicit false
open NUS
open MinimalNUS
namespace NUS
namespace DepartingSystem
theorem _root_.solution {p n : ℕ}
    {S : MinimalNUS p n} {P : S.Pairing} {C V : Type*}
    [Fintype C] [DecidableEq C] [Fintype V] [DecidableEq V]
    (st : CompressionState S P C V) {M : ℤ} (hM : st.CoreBound M)
    (D : DepartingSystem P st.blocks) (i : V) (hnd : ¬D.IsDirectAnchor i) :
    (st.isolatedLive (8 * M)).card ≤
      1 + (D.easyLabels i).card + (D.properTypes i).card := by
  classical
  let Iso := st.isolatedLive (8 * M)
  let I : Finset (OtherLabel i) := Finset.univ.filter fun j => j.1 ∈ Iso
  let A : Finset (OtherLabel i) := I.filter fun j => j ∈ D.easyLabels i
  let B : Finset (OtherLabel i) := I.filter fun j => j ∉ D.easyLabels i
  let τ : OtherLabel i → Multiset V := fun j => D.liveType (anchorPair i j)
  have hIcard : Iso.card ≤ I.card + 1 := by
    have hIeq : I = Iso.subtype fun v => v ≠ i := by
      ext j
      simp [I]
    have hfilter : (Iso.filter fun v => v ≠ i) = Iso.erase i := by
      ext v
      simp [ne_eq, and_comm]
    rw [hIeq, Finset.card_subtype, hfilter]
    by_cases hi : i ∈ Iso
    · have he := Finset.card_erase_add_one hi
      omega
    · rw [Finset.erase_eq_self.mpr hi]
      omega
  have hsplit : A.card + B.card = I.card := by
    simpa [A, B] using I.card_filter_add_card_filter_not
      (fun j : OtherLabel i => j ∈ D.easyLabels i)
  have hA : A.card ≤ (D.easyLabels i).card := by
    apply Finset.card_le_card
    intro j hj
    exact (Finset.mem_filter.mp hj).2
  have hBproper : B ⊆ D.properLabels i := by
    intro j hj
    have hjI := (Finset.mem_filter.mp hj).1
    have hjne := (Finset.mem_filter.mp hj).2
    have hjiso : j.1 ∈ st.isolatedLive (8 * M) := by
      simpa [I, Iso] using hjI
    rcases D.isolated_mem_easy_or_proper st hM i hnd j hjiso with he | hp
    · exact absurd he hjne
    · exact hp
  have hτinj : Set.InjOn τ (B : Set (OtherLabel i)) := by
    intro j hj k hk heq
    apply D.isolated_proper_type_injective st hM i
    · exact ⟨hBproper (Finset.mem_coe.mp hj), by
        have hjI := (Finset.mem_filter.mp (Finset.mem_coe.mp hj)).1
        simpa [I, Iso] using hjI⟩
    · exact ⟨hBproper (Finset.mem_coe.mp hk), by
        have hkI := (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).1
        simpa [I, Iso] using hkI⟩
    · exact heq
  have hBimage : (B.image τ).card = B.card := by
    apply Finset.card_image_of_injOn
    intro j hj k hk heq
    exact hτinj (Finset.mem_coe.mpr hj) (Finset.mem_coe.mpr hk) heq
  have himage : B.image τ ⊆ D.properTypes i := by
    intro ν hν
    obtain ⟨j, hjB, rfl⟩ := Finset.mem_image.mp hν
    rw [DepartingSystem.properTypes]
    exact Finset.mem_image.mpr ⟨j, hBproper hjB, rfl⟩
  have hB : B.card ≤ (D.properTypes i).card := by
    rw [← hBimage]
    exact Finset.card_le_card himage
  change Iso.card ≤ 1 + (D.easyLabels i).card + (D.properTypes i).card
  omega
end DepartingSystem
end NUS
