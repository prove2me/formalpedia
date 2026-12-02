-- Prove2me | solution 1 for FixedMachinePrec.spare_slot_group_bound
-- status  : ACCEPTED   (prove)
-- author  : @kj
-- created : 2026-12-01T12:59:53.335456+00:00
-- url     : https://prove2.me/submissions/5db67d24-fb03-40ee-8107-1c78b943e52d

import Mathlib
import Definitions.hex_76.hex_f0.Def_FixedMachinePrec_Separator


open FixedMachinePrec


theorem solution {N g m : ℕ} (p : Fin N → Fin N → Prop) (W L V Z : Finset (Fin N)) (groups : Fin g → Finset (Fin N))
    (size : Z.card = m) (domain : Z ⊆ W) (inside : V ⊆ W)
    (survive : ∀ i, ∃ x ∈ V, x ∈ groups i ∧ x ∉ L)
    (reach : ∀ x ∈ V \ L, ∃ y ∈ Z, p x y)
    (up : ∀ i x, x ∈ groups i → ∀ y, p x y → y ∈ groups i)
    (apart : ∀ i j, i ≠ j → Disjoint (groups i ∩ W) (groups j ∩ W))
    (spare : ∃ e ∈ Z, ∀ x ∈ W \ L, ¬p x e) : g ≤ m-1 := by
  classical
  obtain ⟨e,he,free⟩ := spare
  have dest (i : Fin g) : ∃ y ∈ Z.erase e, y ∈ groups i := by
    obtain ⟨x,hx,hg,high⟩ := survive i
    obtain ⟨y,hy,hxy⟩ := reach x (Finset.mem_sdiff.mpr ⟨hx,high⟩)
    have ne : y ≠ e := fun eq => free x (Finset.mem_sdiff.mpr ⟨inside hx,high⟩) (eq ▸ hxy)
    exact ⟨y,Finset.mem_erase.mpr ⟨ne,hy⟩,up i x hg y hxy⟩
  choose f hf member using dest
  let slot (i : Fin g) : ↥(Z.erase e) := ⟨f i,hf i⟩
  have inj : Function.Injective slot := by
    intro i j eq;by_contra ne
    have same : f i = f j := congrArg Subtype.val eq
    have hw := domain (Finset.mem_erase.mp (hf i)).2
    exact Finset.disjoint_left.mp (apart i j ne) (Finset.mem_inter.mpr ⟨member i,hw⟩) (Finset.mem_inter.mpr ⟨same ▸ member j,hw⟩)
  have bound := Fintype.card_le_of_injective slot inj
  simpa only [Fintype.card_coe,Fintype.card_fin,Finset.card_erase_of_mem he,size] using bound
