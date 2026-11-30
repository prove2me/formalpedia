-- Prove2me | solution 1 for MacMahon.classify_degree_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:29:55.182464+00:00
-- url     : https://prove2.me/submissions/56c681ac-9d98-459e-a0da-6525d5250cf0

module
public import Definitions.hex_08.hex_7e.Def_MacMahon_Structure
public import Definitions.hex_05.hex_3c.Def_MacMahon_Partitions
public import Definitions.hex_4a.hex_3c.Def_MacMahon_Classification
public import Theorems.hex_64.hex_e3.Thm_MacMahon_row_relabel
public import Theorems.hex_45.hex_5d.Thm_MacMahon_partition_cover_relabel
public import Theorems.hex_15.hex_b6.Thm_MacMahon_no_normalized_doubled_edge
public import Theorems.hex_91.hex_e8.Thm_MacMahon_normalized_triangle_closes
public import Theorems.hex_bd.hex_bb.Thm_MacMahon_winner_two_triangles
public import Theorems.hex_d5.hex_71.Thm_MacMahon_winners_iff_two_triangles

section
@[expose] public section
namespace MacMahon
open scoped BigOperators
private lemma row_shape (f : Label → ℕ) (hz : f 0 = 0) (hs : ∑ i, f i = 2) :
    (∃ i, i ≠ 0 ∧ f i = 2) ∨
    (∃ i j, i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j ∧ f i = 1 ∧ f j = 1) := by
  obtain ⟨i, _, hi⟩ := Finset.sum_pos_iff.mp (show 0 < ∑ i, f i by omega)
  have hi0 : i ≠ 0 := by rintro rfl; omega
  have hib : f i ≤ 2 := by
    calc f i ≤ ∑ j, f j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
         _ = 2 := hs
  by_cases hi2 : f i = 2
  · exact Or.inl ⟨i, hi0, hi2⟩
  have hi1 : f i = 1 := by omega
  have hrest : ∑ j ∈ Finset.univ.erase i, f j = 1 := by
    have := Finset.sum_erase_add (Finset.univ) f (Finset.mem_univ i)
    omega
  obtain ⟨j, hj, hjp⟩ := Finset.sum_pos_iff.mp
    (show 0 < ∑ j ∈ Finset.univ.erase i, f j by omega)
  have hj0 : j ≠ 0 := by rintro rfl; omega
  have hjb : f j ≤ 1 := by
    calc f j ≤ ∑ k ∈ Finset.univ.erase i, f k :=
           Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj
         _ = 1 := hrest
  exact Or.inr ⟨i, j, hi0, hj0, (Finset.mem_erase.mp hj).1.symm, hi1, by omega⟩
set_option maxHeartbeats 1000000 in
/-- Two local configurations suffice after permuting the labels. -/
private lemma classify_normalized (a : Inventory) (hz : DiagonalZero a)
    (hr : ∀ i, row a i = 2) (hs : ∀ i j, a (i,j) = a (j,i))
    (hp : ∀ b : Fin 10, 0 < ∑ p : Pair, winner b p * a p)
    (hn : a (0,1) = 2 ∨ (a (0,1) = 1 ∧ a (0,2) = 1)) : a = winner 0 := by
  rcases hn with hdouble | ⟨h01, h02⟩
  · exact (no_normalized_doubled_edge a hz hr hs hp hdouble).elim
  have h12 := normalized_triangle_closes a hz hr hs hp h01 h02
  clear hp
  norm_num [DiagonalZero, row, Fin.forall_fin_succ, Fin.sum_univ_succ] at hz hr hs
  funext ⟨i, j⟩
  fin_cases i <;> fin_cases j <;>
    (dsimp only at *; have s3 : (Fin.succ 2 : Label) = 3 := rfl; have s4 : ((Fin.succ 2).succ : Label) = 4 := rfl; have s5 : ((Fin.succ 2).succ.succ : Label) = 5 := rfl; have h0 : ∀ h, (⟨0, h⟩ : Label) = 0 := fun _ => rfl; have h1 : ∀ h, (⟨1, h⟩ : Label) = 1 := fun _ => rfl; have h2 : ∀ h, (⟨2, h⟩ : Label) = 2 := fun _ => rfl; have h3 : ∀ h, (⟨3, h⟩ : Label) = 3 := fun _ => rfl; have h4 : ∀ h, (⟨4, h⟩ : Label) = 4 := fun _ => rfl; have h5 : ∀ h, (⟨5, h⟩ : Label) = 5 := fun _ => rfl; simp only [s3, s4, s5, h0, h1, h2, h3, h4, h5] at *; norm_num [winner, twoTriangles, triple, Fin.ext_iff, Fin.val_succ]; omega)
end MacMahon
end
end

set_option autoImplicit true
@[expose] public section
public section
open MacMahon
open scoped BigOperators
namespace MacMahon
theorem _root_.solution (a : Inventory) (hz : DiagonalZero a)
    (hr : ∀ i, row a i = 2) (hs : ∀ i j, a (i,j) = a (j,i))
    (hp : ∀ b : Fin 10, 0 < ∑ p : Pair, winner b p * a p) :
    ∃ b : Fin 10, a = winner b := by
  suffices he : ∃ e : Equiv.Perm Label, relabel e a = winner 0 by
    obtain ⟨e, he⟩ := he
    apply (winners_iff_two_triangles a).mpr
    refine ⟨(triple 0).map e.toEmbedding, by simp [(winner_two_triangles 0).1], ?_⟩
    funext p
    have hh := congrFun he (e.symm p.1, e.symm p.2)
    simpa [relabel, winner, twoTriangles] using hh
  have normalize (e : Equiv.Perm Label)
      (hn : relabel e a (0,1) = 2 ∨
        (relabel e a (0,1) = 1 ∧ relabel e a (0,2) = 1)) :
      relabel e a = winner 0 :=
    classify_normalized (relabel e a) (fun i => hz (e i))
      (fun i => (row_relabel e a i).trans (hr (e i)))
      (fun i j => hs (e i) (e j)) (partition_cover_relabel e a hp) hn
  rcases row_shape (fun j => a (0,j)) (hz 0) (hr 0) with
    ⟨i, hi0, hi⟩ | ⟨i, j, hi0, hj0, hij, hi, hj⟩
  · let e : Equiv.Perm Label := Equiv.swap 1 i
    have he0 : e 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by decide) hi0.symm
    refine ⟨e, normalize e (Or.inl ?_)⟩
    simpa [relabel, he0, e] using hi
  · let f : Fin 3 → Label := ![0, 1, 2]
    let g : Fin 3 → Label := ![0, i, j]
    have hf : Function.Injective f := by decide +kernel
    have hg : Function.Injective g := by
      simp [Function.Injective, Fin.forall_fin_succ, g,
        hi0, hj0, hij, hi0.symm, hj0.symm, hij.symm]
    obtain ⟨e, he⟩ := Equiv.Perm.exists_extending_pair f g hf hg
    have he0 : e 0 = 0 := he 0
    have he1 : e 1 = i := he 1
    have he2 : e 2 = j := he 2
    refine ⟨e, normalize e (Or.inr ?_)⟩
    simpa [relabel, he0, he1, he2] using And.intro hi hj
end MacMahon
