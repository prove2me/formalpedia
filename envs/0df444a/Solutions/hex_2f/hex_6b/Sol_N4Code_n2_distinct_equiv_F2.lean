-- Prove2me | solution 1 for N4Code.n2_distinct_equiv_F2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:08:48.658935+00:00
-- url     : https://prove2.me/submissions/a8eaf426-fadb-41bf-a62c-f7466f5d033d

import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Definitions.hex_ef.hex_c1.Def_N4Code_Performance
import Definitions.hex_f1.hex_cc.Def_N4Code_Nbig
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Definitions.hex_9a.hex_fb.Def_N4Code_FiniteN
import Theorems.hex_3b.hex_e7.Thm_N4Code_F2_rows_all
import Theorems.hex_9b.hex_71.Thm_N4Code_word2_card

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {C : Code 2} (hdist : DistinctRows C) :
    Equivalent C F2 := by
  have hsurj : ∀ y : Word 2, ∃ j : Fin 4, row C j = y := by
    intro y
    have hinj : Set.InjOn (fun j : Fin 4 => row C j) (Finset.univ : Finset (Fin 4)) := by
      intro a ha b hb hrow
      by_contra hab
      exact (hdist a b hab) hrow
    have hcard : (Finset.univ.image (fun j : Fin 4 => row C j)).card =
        (Finset.univ : Finset (Word 2)).card := by
      calc
        (Finset.univ.image (fun j : Fin 4 => row C j)).card
            = (Finset.univ : Finset (Fin 4)).card := (Finset.card_image_iff).mpr hinj
        _ = 4 := by rw [Finset.card_univ]; norm_num
        _ = (Finset.univ : Finset (Word 2)).card := by rw [word2_card]
    have himg : (Finset.univ.image (fun j : Fin 4 => row C j)) =
        (Finset.univ : Finset (Word 2)) := by
      apply Finset.eq_of_subset_of_card_le
      · intro x hx
        exact Finset.mem_univ x
      · rw [hcard]
    have hy : y ∈ (Finset.univ.image (fun j : Fin 4 => row C j)) := by
      rw [himg]
      exact Finset.mem_univ y
    rcases Finset.mem_image.mp hy with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  let ρ0 : Fin 4 → Fin 4 := fun j => Classical.choose (hsurj (row F2 j))
  have hρ : ∀ j : Fin 4, row C (ρ0 j) = row F2 j :=
    fun j => Classical.choose_spec (hsurj (row F2 j))
  have hρinj : Function.Injective ρ0 := by
    intro a b hab
    have hrow : row F2 a = row F2 b := by
      calc
        row F2 a = row C (ρ0 a) := (hρ a).symm
        _ = row C (ρ0 b) := by rw [hab]
        _ = row F2 b := hρ b
    have hinjF2 : Function.Injective (fun j : Fin 4 => row F2 j) := by
      decide
    exact hinjF2 hrow
  have hρsurj : Function.Surjective ρ0 := by
    intro j
    rcases F2_rows_all (row C j) with ⟨j', hj'⟩
    refine ⟨j', ?_⟩
    have hrow' : row C (ρ0 j') = row F2 j' := hρ j'
    have heq : row C (ρ0 j') = row C j := hrow'.trans hj'
    have hinjC : Function.Injective (fun k : Fin 4 => row C k) := by
      intro a b hab
      by_contra hab'
      exact (hdist a b hab') hab
    exact hinjC heq
  let ρ : Equiv (Fin 4) (Fin 4) := Equiv.ofBijective ρ0 ⟨hρinj, hρsurj⟩
  refine ⟨ρ, Equiv.refl (Fin 2), fun _ => false, ?_⟩
  intro t
  funext j
  change F2 t j = rowPermute ρ (C t) j
  have hrowj : row C (ρ j) = row F2 j := hρ j
  have hf : (row C (ρ j)) t = (row F2 j) t := congrFun hrowj t
  simpa [row, rowPermute, colBit] using hf.symm
end N4Code
