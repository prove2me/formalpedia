-- Prove2me | solution 1 for MacMahon.universal_col_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:41:17.351481+00:00
-- url     : https://prove2.me/submissions/d907b3a0-3b5a-4c79-a484-71dd85a93158

module
public import Definitions.hex_5b.hex_f9.Def_MacMahon_Counting
public import Definitions.hex_33.hex_24.Def_MacMahon_Arithmetic
public import Theorems.hex_b0.hex_e3.Thm_MacMahon_universal_pair_bound
public import Theorems.hex_38.hex_71.Thm_MacMahon_total_rows

set_option autoImplicit true
@[expose] public section
public section
open MacMahon
open scoped BigOperators
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace MacMahon
theorem _root_.solution (a : Inventory) (hz : DiagonalZero a) (h : Universal a)
    (j : Label) : 3 * col a j + 40 ≤ 4 * total a := by
  have hp : ∀ i : Label, i ≠ j →
      row a i + col a j + a (j,i) + 8 ≤ total a + 2*a (i,j) :=
    fun i hij => universal_pair_bound a hz h i j hij
  have ht := total_rows a
  have hr : row a j = ∑ i, a (j,i) := rfl
  have hc : col a j = ∑ i, a (i,j) := rfl
  have hd := hz j
  fin_cases j <;> (dsimp only at *; have s3 : (Fin.succ 2 : Label) = 3 := rfl; have s4 : ((Fin.succ 2).succ : Label) = 4 := rfl; have s5 : ((Fin.succ 2).succ.succ : Label) = 5 := rfl; have h0 : ∀ h, (⟨0, h⟩ : Label) = 0 := fun _ => rfl; have h1 : ∀ h, (⟨1, h⟩ : Label) = 1 := fun _ => rfl; have h2 : ∀ h, (⟨2, h⟩ : Label) = 2 := fun _ => rfl; have h3 : ∀ h, (⟨3, h⟩ : Label) = 3 := fun _ => rfl; have h4 : ∀ h, (⟨4, h⟩ : Label) = 4 := fun _ => rfl; have h5 : ∀ h, (⟨5, h⟩ : Label) = 5 := fun _ => rfl; simp only [h0, h1, h2, h3, h4, h5] at *; norm_num [Fin.forall_fin_succ, Fin.sum_univ_succ] at *; simp only [s3, s4, s5] at *; norm_num [Fin.ext_iff, Fin.val_succ] at *; omega)
end MacMahon
