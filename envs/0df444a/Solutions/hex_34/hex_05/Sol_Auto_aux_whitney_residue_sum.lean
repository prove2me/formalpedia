-- Prove2me | solution 1 for Auto.aux_whitney_residue_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:20:33.838923+00:00
-- url     : https://prove2.me/submissions/26e8b0f5-0d83-4c19-b4b7-926b3685f5ff

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_f3.hex_72.Thm_Auto_aux_whitney_residue_length
public import Theorems.hex_55.hex_8e.Thm_Auto_aux_whitney_residue_mod
public import Theorems.hex_19.hex_0d.Thm_Auto_aux_whitney_residue_div

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution {α : Type*} [AddCommMonoid α]
    (f : ℕ → α) (J : ℕ) :
    (∑ j ∈ Finset.range J, f j) =
      ∑ s : Fin 11, ∑ q ∈ Finset.range ((J + 10 - s.1) / 11),
        f (11 * q + s.1) := by
  classical
  let S : Finset (Sigma fun _ : Fin 11 => ℕ) :=
    Finset.univ.sigma fun s => Finset.range ((J + 10 - s.1) / 11)
  have hsum : (∑ x ∈ S, f (11 * x.2 + x.1.1)) =
      ∑ s : Fin 11, ∑ q ∈ Finset.range ((J + 10 - s.1) / 11),
        f (11 * q + s.1) := by
    simp [S, Finset.sum_sigma]
  rw [← hsum]
  refine Finset.sum_bij' (fun j _ => ⟨⟨j % 11, Nat.mod_lt _ (by omega)⟩, j / 11⟩)
    (fun x _ => 11 * x.2 + x.1.1) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [S, Finset.mem_sigma, Finset.mem_univ, true_and]
    simp only [Finset.mem_range]
    have hj' : j < J := Finset.mem_range.mp hj
    exact (aux_whitney_residue_length J (j / 11) (j % 11)).2 (by omega)
  · intro x hx
    simp only [Finset.mem_range]
    simp only [S, Finset.mem_sigma] at hx
    have hxq : x.2 < (J + 10 - x.1.1) / 11 := Finset.mem_range.mp hx.2
    exact (aux_whitney_residue_length J x.2 x.1.1).1 hxq
  · intro j hj
    change 11 * (j / 11) + j % 11 = j
    omega
  · intro x hx
    simp only [S, Finset.mem_sigma] at hx
    rcases x with ⟨⟨s, hs⟩, q⟩
    dsimp at hx ⊢
    exact Sigma.ext (aux_whitney_residue_mod ⟨s, hs⟩ q)
      (heq_of_eq (aux_whitney_residue_div ⟨s, hs⟩ q))
  · intro j hj
    change f j = f (11 * (j / 11) + j % 11)
    congr 1
    omega
end Auto
