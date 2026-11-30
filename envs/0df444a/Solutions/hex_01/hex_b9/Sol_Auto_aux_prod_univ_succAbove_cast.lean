-- Prove2me | solution 1 for Auto.aux_prod_univ_succAbove_cast
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:36:46.900695+00:00
-- url     : https://prove2.me/submissions/8843245a-fc72-4a29-931e-9a9ebab7f423

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (A : Fin γ.k → ℝ) :
    let hK : γ.k - 1 + 1 = γ.k := Nat.sub_add_cancel γ.one_le_k
    let i' : Fin (γ.k - 1 + 1) := Fin.cast hK.symm i
    let e : Fin (γ.k - 1) → Fin γ.k := fun r => Fin.cast hK (i'.succAbove r)
    (∏ m, A m) = A i * ∏ r : Fin (γ.k - 1), A (e r) := by
  dsimp
  let hK : γ.k - 1 + 1 = γ.k := Nat.sub_add_cancel γ.one_le_k
  let i' : Fin (γ.k - 1 + 1) := Fin.cast hK.symm i
  let A' : Fin (γ.k - 1 + 1) → ℝ := fun m => A (Fin.cast hK m)
  have hcast : (∏ m : Fin γ.k, A m) = ∏ m : Fin (γ.k - 1 + 1), A' m := by
    symm
    apply Fintype.prod_equiv (finCongr hK) A' A
    intro m
    simp [A']
  calc
    (∏ m, A m) = ∏ m : Fin (γ.k - 1 + 1), A' m := hcast
    _ = A' i' * ∏ r : Fin (γ.k - 1), A' (i'.succAbove r) :=
      Fin.prod_univ_succAbove A' i'
    _ = A i * ∏ r : Fin (γ.k - 1), A (Fin.cast hK (i'.succAbove r)) := by
      simp [A', i']
end Auto
