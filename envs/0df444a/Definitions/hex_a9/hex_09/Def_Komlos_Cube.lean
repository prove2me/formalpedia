-- Prove2me | Definitions.hex_a9.hex_09.Def_Komlos_Cube
-- name    : Komlos_Cube
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T11:04:43.224311+00:00
-- url     : https://prove2.me/theorems/a90945c0-4be6-414a-b4ab-769994359362
-- title:
--   Cube
-- statement:
--   Definitions and structural lemmas for Cube, from gdahia and contributors (gdahia/komlos; see pinned Apache-2.0 LICENSE and source headers)'s pinned Komlós conjecture with constant 36 and Beck-Fiala bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/gdahia/komlos/blob/d802857449234318d557361b1dbb0a27e0258528/Komlos/Cube.lean

module
public import Definitions.hex_04.hex_76.Def_Komlos_Grid
public import Definitions.hex_d2.hex_a0.Def_Komlos_Hellinger
public import Theorems.hex_56.hex_07.Thm_Komlos_support_gridF_subset
public import Theorems.hex_86.hex_12.Thm_Komlos_tent_neg
public import Theorems.hex_20.hex_e1.Thm_Komlos_tent_zero
public import Theorems.hex_fb.hex_a0.Thm_Komlos_tr_zero
attribute [local simp] Komlos.tent_neg
attribute [local simp] Komlos.tent_zero
attribute [local simp] Komlos.tr_zero


set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Komlos
open Finset Finsupp
noncomputable def cubeF (d N : ℕ) (g : Fin d → ℤ) : ℝ := ∏ k, gridF N (g k)
lemma support_cubeF_sub_subset {d N : ℕ} {a : Fin d → ℤ} {K : Finset ℤ}
    (hK : ∀ k, Function.support (fun j ↦ gridF N (j - a k)) ⊆ K) :
    Function.support (fun g ↦ cubeF d N (g - a)) ⊆
      (Fintype.piFinset fun _ : Fin d ↦ K : Set (Fin d → ℤ)) := by
  intro g hg
  rw [mem_coe, Fintype.mem_piFinset]
  intro k
  exact hK k (prod_ne_zero_iff.1 hg k (mem_univ k))
lemma support_cubeF_subset {d N : ℕ} {K : Finset ℤ} (hK : Function.support (gridF N) ⊆ K) :
    Function.support (cubeF d N) ⊆ (Fintype.piFinset fun _ : Fin d ↦ K : Set (Fin d → ℤ)) := by
  intro g hg
  refine support_cubeF_sub_subset (N := N) (a := 0) ?_ ?_
  · intro k
    simpa only [Pi.zero_apply, sub_zero] using hK
  · simpa only [sub_zero] using hg
noncomputable def cubeP (d N : ℕ) : (Fin d → ℤ) →₀ ℝ :=
  Finsupp.onFinset (Fintype.piFinset fun _ ↦ Icc (-(gridM N : ℤ)) (gridM N))
    (fun g ↦ cubeF d N g ^ 2)
    (by
      intro g hg
      exact support_cubeF_subset (support_gridF_subset N) (ne_zero_pow two_ne_zero hg))
noncomputable def shiftBox {d : ℕ} (N : ℕ) (h : Fin d → ℤ) : Finset ℤ :=
  Icc (-(gridM N : ℤ)) (gridM N) ∪
    univ.biUnion fun k ↦ (Icc (-(gridM N : ℤ)) (gridM N)).map (Equiv.addRight (h k)).toEmbedding
end Komlos


