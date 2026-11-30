-- Prove2me | solution 1 for Komlos.support_cubeP_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:19:02.490771+00:00
-- url     : https://prove2.me/submissions/38e00861-4e51-4a24-afe5-85f28c74298d

module
public import Definitions.hex_04.hex_76.Def_Komlos_Grid
public import Definitions.hex_d2.hex_a0.Def_Komlos_Hellinger
public import Definitions.hex_a9.hex_09.Def_Komlos_Cube
public import Theorems.hex_66.hex_62.Thm_Komlos_cubeP_apply
public import Theorems.hex_86.hex_12.Thm_Komlos_tent_neg
public import Theorems.hex_20.hex_e1.Thm_Komlos_tent_zero
public import Theorems.hex_fb.hex_a0.Thm_Komlos_tr_zero
attribute [local simp] Komlos.tent_neg
attribute [local simp] Komlos.tent_zero
attribute [local simp] Komlos.tr_zero


attribute [local simp] Komlos.cubeP_apply

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finset Finsupp
namespace Komlos
theorem _root_.solution {d N : ℕ} {K : Finset ℤ} (hK : Function.support (gridF N) ⊆ K) :
    (cubeP d N).support ⊆ Fintype.piFinset fun _ ↦ K := by
  intro g hg
  refine support_cubeF_subset hK (ne_zero_pow two_ne_zero ?_)
  simpa only [Finsupp.mem_support_iff, cubeP_apply] using hg
end Komlos
