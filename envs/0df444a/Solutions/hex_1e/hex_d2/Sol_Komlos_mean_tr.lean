-- Prove2me | solution 1 for Komlos.mean_tr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:40:26.767811+00:00
-- url     : https://prove2.me/submissions/ef22f873-b8e9-41e7-a01a-f309c27d204b

module
public import Definitions.hex_a6.hex_4b.Def_Komlos_Distribution
public import Definitions.hex_c8.hex_f4.Def_Komlos_Translation
public import Theorems.hex_fb.hex_a0.Thm_Komlos_tr_zero
attribute [local simp] Komlos.tr_zero

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*} [AddCommGroup E]
namespace Komlos
theorem _root_.solution [Module ℝ E] (u : E) (P : E →₀ ℝ) :
    mean (tr u P) = mean P + mass P • u := by
  rw [mean, sum_tr, mean, mass]
  simp only [smul_add, Finsupp.sum, Finset.sum_smul, Finset.sum_add_distrib]
end Komlos
