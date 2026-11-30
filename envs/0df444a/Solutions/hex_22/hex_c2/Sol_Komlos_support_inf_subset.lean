-- Prove2me | solution 1 for Komlos.support_inf_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:37:17.893803+00:00
-- url     : https://prove2.me/submissions/c47838c1-3f93-42a7-a01f-3c7e2fefb225

module
public import Mathlib
public import Definitions.hex_a6.hex_4b.Def_Komlos_Distribution

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*}
namespace Komlos
theorem _root_.solution {P Q : E →₀ ℝ} {s : Finset E} (hP : P.support ⊆ s)
    (hQ : Q.support ⊆ s) : (P ⊓ Q).support ⊆ s := by
  intro x hx
  rw [Finsupp.mem_support_iff, Finsupp.inf_apply] at hx
  rcases eq_or_ne (P x) 0 with h | h
  · exact hQ (Finsupp.mem_support_iff.2 (by grind))
  · exact hP (Finsupp.mem_support_iff.2 h)
end Komlos
