-- Prove2me | solution 2 for Komlos.tr_inf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:21:12.359413+00:00
-- url     : https://prove2.me/submissions/d2f3e9be-4162-4986-a2ee-9d03769921b6

module
public import Definitions.hex_a6.hex_4b.Def_Komlos_Distribution
public import Definitions.hex_c8.hex_f4.Def_Komlos_Translation
set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*} [AddCommGroup E]
theorem solution (u : E) (P Q : E →₀ ℝ) : tr u P ⊓ tr u Q = tr u (P ⊓ Q) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
