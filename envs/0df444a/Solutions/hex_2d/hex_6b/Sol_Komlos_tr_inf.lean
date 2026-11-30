-- Prove2me | solution 1 for Komlos.tr_inf
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:36:27.352953+00:00
-- url     : https://prove2.me/submissions/0c92e782-7973-4678-9f22-fbbadf82a519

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
theorem _root_.solution (u : E) (P Q : E →₀ ℝ) : tr u P ⊓ tr u Q = tr u (P ⊓ Q) := by
  ext x
  simp [Finsupp.inf_apply]
end Komlos
