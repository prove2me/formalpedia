-- Prove2me | solution 1 for Komlos.tr_tr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:35:12.171114+00:00
-- url     : https://prove2.me/submissions/a4d9125a-fe29-4ec9-ab2e-a4e6c53601a1

module
public import Definitions.hex_a6.hex_4b.Def_Komlos_Distribution
public import Definitions.hex_c8.hex_f4.Def_Komlos_Translation

set_option autoImplicit true
@[expose] public section
public section
open Komlos
open Finsupp Finset
variable {E : Type*} [AddCommGroup E]
namespace Komlos
theorem _root_.solution (a b : E) (P : E →₀ ℝ) : tr a (tr b P) = tr (a + b) P := by
  ext x
  simp [sub_sub]
end Komlos
