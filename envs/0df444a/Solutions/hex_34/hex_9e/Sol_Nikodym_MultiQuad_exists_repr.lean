-- Prove2me | solution 1 for Nikodym.MultiQuad.exists_repr
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:18:58.397948+00:00
-- url     : https://prove2.me/submissions/cb54ed06-fc20-47bb-a1d2-e34a59b08e5a

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Theorems.hex_7a.hex_3f.Thm_Nikodym_MultiQuad_mono_span

set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (r : Fin m → ℕ) (x : Order r) :
    ∃ c : Finset (Fin m) → ℤ, x = ∑ S, (c S : Order r) * mono r S := by
  have hx : x ∈ Submodule.span ℤ (Set.range (mono r)) := by
    rw [mono_span]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ (v := mono r)).mp hx
  refine ⟨c, ?_⟩
  simpa [zsmul_eq_mul] using hc.symm
end Nikodym.MultiQuad
