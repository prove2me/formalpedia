-- Prove2me | solution 1 for Nikodym.MultiQuad.exists_ratCast_eq_of_mem_radSpan_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:02:09.559749+00:00
-- url     : https://prove2.me/submissions/e0c78317-ae8e-44c9-adf6-5d18bb7aac39

import Mathlib
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer

set_option autoImplicit true
open Finset
open Nikodym Nikodym.MultiQuad
namespace Nikodym.MultiQuad
theorem _root_.solution {x : ℝ} (hx : x ∈ radSpan ∅) :
    ∃ q : ℚ, (q : ℝ) = x := by
  rw [radSpan, powerset_empty] at hx
  simp only [coe_singleton, Set.image_singleton, sqrtProd_empty, Submodule.mem_span_singleton]
    at hx
  obtain ⟨q, hq⟩ := hx
  exact ⟨q, by simpa [Rat.smul_def] using hq⟩
end Nikodym.MultiQuad
