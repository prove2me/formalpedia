-- Prove2me | solution 1 for Nikodym.LowerBound.PrivateFamily.filter_anchors_on_line_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:45:25.944428+00:00
-- url     : https://prove2.me/submissions/e304e656-5163-461e-b4fe-103bb36e7b0e

import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_25.hex_27.Def_Nikodym_LowerBound_PrivateFamily
import Theorems.hex_65.hex_ae.Thm_Nikodym_LowerBound_PrivateFamily_eq_of_mem_line
import Theorems.hex_fe.hex_c7.Thm_Nikodym_LowerBound_PrivateFamily_mem_anchors
import Theorems.hex_63.hex_0c.Thm_Nikodym_LowerBound_PrivateFamily_b_mem_anchors

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}
open Nikodym.LowerBound.PrivateFamily
variable {F : Type*} [Field F] {E : Type*} [Fintype E] (P : PrivateFamily F d E)
namespace Nikodym.LowerBound.PrivateFamily
theorem _root_.solution (e : E)
    [DecidablePred fun x : Fin d → F ↦ ∃ t : F, x = P.b e + t • P.v e] :
    (P.anchors.filter fun x : Fin d → F ↦ ∃ t : F, x = P.b e + t • P.v e) = {P.b e} := by
  rw [eq_singleton_iff_unique_mem]
  refine ⟨mem_filter.mpr ⟨P.b_mem_anchors e, 0, by rw [zero_smul, add_zero]⟩, fun x hx ↦ ?_⟩
  obtain ⟨⟨f, rfl⟩, hf⟩ := (mem_filter.mp hx).imp_left P.mem_anchors.mp
  rw [P.eq_of_mem_line hf]
end Nikodym.LowerBound.PrivateFamily
