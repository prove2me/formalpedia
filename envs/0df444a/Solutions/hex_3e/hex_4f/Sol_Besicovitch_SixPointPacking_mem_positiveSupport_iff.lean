-- Prove2me | solution 1 for Besicovitch.SixPointPacking.mem_positiveSupport_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:53:21.002155+00:00
-- url     : https://prove2.me/submissions/e8e06a76-ceae-4ce8-b945-5f104ecc96a2

module
public import Definitions.hex_e1.hex_25.Def_Besicovitch_SixPoint_Score
public import Definitions.hex_35.hex_f4.Def_Besicovitch_SixPoint_FiniteProperty

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
open Besicovitch.SixPointPacking
variable {configuration : SixPointConfiguration E} (packing : SixPointPacking configuration)
namespace Besicovitch.SixPointPacking
theorem _root_.solution {index : SixPointIndex} :
    index ∈ packing.positiveSupport ↔
      ∃ hindex : index ∈ packing.support, 0 < (packing.radius ⟨index, hindex⟩ : ℝ) := by
  rw [positiveSupport, Finset.mem_filter]
  constructor
  · exact And.right
  · rintro ⟨hindex, hpositive⟩
    exact ⟨hindex, hindex, hpositive⟩
end Besicovitch.SixPointPacking
