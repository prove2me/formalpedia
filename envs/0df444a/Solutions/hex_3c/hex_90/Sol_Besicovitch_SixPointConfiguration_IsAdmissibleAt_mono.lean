-- Prove2me | solution 1 for Besicovitch.SixPointConfiguration.IsAdmissibleAt.mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:50:24.072638+00:00
-- url     : https://prove2.me/submissions/65e40e29-e06d-46f4-8256-efa11f3cf4de

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Definitions.hex_a4.hex_b1.Def_Besicovitch_SixPoint_Configuration

set_option autoImplicit false
@[expose] public section
public section
open Besicovitch
open Besicovitch.SixPointConfiguration
variable {E : Type*}
variable [PseudoMetricSpace E]
namespace Besicovitch.SixPointConfiguration
namespace IsAdmissibleAt
theorem _root_.solution {configuration : SixPointConfiguration E} {s t : ℝ}
    (hst : s ≤ t) (h : configuration.IsAdmissibleAt t) : configuration.IsAdmissibleAt s where
  root_distance := h.root_distance
  child_distance := h.child_distance
  sibling_distance color := (mul_le_mul_of_nonneg_left hst (by norm_num)).trans
    (h.sibling_distance color)
end IsAdmissibleAt
end Besicovitch.SixPointConfiguration
