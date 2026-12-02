-- Prove2me | Definitions.hex_ec.hex_0f.Def_Besicovitch_SixPoint_Scaling
-- name    : Besicovitch_SixPoint_Scaling
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T10:52:53.134917+00:00
-- url     : https://prove2.me/theorems/ec0f69fc-b571-53be-8105-d657198980f5
-- title:
--   Scaling
-- statement:
--   Definitions and structural lemmas for Scaling, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/Scaling.lean

module
public import Definitions.hex_e1.hex_25.Def_Besicovitch_SixPoint_Score
public import Theorems.hex_8c.hex_75.Thm_Besicovitch_SixPointPacking_transport_totalRadius
attribute [local simp] Besicovitch.SixPointPacking.transport_totalRadius


set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open scoped BigOperators
namespace Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
namespace SixPointPacking
variable {configuration : SixPointConfiguration E}
def scaleRadii (packing : SixPointPacking configuration) (q : ℝ) (hq0 : 0 ≤ q)
    (hq1 : q ≤ 1) : SixPointPacking configuration where
  support := packing.support
  meets_color := packing.meets_color
  radius i := ⟨q * packing.radius i,
    mul_nonneg hq0 (packing.radius i).property.1,
    calc
      q * (packing.radius i : ℝ) ≤ q * 1 :=
        mul_le_mul_of_nonneg_left (packing.radius i).property.2 hq0
      _ ≤ 1 := by simpa using hq1⟩
  same_color_disjoint i j hij hcolor := by
    have hsum := packing.same_color_disjoint i j hij hcolor
    have hsum_nonneg : 0 ≤ (packing.radius i : ℝ) + packing.radius j :=
      add_nonneg (packing.radius i).property.1 (packing.radius j).property.1
    have hshrink : q * ((packing.radius i : ℝ) + packing.radius j) ≤
        (packing.radius i : ℝ) + packing.radius j := by
      nlinarith
    calc
      q * (packing.radius i : ℝ) + q * packing.radius j =
          q * ((packing.radius i : ℝ) + packing.radius j) := by ring
      _ ≤ (packing.radius i : ℝ) + packing.radius j := hshrink
      _ ≤ _ := hsum
end SixPointPacking
end Besicovitch


