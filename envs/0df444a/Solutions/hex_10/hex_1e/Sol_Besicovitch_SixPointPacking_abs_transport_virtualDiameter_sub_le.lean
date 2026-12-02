-- Prove2me | solution 1 for Besicovitch.SixPointPacking.abs_transport_virtualDiameter_sub_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:53:20.352119+00:00
-- url     : https://prove2.me/submissions/73860f49-ba1f-405f-a088-e4c570c019bd

module
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_e1.hex_25.Def_Besicovitch_SixPoint_Score
public import Theorems.hex_2f.hex_27.Thm_Besicovitch_SixPointPacking_transport_virtualDiameter_le_add
public import Theorems.hex_7b.hex_7b.Thm_Besicovitch_SixPointPacking_virtualDiameter_le_transport_add

set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open Besicovitch
variable {E : Type*} [PseudoMetricSpace E]
open Besicovitch.SixPointPacking
variable {configuration configuration' : SixPointConfiguration E}
namespace Besicovitch.SixPointPacking
theorem _root_.solution (packing : SixPointPacking configuration)
    (hdistance : ∀ i j : packing.support, i ≠ j → i.1.1 = j.1.1 →
      dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) ≤
        dist (configuration' i.1.1 i.1.2) (configuration' j.1.1 j.1.2))
    {eta : ℝ} (hperturb : ∀ i j : packing.support,
      |dist (configuration' i.1.1 i.1.2) (configuration' j.1.1 j.1.2) -
        dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2)| ≤ eta) :
    |(packing.transport hdistance).virtualDiameter - packing.virtualDiameter| ≤ eta := by
  rw [abs_sub_le_iff]
  constructor
  · exact sub_le_iff_le_add'.2 <| packing.transport_virtualDiameter_le_add hdistance fun i j ↦
      sub_le_iff_le_add'.1 (abs_sub_le_iff.1 (hperturb i j)).1
  · exact sub_le_iff_le_add'.2 <| packing.virtualDiameter_le_transport_add hdistance fun i j ↦
      sub_le_iff_le_add'.1 (abs_sub_le_iff.1 (hperturb i j)).2
end Besicovitch.SixPointPacking
