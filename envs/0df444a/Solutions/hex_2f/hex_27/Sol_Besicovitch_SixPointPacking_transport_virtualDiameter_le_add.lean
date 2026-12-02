-- Prove2me | solution 1 for Besicovitch.SixPointPacking.transport_virtualDiameter_le_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T10:52:44.811361+00:00
-- url     : https://prove2.me/submissions/7190dc01-7d61-4d22-8b46-81495818a0ab

module
public import Definitions.hex_4c.hex_76.Def_Besicovitch_SixPoint_Packing
public import Definitions.hex_e1.hex_25.Def_Besicovitch_SixPoint_Score
public import Theorems.hex_8c.hex_75.Thm_Besicovitch_SixPointPacking_transport_totalRadius
public import Theorems.hex_94.hex_a9.Thm_Besicovitch_SixPointPacking_pair_le_virtualDiameter

attribute [local simp] Besicovitch.SixPointPacking.transport_totalRadius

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
      dist (configuration' i.1.1 i.1.2) (configuration' j.1.1 j.1.2) ≤
        dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) + eta) :
    (packing.transport hdistance).virtualDiameter ≤ packing.virtualDiameter + eta := by
  unfold virtualDiameter
  apply Finset.sup'_le
  intro i hi
  apply Finset.sup'_le
  intro j hj
  calc
    dist (configuration' i.1.1 i.1.2) (configuration' j.1.1 j.1.2) +
          packing.radius i + packing.radius j ≤
        (dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) + eta) +
          packing.radius i + packing.radius j := by
      simpa only [transport] using
        add_le_add_left (add_le_add_left (hperturb i j) (packing.radius i)) (packing.radius j)
    _ = (dist (configuration i.1.1 i.1.2) (configuration j.1.1 j.1.2) +
          packing.radius i + packing.radius j) + eta := by ring
    _ ≤ packing.virtualDiameter + eta :=
      add_le_add_left (packing.pair_le_virtualDiameter i j) eta
end Besicovitch.SixPointPacking
