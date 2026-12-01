-- Prove2me | solution 1 for Panoptic.iou_testigo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T06:06:50.796291+00:00
-- url     : https://prove2.me/submissions/d302a749-100e-48f5-996a-c5411b589802

import Definitions.hex_6c.hex_c1.Def_PanopticTecho
import Definitions.hex_94.hex_99.Def_PanopticUmbral

set_option autoImplicit true
open Panoptic
open Finset
namespace Panoptic
theorem _root_.solution : iou ({1, 2} : Finset ℕ) ({1, 2, 3, 4} : Finset ℕ) = 1 / 2 := by
  unfold iou
  norm_num [Finset.inter_comm]
end Panoptic
