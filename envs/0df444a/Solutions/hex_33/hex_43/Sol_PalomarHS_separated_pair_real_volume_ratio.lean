-- Prove2me | solution 1 for PalomarHS.separated_pair_real_volume_ratio
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:01:16.138528+00:00
-- url     : https://prove2.me/submissions/87d739e9-d8f9-4713-ab6c-6ad181239ac9

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Definitions.hex_f1.hex_44.Def_PalomarHS_Solution
import Theorems.hex_88.hex_9b.Thm_HsVirial_hardSphereSeparatedPairRegion_real_volume_ratio


set_option autoImplicit true
open PalomarHS
open HsVirial
open MeasureTheory
namespace PalomarHS
theorem _root_.solution :
    (volume : Measure (HSPosition 3 × HSPosition 3)).real
        hardSphereSeparatedPairRegion =
      (17 / 32 : ℝ) * hardSphereKappa ^ 2 := by
  exact hardSphereSeparatedPairRegion_real_volume_ratio
end PalomarHS
