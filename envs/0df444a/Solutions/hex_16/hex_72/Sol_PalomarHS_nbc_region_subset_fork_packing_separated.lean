-- Prove2me | solution 1 for PalomarHS.nbc_region_subset_fork_packing_separated
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:59:11.434487+00:00
-- url     : https://prove2.me/submissions/2ec8fce7-5f77-4c0e-b5a9-dbf53c586183

import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
import Definitions.hex_f1.hex_44.Def_PalomarHS_Solution
import Theorems.hex_d3.hex_94.Thm_HsVirial_hardSphere_nbc_region_subset_forkPackingSeparatedRegion


set_option autoImplicit true
open PalomarHS
open HsVirial
open MeasureTheory
namespace PalomarHS
theorem _root_.solution
    {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hP : hardSphereForkPacking T P) :
    nbcRegion (V := Fin k)
        (hardSphereActiveExact (k := k) (d := 3)) T ⊆
      hardSphereForkPackingSeparatedRegion P := by
  exact hardSphere_nbc_region_subset_forkPackingSeparatedRegion hP
end PalomarHS
