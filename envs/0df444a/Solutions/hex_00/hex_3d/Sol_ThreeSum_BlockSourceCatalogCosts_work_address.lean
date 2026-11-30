-- Prove2me | solution 1 for ThreeSum.BlockSourceCatalogCosts.work_address
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T11:56:45.546747+00:00
-- url     : https://prove2.me/submissions/6103d5a6-085e-4c9d-99ae-4fb33e243e74

import Definitions.hex_6c.hex_56.Def_Submission_ThreeSum_LightBlockSourceCatalogProgram
import Definitions.hex_8f.hex_be.Def_Submission_ThreeSum_BlockSourceStageCosts
import Definitions.hex_de.hex_f4.Def_Submission_ThreeSum_BlockSourceCatalogCosts

set_option autoImplicit false
open ThreeSum ThreeSum.BlockSourceCatalogCosts
open Scales TrimScales StageBounds CostLedger BlockSourceSharing SubsetAddress
open LightBlockSourceBatchLayout
namespace ThreeSum.BlockSourceCatalogCosts
theorem _root_.solution (base count W cut : ℕ) :
    LightBlockSourceBatchLayout.work base count W cut =
      base+count*(stride W cut+2)+downsetCap W cut+W+2 := by
  unfold LightBlockSourceBatchLayout.work rowOut bitBase maskBase slot banks
  ring
end ThreeSum.BlockSourceCatalogCosts
