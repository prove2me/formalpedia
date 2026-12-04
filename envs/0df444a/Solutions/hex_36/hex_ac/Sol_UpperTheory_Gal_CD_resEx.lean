-- Prove2me | solution 1 for UpperTheory.Gal.CD.resEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:05:50.854353+00:00
-- url     : https://prove2.me/submissions/201a6600-eb09-48be-a5eb-8a4cabf91fdd

import Definitions.hex_2a.hex_2a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_TiltSectionUnits_NormLtOneOfMemMax
import Definitions.hex_2b.hex_b3.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ResidueExistence_ResEx
import Theorems.hex_b4.hex_0c.Thm_CrystallineSemistableComparison_resEx


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry TensorProduct GroundTheory.PAdicHodge CrystallineSemistableComparison
namespace UpperTheory.Gal.CD
theorem _root_.solution :
    CrystallineSemistableComparison.ResEx := CrystallineSemistableComparison.resEx
end UpperTheory.Gal.CD
