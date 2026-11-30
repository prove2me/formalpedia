-- Prove2me | Definitions.hex_43.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaETruncTail
-- name    : GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaETruncTail
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T10:58:28.721672+00:00
-- url     : https://prove2.me/theorems/436aa19e-fe1b-5f33-b01e-4e5a74d4144f
-- title:
--   PLemma ETrunc Tail
-- statement:
--   Definitions and structural lemmas for PLemma ETrunc Tail, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PLemmaETruncTail.lean

import Mathlib
import Definitions.hex_57.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETruncTail
import Definitions.hex_4a.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaEScale
import Definitions.hex_09.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaEEnergy
import Definitions.hex_e4.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaEWeight
import Definitions.hex_87.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLogNormSecIntegrable
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_d7.hex_7b.Thm_ReciprocityTheory_AnForm_M_mIntCongrNull
import Theorems.hex_d4.hex_e7.Thm_ReciprocityTheory_AnForm_M_mIntLinear
import Theorems.hex_22.hex_e1.Thm_ReciprocityTheory_AnForm_M_mIntNonneg
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_03.hex_3a.Thm_ReciprocityTheory_AnForm_M_mIntegrableMul
import Theorems.hex_10.hex_40.Thm_ReciprocityTheory_AnForm_M_maMeasure_thm
import Theorems.hex_79.hex_3d.Thm_ReciprocityTheory_AnForm_M_st_mInt_zero
import Theorems.hex_f8.hex_97.Thm_ReciprocityTheory_AnForm_M_st_smooth_continuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection IsPsh MIntegrable mInt logNormSec
  mIntLinear mIntNonneg maMeasure_thm mIntCongrNull mIntegrableCont mIntegrableMul
  isPotentialAdd isPotential_ofFun st_smooth_continuous st_mInt_zero)
end GroundTheory.Heights₂.Heights.AnalyticLimit


