-- Prove2me | solution 1 for GlobalTheory.SecFieldChange.ext_reduced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:59:10.933628+00:00
-- url     : https://prove2.me/submissions/b1f7a43d-fa62-4941-affa-c1f3c2da31ed

import Mathlib
import Definitions.hex_af.hex_a4.Def_Formalism_LocalToGlobal_ProjectiveLattices_SpMapAlgHomId
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_5d.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CoefChangeTypingsEquivOfValueWD
import Definitions.hex_96.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ChartCoverFOfSectionBaseChange
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_42.hex_eb.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_SectionBaseChangeOfBasis
import Theorems.hex_99.hex_1b.Thm_GlobalTheory_CoefChangeCompare_evR_map
import Theorems.hex_90.hex_f4.Thm_GlobalTheory_CoefChangeCompare_evR_not
import Theorems.hex_25.hex_0e.Thm_GlobalTheory_CoefChangeCompare_evR_of_map
import Theorems.hex_8d.hex_33.Thm_GlobalTheory_CoefChangeCompare_evR_spec
import Theorems.hex_c6.hex_2b.Thm_GlobalTheory_CoefChangeCompare_evR_test
import Theorems.hex_3e.hex_3e.Thm_GlobalTheory_CoefChangeCompare_frBor_map
import Theorems.hex_6e.hex_81.Thm_GlobalTheory_CoefChangeCompare_hasBC_of
import Theorems.hex_4d.hex_46.Thm_GlobalTheory_CoefChangeCompare_map_cancel
import Theorems.hex_0b.hex_a0.Thm_GlobalTheory_CoefChangeCompare_map_trans
import Theorems.hex_c0.hex_ec.Thm_GlobalTheory_ReducedAlg_isReduced_field_tensor
import Theorems.hex_fb.hex_84.Thm_GlobalTheory_reduced_finiteType_iff_testRing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.SecFieldChange
open Formalism.L2.Pj NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor TensorProduct
open GlobalTheory.CoefChangeCompare (Natural FromT ValueWD HasBC map_trans evR_spec evR_not evR_test evR_of_map evR_map
  map_cancel frBor_map hasBC_of)
variable {K K' : Type} [Field K] [Field K'] [Algebra K K']
variable {R T : Type} [CommRing R] [Algebra K R] [CommRing T] [Algebra K T]
namespace GlobalTheory.SecFieldChange
theorem _root_.solution [CharZero K] (p : TRing K) : IsReduced (Ext K K' p.R) := by
  haveI := ((GlobalTheory.reduced_finiteType_iff_testRing K).2 p).2
  haveI := ((GlobalTheory.reduced_finiteType_iff_testRing K).2 p).1
  exact GlobalTheory.ReducedAlg.isReduced_field_tensor _ _
end GlobalTheory.SecFieldChange
