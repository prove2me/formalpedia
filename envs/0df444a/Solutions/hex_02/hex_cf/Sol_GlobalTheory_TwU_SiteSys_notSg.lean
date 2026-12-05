-- Prove2me | solution 1 for GlobalTheory.TwU.SiteSys.notSg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:30:18.266998+00:00
-- url     : https://prove2.me/submissions/bef44a7e-fbd8-47ca-8e4e-deeb7fa79186

import Mathlib
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_9a.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsPlaceCofactorValuationLowerBound
import Definitions.hex_4f.hex_41.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ModelsOK
import Definitions.hex_47.hex_83.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Cobdry
import Definitions.hex_25.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualOm
import Definitions.hex_7a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PlacesOffFirstOrbits
import Definitions.hex_7b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalModelBoundPlaceOverSecondEmbeddingStatement
import Definitions.hex_d5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LowTermLeSecondRealPlaceBoundsStatement
import Definitions.hex_c8.hex_de.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalSystemsLowerBoundsSecondRealPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.FrobeniusOrbits GlobalTheory.TwU Classical
open GlobalTheory GlobalTheory.TwU GlobalTheory.TwU.SiteSys
variable {D : D7}
theorem solution {T p : ℕ} (hg : GIdx D.host T p) : ¬ IsSg D p := by
  intro h
  have h1 : D.host.cls p = PrimeClass.inertClass := hg.2.2.1
  unfold IsSg at h
  rw [h1] at h
  exact absurd h (by decide)
