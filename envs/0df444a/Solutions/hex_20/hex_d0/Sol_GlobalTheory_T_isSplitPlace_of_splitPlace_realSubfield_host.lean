-- Prove2me | solution 1 for GlobalTheory.T.isSplitPlace_of_splitPlace_realSubfield_host
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:59:33.548208+00:00
-- url     : https://prove2.me/submissions/083f448d-63ee-4c23-9315-58745a702c44

import Mathlib
import Definitions.hex_14.hex_60.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSplitPlaceOfSplitPlaceRealSubfieldHost
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_7a.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSplitPlaceOfSplitPlaceRealSubfieldHostStatement
import Theorems.hex_51.hex_1a.Thm_GlobalTheory_SplitPlaceConj_isSplitPl_w

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT NumberField IsDedekindDomain Polynomial GlobalTheory.HeightCounting GlobalTheory.RowTie GlobalTheory.SplitRead GlobalTheory.NPin
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (s : SplitPlace D.host.E), IsSplitPl D.host s.w := by
  first | exact @GlobalTheory.SplitPlaceConj.isSplitPl_w | exact GlobalTheory.SplitPlaceConj.isSplitPl_w | (intros; apply GlobalTheory.SplitPlaceConj.isSplitPl_w <;> assumption)
