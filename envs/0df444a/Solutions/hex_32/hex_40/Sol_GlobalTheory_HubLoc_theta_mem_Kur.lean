-- Prove2me | solution 1 for GlobalTheory.HubLoc.theta_mem_Kur
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:53:04.421307+00:00
-- url     : https://prove2.me/submissions/56cd9f60-ccc8-4bca-8b94-c9c73d13e89a

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_3f.hex_68.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_CycImage
import Definitions.hex_81.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Theorems.hex_76.hex_2f.Thm_GlobalTheory_HubLoc_root_mem_Kur
import Theorems.hex_17.hex_78.Thm_Formalism_HC_HostRaw_thM_image_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HubLoc
open Formalism Formalism.BasicNotions NumberField IsDedekindDomain Formalism.FrobeniusOrbits
open scoped Pointwise
open Formalism.BasicNotions.Loc Polynomial
variable {l : ℕ} [Fact l.Prime] {R : Ranks} (H : Host R) (J : H.E →+* Om l)
namespace GlobalTheory.HubLoc
theorem _root_.solution : J (thL H l) ∈ MaximalUnramifiedExtension l :=
  H.toHostRaw.thM_image_mem J (MaximalUnramifiedExtension l).toSubfield (Nat.ordCompl_dvd _ _) (root_mem_Kur H)
end GlobalTheory.HubLoc
