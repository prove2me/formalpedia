-- Prove2me | solution 1 for GroundTheory.Global.KummerIndex.natCard_radicalQuotient_of_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T07:37:29.919982+00:00
-- url     : https://prove2.me/submissions/39b25e49-684b-444f-858c-41430aa6daf1

import Mathlib
import Definitions.hex_f4.hex_f0.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_HasEnoughRootsOfUnityOfRingHom
import Definitions.hex_de.hex_22.Def_GroundTheory_GlobalFields_KummerTheory_SplittingKummer
import Definitions.hex_03.hex_b5.Def_GroundTheory_GlobalFields_SplittingFromInequality
import Definitions.hex_ec.hex_32.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNorms
import Definitions.hex_79.hex_56.Def_GroundTheory_GlobalFields_KummerTheory_KummerIndexLemma_PowerPlaces

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Global
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField GroundTheory.ProfCoh Module
  Filter IntermediateField AdeleBaseChange
open GroundTheory.Global.KummerIndex
variable (K : Type*) [Field K] (p : ℕ)
variable {K p}
namespace GroundTheory.Global.KummerIndex
theorem _root_.solution [Fact p.Prime] {y : Kˣ} (hy : y ∉ unitsPow K p) :
    Nat.card (radicalGroup K p y ⧸ (unitsPow K p).subgroupOf (radicalGroup K p y)) = p := by
  rw [natCard_radicalQuotient]
  refine orderOf_eq_prime (UnitsModPow.pow_eq_one _ _ _) ?_
  rwa [ne_eq, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
end GroundTheory.Global.KummerIndex
