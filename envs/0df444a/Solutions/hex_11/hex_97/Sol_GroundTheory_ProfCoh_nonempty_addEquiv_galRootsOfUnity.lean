-- Prove2me | solution 1 for GroundTheory.ProfCoh.nonempty_addEquiv_galRootsOfUnity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:03:19.611487+00:00
-- url     : https://prove2.me/submissions/aa210329-e1e6-4083-ac07-767fae06b665

import Mathlib
import Definitions.hex_e7.hex_1a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormationAlt
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_e7.hex_8b.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_QuotientToInvariantsFunctorPreservesZeroMorphism
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_3c.hex_35.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_InjectiveCohomologyMapKummerSeqOpenFTwo
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
open GroundTheory.ProfCoh.InjectiveKummerSupport
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
namespace GroundTheory.ProfCoh
theorem _root_.solution {n : ℕ} (hn : (n : K) ≠ 0) :
    Nonempty (galRootsOfUnity.{0} K Ksep n ≃+ ZMod n) := by
  have : IsSepClosed Ksep := IsSepClosure.sep_closed K
  have hn' : (n : Ksep) ≠ 0 := by
    rw [← map_natCast (algebraMap K Ksep)]
    exact (map_ne_zero _).2 hn
  have : NeZero (n : Ksep) := ⟨hn'⟩
  have : NeZero n := ⟨by rintro rfl; exact hn Nat.cast_zero⟩
  have hcard : Nat.card (rootsOfUnity n Ksep) = Nat.card (Multiplicative (ZMod n)) := by
    rw [HasEnoughRootsOfUnity.natCard_rootsOfUnity, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      ZMod.card]
  exact ⟨MulEquiv.toAdditive (mulEquivOfCyclicCardEq hcard)⟩
end GroundTheory.ProfCoh
