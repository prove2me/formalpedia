-- Prove2me | solution 1 for GlobalTheory.LemY.perfectRing_fractionRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:09:37.366106+00:00
-- url     : https://prove2.me/submissions/554707e0-f91d-468e-ab87-c2a5748ad337

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_09.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffAddPPowMulLt
import Definitions.hex_3e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusTwistedDivisibility

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.LemY
namespace GlobalTheory.LemY
theorem _root_.solution (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [IsDomain S]
    [CharP S p] [PerfectRing S p] :
    haveI : CharP (FractionRing S) p :=
      charP_of_injective_algebraMap (IsFractionRing.injective S (FractionRing S)) p
    PerfectRing (FractionRing S) p := by
  haveI : CharP (FractionRing S) p :=
    charP_of_injective_algebraMap (IsFractionRing.injective S (FractionRing S)) p
  refine PerfectRing.ofSurjective _ p fun x => ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := S) x
  obtain ⟨a', rfl⟩ := surjective_frobenius S p a
  obtain ⟨b', rfl⟩ := surjective_frobenius S p b
  refine ⟨algebraMap S (FractionRing S) a' / algebraMap S (FractionRing S) b', ?_⟩
  simp [frobenius_def, div_pow, map_pow]
end GlobalTheory.LemY
