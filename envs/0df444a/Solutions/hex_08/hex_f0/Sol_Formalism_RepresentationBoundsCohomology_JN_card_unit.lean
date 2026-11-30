-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JN.card_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T22:23:12.932137+00:00
-- url     : https://prove2.me/submissions/fa7a8e7b-d0c9-40db-844e-c769a144ec7f

import Definitions.hex_f5.hex_cc.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_LiftCaseAHerrSources
import Definitions.hex_2f.hex_52.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_InvariantsShortExact
import Definitions.hex_18.hex_35.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_GammaSubOneInvariantsHolds
import Definitions.hex_57.hex_da.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_LiftCaseAHerrSources

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JN
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.JN
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (n : ℕ) (hn : n = ℓ - 1) : IsUnit ((n : ℕ) : ℤ_[ℓ]) := by
  have h2 : 2 ≤ ℓ := (Fact.out : ℓ.Prime).two_le
  rw [hn, Nat.cast_sub (by omega), Nat.cast_one]
  have h0 : IsUnit (1 - (ℓ : ℤ_[ℓ])) :=
    IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ PadicInt.prime_p.not_isUnit
  have : (ℓ : ℤ_[ℓ]) - 1 = -(1 - (ℓ : ℤ_[ℓ])) := by ring
  rw [this]
  exact h0.neg
end Formalism.RepresentationBoundsCohomology.JN
