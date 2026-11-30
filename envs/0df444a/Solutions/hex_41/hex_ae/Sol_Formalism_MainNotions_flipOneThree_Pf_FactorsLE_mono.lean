-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.FactorsLE_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:13:37.191138+00:00
-- url     : https://prove2.me/submissions/fd7691fd-eb1f-4ff1-a23d-ea337f3e6e5d

import Definitions.hex_e4.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundLargeConductor
import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeCountPrimeMonoLevel
import Theorems.hex_3e.hex_16.Thm_Formalism_MainNotions_flipOneThree_Pf_vLEO_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {O Kf V V' : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf]
    [Algebra O Kf] [AddCommGroup V] [Module O V] [AddCommGroup V'] [Module O V'] {p : ℕ} {be : V → V' → Kf}
    {A B : Submodule O V} {A' B' : Submodule O V'} {n : ℕ} {D D' : ℝ} (hA : A ≤ B) (hA' : A' ≤ B') (hD : D ≤ D')
    (h : FactorsLE p be A A' n D) : FactorsLE p be B B' n D' := by
  rcases h with h | ⟨x, y, hx, hy, z, M, hz, hv, hM⟩
  · exact Or.inl h
  · exact Or.inr ⟨x, y, fun i => hA (hx i), fun i => hA' (hy i), z, M, hz, vLEO_mono hD hv, hM⟩
end Formalism.MainNotions.flipOneThree.Pf
