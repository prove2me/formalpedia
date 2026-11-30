-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.RhoGE_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:23:15.846059+00:00
-- url     : https://prove2.me/submissions/0ca66acb-33ac-4a64-971f-39bf5f2de416

import Definitions.hex_e4.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundLargeConductor
import Definitions.hex_9b.hex_2b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LatticeCountPrimeMonoLevel
import Theorems.hex_41.hex_ae.Thm_Formalism_MainNotions_flipOneThree_Pf_FactorsLE_mono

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
    {A B : Submodule O V} {A' B' : Submodule O V'} {D D' X X' : ℝ} (hA : A ≤ B) (hA' : A' ≤ B') (hD : D ≤ D')
    (hX : X' ≤ X) (h : RhoGE p be A A' D X) : RhoGE p be B B' D' X' := by
  obtain ⟨n, hn, hf⟩ := h
  exact ⟨n, hX.trans hn, FactorsLE_mono hA hA' hD hf⟩
end Formalism.MainNotions.flipOneThree.Pf
