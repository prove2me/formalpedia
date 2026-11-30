-- Prove2me | solution 1 for Formalism.MainNotions.OrbitPlaces.VGe.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:30:02.501054+00:00
-- url     : https://prove2.me/submissions/a3490515-6486-41ee-83cd-2251c756add3

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.OrbitPlaces
variable {D : D7}
variable {L : SizeData₂ D}
namespace Formalism.MainNotions.OrbitPlaces
namespace VGe
theorem _root_.solution {w : D.what₂.places.Pl} {V : Type} [AddCommGroup V] [Module D.what₂.LL V] [Module (𝓞 D.what₂.LL) V]
    {Λ : Submodule (𝓞 D.what₂.LL) V} {y : V} {s s' : ℝ} (h : VGe D w Λ y s) (hs : s' ≤ s) : VGe D w Λ y s' := by
  obtain ⟨a, z, hz, hy, ha⟩ := h
  refine ⟨a, z, hz, hy, ha.imp id fun h => le_trans ?_ h⟩
  unfold ur
  exact mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg _)
end VGe
end Formalism.MainNotions.OrbitPlaces
