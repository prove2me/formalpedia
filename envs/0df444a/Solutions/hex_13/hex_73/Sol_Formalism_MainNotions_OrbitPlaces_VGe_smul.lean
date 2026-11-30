-- Prove2me | solution 1 for Formalism.MainNotions.OrbitPlaces.VGe.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T09:01:57.908837+00:00
-- url     : https://prove2.me/submissions/74ebacbb-ae53-42da-aac4-24a5a3d5dce2

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_ac.hex_e7.Def_Formalism_SharpRestriction_Divisibility_ProductZerothFirstParts
import Definitions.hex_b1.hex_d7.Def_Formalism_LocalRingCardinality_DataKerI
import Definitions.hex_f2.hex_96.Def_Development_AutomorphicArithmetic_OrbitLabellings_ColDefs
import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Theorems.hex_87.hex_0e.Thm_Formalism_MainNotions_OrbitPlaces_vAdd_mul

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
variable {w : D.what₂.places.Pl} {V : Type} [AddCommGroup V] [Module D.what₂.LL V] [Module (𝓞 D.what₂.LL) V]
  {Λ : Submodule (𝓞 D.what₂.LL) V}
namespace Formalism.MainNotions.OrbitPlaces
namespace VGe
theorem _root_.solution {s s0 : ℝ} {y : V} (h : VGe D w Λ y s) {c : D.what₂.LL}
    (hc : c = 0 ∨ ur D w s0 ≤ (vAdd (D.plEq w) c : ℝ)) : VGe D w Λ (c • y) (s0 + s) := by
  obtain ⟨a, z, hz, rfl, ha⟩ := h
  refine ⟨c * a, z, hz, by rw [smul_smul], ?_⟩
  by_cases n1 : c = 0
  · left; rw [n1, zero_mul]
  by_cases n2 : a = 0
  · left; rw [n2, mul_zero]
  right
  rw [vAdd_mul w n1 n2]
  have h1 := hc.resolve_left n1
  have h2 := ha.resolve_left n2
  have : ur D w (s0 + s) = ur D w s0 + ur D w s := by unfold ur; ring
  rw [this]; push_cast; linarith
end VGe
end Formalism.MainNotions.OrbitPlaces
