-- Prove2me | solution 1 for GlobalTheory.SecLimit.IsBas.transfer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T18:26:53.121254+00:00
-- url     : https://prove2.me/submissions/e78900e2-ecf0-41d2-aa49-bb6e15c5515c

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_e9.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueLimit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.SecLimit
universe u
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {W W' W'' : Type u} [CommRing W] [CommRing W']
  [CommRing W''] {m : ℕ}
namespace GlobalTheory.SecLimit
namespace IsBas
theorem _root_.solution {c : R →+* W} {c' : R →+* W'} {ρ : W →+* W'} (h : ∀ a, ρ (c a) = c' a)
    (hρ : Function.Injective ρ) (U : W'ˣ) {S : Set W} {S' : Set W'}
    (hS : ∀ s', s' ∈ S' ↔ ∃ s ∈ S, s' = ρ s * U) {b : Fin m → W} (hb : IsBas c S b) :
    IsBas c' S' (fun i => ρ (b i) * U) := by
  refine ⟨fun i => (hS _).2 ⟨_, hb.1 i, rfl⟩, fun s' hs' => ?_⟩
  obtain ⟨s, hs, rfl⟩ := (hS _).1 hs'
  refine (existsUnique_congr fun z => ?_).1 (hb.2 s hs)
  have e : comb c' (fun i => ρ (b i) * U) z = ρ (comb c b z) * U := by
    simp only [comb, map_sum, map_mul, h, Finset.sum_mul, _root_.mul_assoc]
  rw [e, Units.mul_left_inj, hρ.eq_iff]
end IsBas
end GlobalTheory.SecLimit
