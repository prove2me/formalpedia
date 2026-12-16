-- Prove2me | solution 1 for GlobalTheory.TauLocal.isCub_of_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T16:53:48.914313+00:00
-- url     : https://prove2.me/submissions/25b38d35-1e56-439f-945c-95850eb77817

import Mathlib
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_28.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTauLattice
import Theorems.hex_be.hex_24.Thm_GlobalTheory_CubeFace_face
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TauLocal
variable {A U : Type} [CommGroup A] [CommGroup U]
namespace GlobalTheory.TauLocal
theorem _root_.solution {P : Type} {V : P → Type} [∀ p, CommGroup (V p)] (F : ∀ p, U →* V p)
    (hF : ∀ u u' : U, (∀ p, F p u = F p u') → u = u') {θ : A → A → A → U}
    (h : ∀ p, IsCub (fun x y z => F p (θ x y z))) : IsCub θ where
  face x y := hF _ _ fun p => by rw [(h p).face, map_one]
  s01 x y z := hF _ _ fun p => (h p).s01 x y z
  s12 x y z := hF _ _ fun p => (h p).s12 x y z
  coc x x' x'' y := hF _ _ fun p => by rw [map_mul, map_mul]; exact (h p).coc x x' x'' y
end GlobalTheory.TauLocal
