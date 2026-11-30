-- Prove2me | Definitions.hex_7f.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExtVHom
-- name    : ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExtVHom
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:38:03.126814+00:00
-- url     : https://prove2.me/theorems/7fc5ebba-610c-4056-92c1-66a3778f2175
-- title:
--   Ext VHom
-- statement:
--   Definitions and structural lemmas for Ext VHom, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/BirationalGeometry/ToroidalCompactification/ExtVHom.lean

import Definitions.hex_17.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExtVPf
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G.Semi
section DivPull
variable {X Y : Scheme.{0}}
theorem le_div_left {L M : LB X} (f : Y ⟶ X) (J : PUnit → M.ι × L.ι) :
    ((LB.div M L).pull f).U J ≤ (M.pull f).U (fun _ => (J ⟨⟩).1) := fun y hy => Set.mem_iInter.2 fun _ => And.left (Set.mem_iInter.1 hy ⟨⟩)
theorem le_div_right {L M : LB X} (f : Y ⟶ X) (J : PUnit → M.ι × L.ι) :
    ((LB.div M L).pull f).U J ≤ (L.pull f).U (fun _ => (J ⟨⟩).2) := fun y hy => Set.mem_iInter.2 fun _ => And.right (Set.mem_iInter.1 hy ⟨⟩)
def divPullGen {L M : LB X} (f : Y ⟶ X) (a : LB.Gen (L.pull f)) (b : LB.Gen (M.pull f)) :
    LB.Gen ((LB.div M L).pull f) where
  s := fun J => res (le_div_left f J) (b.s (fun _ => (J ⟨⟩).1)) * (res (le_div_right f J) (a.s (fun _ => (J ⟨⟩).2)))⁻¹
end DivPull
section GenericGen
variable {X A K₀ : Scheme.{0}} {L₁ : LB X} {L₂ : LB X} {L₀ : LB K₀}
end GenericGen
section RigPull
open MonoidalCategory CartesianMonoidalCategory
attribute [local instance] Over.cartesianMonoidalCategory
variable {S S' : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
end RigPull
section Germs
variable {X Y Z : Scheme.{0}}
end Germs
section GermsRig
open MonoidalCategory CartesianMonoidalCategory
attribute [local instance] Over.cartesianMonoidalCategory
variable {S S' Z : Scheme.{0}} {G : Over S} {G' : Over S'} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
end GermsRig
end ReciprocityTheory.ChartRestriction.G.Geo.Tor


