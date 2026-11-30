-- Prove2me | solution 1 for GlobalTheory.FramePull.IsPull.retract
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:41:42.919845+00:00
-- url     : https://prove2.me/submissions/5ce21a65-fb63-4301-9eca-bf5fcf3e21ec

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_b1.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionFramesMoveToCoverAndRingExtension

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
noncomputable section
open GlobalTheory GlobalTheory.FramePull
open GlobalTheory.ConstFam
variable {S : Scheme.{0}} {G : Over S} {L : LB G.left} {N : ℕ}
namespace GlobalTheory.FramePull
namespace IsPull
theorem _root_.solution {T T' : Over S} {p : T' ⟶ T} {e : T ⟶ T'} (he : e ≫ p = 𝟙 T)
    {s : LB.Sec (LPow G L (N : ℤ) T)} {s' : LB.Sec (LPow G L (N : ℤ) T')} (H : IsPull p s s') : IsPull e s' s :=
  fun W r z J hJ => by
    rw [H W _ z J hJ, Category.assoc, ← Over.comp_left, ← comp_whiskerRight, he, id_whiskerRight, Over.id_left,
      Category.comp_id]
end IsPull
end GlobalTheory.FramePull
