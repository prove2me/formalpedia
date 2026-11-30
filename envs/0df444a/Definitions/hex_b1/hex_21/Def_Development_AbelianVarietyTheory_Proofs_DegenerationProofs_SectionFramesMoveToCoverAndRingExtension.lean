-- Prove2me | Definitions.hex_b1.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionFramesMoveToCoverAndRingExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SectionFramesMoveToCoverAndRingExtension
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T19:26:46.427465+00:00
-- url     : https://prove2.me/theorems/b1218f51-cdcc-5d42-a59c-2d768d058514
-- title:
--   Section Frames Move To Cover And Ring Extension
-- statement:
--   Definitions and structural lemmas for Section Frames Move To Cover And Ring Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/SectionFramesMoveToCoverAndRingExtension.lean

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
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
namespace GlobalTheory.FramePull
open GlobalTheory.ConstFam
section General
variable {X Y Y' W W' : Scheme.{0}} {L : LB X} {K : Type} [Fintype K]
end General
section OneBase
variable {S : Scheme.{0}} {G : Over S} {L : LB G.left} {N : ℕ}
abbrev sv {T : Over S} (s : LB.Sec (LPow G L (N : ℤ) T)) {W : Scheme.{0}} (r : W ⟶ (T ⊗ G).left) (z : W)
    (J : (W ⟶ G.left) → L.ι) : W.presheaf.stalk z :=
  sval (L := L) (φ := fun _ : Fin 1 => (snd T G).left) (ε := fun _ => (N : ℤ)) s r z J
def IsPull {T T' : Over S} (u : T' ⟶ T) (s : LB.Sec (LPow G L (N : ℤ) T)) (s' : LB.Sec (LPow G L (N : ℤ) T')) : Prop :=
  ∀ (W : Scheme.{0}) (r : W ⟶ (T' ⊗ G).left) (z : W) (J), Good L z J → sv s' r z J = sv s (r ≫ (u ▷ G).left) z J
end OneBase
section TwoBases
variable {S Z : Scheme.{0}} {G₀ : Over S} {G : Over Z} {L₀ : LB G₀.left} {L : LB G.left} {F : G.left ⟶ G₀.left}
  {π : Z ⟶ S} {N : ℕ}
def TransportedAlt (w : LB.Iso L (L₀.pull F)) {T : Over Z} {T₀ : Over S} (Φ : (T ⊗ G).left ⟶ (T₀ ⊗ G₀).left)
    (a : LB.Sec (LPow G L (N : ℤ) T)) (t : LB.Sec (LPow G₀ L₀ (N : ℤ) T₀)) : Prop :=
  ∀ (W : Scheme.{0}) (r : W ⟶ (T ⊗ G).left) (z : W) (J₀ J), Good L₀ z J₀ → Good L z J →
    sv t (r ≫ Φ) z J₀ = (wVal w z J₀ J (r ≫ (snd T G).left) ^ (N : ℤ)).val * sv a r z J
variable {w : LB.Iso L (L₀.pull F)}
end TwoBases
end GlobalTheory.FramePull


