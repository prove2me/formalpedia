-- Prove2me | solution 1 for GlobalTheory.ThetaCoord.pow_val_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:40:47.075425+00:00
-- url     : https://prove2.me/submissions/2de055f3-1fdb-4998-a689-b0b697441cae

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_23.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsVVGenOfIsThetaFamily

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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.ThetaCoord
open CommPairing GlobalLift VVRank
variable {S : Scheme.{0}} {T T' : Over S}
namespace GlobalTheory.ThetaCoord
theorem _root_.solution {M : ℕ} [NeZero M] {U : Type} [Monoid U] {ζ : U} (h : ζ ^ M = 1) (k : ℕ) (a : ZMod M) :
    ζ ^ ((k : ZMod M) * a).val = (ζ ^ a.val) ^ k := by
  rw [ZMod.val_mul, ← pow_eq_pow_mod _ h, ZMod.val_natCast, Nat.mul_comm, pow_mul, ← pow_eq_pow_mod]
  rw [← pow_mul, Nat.mul_comm, pow_mul, h, one_pow]
end GlobalTheory.ThetaCoord
