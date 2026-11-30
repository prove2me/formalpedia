-- Prove2me | Definitions.hex_7f.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTangentIffTanS
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTangentIffTanS
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T10:41:05.769041+00:00
-- url     : https://prove2.me/theorems/7f2dac8e-5a69-5728-8d8b-d92d7c293183
-- title:
--   Is Tangent Iff Tan S
-- statement:
--   Definitions and structural lemmas for Is Tangent Iff Tan S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsTangentIffTanS.lean

import Mathlib
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_11.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PushRProdPtsResP
import Theorems.hex_6e.hex_f7.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isTan_iff
import Theorems.hex_d5.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_inj
import Theorems.hex_c4.hex_b5.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_one
import Theorems.hex_0c.hex_c5.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_pullR
import Theorems.hex_40.hex_59.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_spMap
import Theorems.hex_3c.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tanS_restrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LieAway
section Basic
variable {R : Type} [CommRing R]
variable {G : Over (Sp R)} [GrpObj G]
theorem tanS_of_isTangent {v : epsR R ⟶ G} (h : IsTangent v) : Chart.TanS (S := R) (A := R) v :=
  (Chart.isTan_iff v).mpr h
theorem isTangent_iff_tanS (r : R) (y : epsR (Localization.Away r) ⟶ Chart.Gs G r) :
    IsTangent y ↔ Chart.TanS (Chart.pushR G y) := by
  rw [← Chart.isTan_iff]
  constructor
  · intro h
    have := congrArg (Chart.pushR G) h
    rw [Chart.pushR_spMap, Chart.pushR_one] at this
    exact this
  · intro h
    apply Chart.pushR_inj G
    rw [Chart.pushR_spMap, Chart.pushR_one]
    exact h
end Basic
end GlobalTheory.LieAway
namespace GlobalTheory.LieAway
section Res
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] (r : R)
def resA (v : epsR R ⟶ G) : epsR (Localization.Away r) ⟶ Chart.Gs G r :=
  Chart.pullR G (Chart.spMap (Chart.dualMapS (Algebra.ofId R (Localization.Away r))) ≫ v)
theorem pushR_resA (v : epsR R ⟶ G) :
    Chart.pushR G (resA r v) = Chart.spMap (Chart.dualMapS (Algebra.ofId R (Localization.Away r))) ≫ v :=
  Chart.pushR_pullR G _
variable {O O' : Type} [CommRing O] [CommRing O'] [IsCommMonObj G] (a : OAct O G)
  (a' : OAct O' (Chart.Gs G r))
def resL (v : GlobalTheory.Serre.Lie a) : GlobalTheory.Serre.Lie a' :=
  GlobalTheory.Serre.Lie.mk a' (resA r v.hom) (by
    rw [isTangent_iff_tanS, pushR_resA]
    exact Chart.tanS_restrict _ (tanS_of_isTangent v.isTangent))
end Res
end GlobalTheory.LieAway
namespace GlobalTheory.LieAway
section Cover
variable {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [∀ s : R, Smooth (Chart.Gs G s).hom]
end Cover
end GlobalTheory.LieAway
namespace GlobalTheory.LieAway
end GlobalTheory.LieAway


