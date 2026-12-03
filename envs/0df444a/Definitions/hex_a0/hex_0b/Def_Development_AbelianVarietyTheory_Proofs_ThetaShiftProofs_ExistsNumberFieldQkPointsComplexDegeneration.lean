-- Prove2me | Definitions.hex_a0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNumberFieldQkPointsComplexDegeneration
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNumberFieldQkPointsComplexDegeneration
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T07:51:16.842778+00:00
-- url     : https://prove2.me/theorems/a00b1acb-0fcd-5269-bc1b-f37779143b02
-- title:
--   Exists Number Field Qk Points Complex Degeneration
-- statement:
--   Definitions and structural lemmas for Exists Number Field Qk Points Complex Degeneration, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsNumberFieldQkPointsComplexDegeneration.lean

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_6d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsPullQk
import Definitions.hex_1c.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGtExtOfTorsion
import Definitions.hex_a3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiEvenTauBimultDescendOfInjective
import Definitions.hex_7b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullDegCancelTowerOfFields
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.QkNumberField
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull GlobalTheory.TorusExt GlobalTheory.ArcExt
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
attribute [local instance] gtGroup
section Ext
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F F' F'' : Type} [Field F] [Algebra (FractionRing R) F]
  [Field F'] [Algebra (FractionRing R) F'] [Field F''] [Algebra (FractionRing R) F'']
end Ext
section Finite
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {L : Type} [Field L] [Algebra (FractionRing R) L]
theorem val_comp (M : IntermediateField (FractionRing R) L) :
    M.val.toRingHom.comp (algebraMap (FractionRing R) M) = algebraMap (FractionRing R) L := RingHom.ext fun _ => rfl
variable (D) in

def definedOver (M : IntermediateField (FractionRing R) L) : AddSubgroup (GtPtF D L) :=
  (gtExt D M.val.toRingHom (val_comp M)).range
variable [Algebra.IsAlgebraic (FractionRing R) L]
end Finite
section Cancel
variable {K₀ K₁ K : Type} [Field K₀] [Field K₁] [Field K] {α : K₀ →+* K₁} {β : K₁ →+* K} {D₀ : DegPre K₀}
  {D₁ : DegPre K₁} {D : DegPre K}
structure IsTower (h₁ : IsPullDeg α D₀ D₁) (h₂ : IsPullDeg β D₁ D) (h : IsPullDeg (β.comp α) D₀ D) : Prop where
  proj_eq : proj h₂ ≫ proj h₁ = proj h
  xe_eq : ∀ x, h₁.xe (h₂.xe x) = h.xe x
  om_eq : ∀ (Z : Scheme.{0}) (z : Z) J J' J'', Good D₀.P.L z J → Good D₁.P.L z J' → Good D.P.L z J'' →
    ∀ x : Z ⟶ D.P.A.left, om h.w z J J'' x = om h₁.w z J J' (x ≫ proj h₂) * om h₂.w z J' J'' x
variable {h₁ : IsPullDeg α D₀ D₁} {h₂ : IsPullDeg β D₁ D} {h : IsPullDeg (β.comp α) D₀ D}
end Cancel
end GlobalTheory.QkNumberField
namespace GlobalTheory.QkNumberField
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
end GlobalTheory.QkNumberField


