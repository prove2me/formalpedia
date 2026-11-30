-- Prove2me | Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T08:00:13.615277+00:00
-- url     : https://prove2.me/theorems/29b76028-6a69-5978-9a3f-ec4d4177c6e9
-- title:
--   Rel Ample And KTriv Iff
-- statement:
--   Definitions and structural lemmas for Rel Ample And KTriv Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/RelativeAmpleness/RelAmpleAndKTrivIff.lean

import Mathlib
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_37.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLiftOfSchemeTheoreticallyDominant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
namespace GlobalTheory
section
variable {S : Scheme.{0}} (A : Over S) [GrpObj A]
def MemKL (L : LB A.left) {T : Over S} (x : T ⟶ A) : Prop :=
  ∀ p : T.left, ∃ V : T.left.Opens, p ∈ V ∧
    ∃ c : LB.Gen ((Out.translDiff A L x).pull ((fst T A).left ⁻¹ᵁ V).ι), c.IsGen
end
section
variable {S S' : Scheme.{0}} {f : S' ⟶ S} {A : Over S} {A' : Over S'} [GrpObj A] [GrpObj A'] {φ : A'.left ⟶ A.left}
  {L : LB A.left} {L' : LB A'.left}
end
namespace Published
def AmpleOfGenericSt : Prop :=
  ∀ (V K : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K]
    (A : Over (Sp V)) [GrpObj A], IsAbelianScheme A → ∀ L : LB A.left, L.IsLB → Out.Rigidified A L → Out.Sym A L →
    ∀ (A' : Over (Sp K)) (φ : A'.left ⟶ A.left), IsPullback φ A'.hom A.hom (spMap (algebraMap V K)) →
    ∀ L' : LB A'.left, L'.IsLB → LBIso L' (L.pull φ) → Out.RelAmple A' L' → Out.RelAmple A L
def KernelFiniteFlatSt : Prop :=
  ∀ (V : Type) [CommRing V] [IsNoetherianRing V] (A : Over (Sp V)) [GrpObj A], IsAbelianScheme A →
    ∀ L : LB A.left, L.IsLB → Out.RelAmple A L →
    ∃ (Z : Over (Sp V)) (i : Z ⟶ A), IsClosedImmersion i.left ∧ IsFinite Z.hom ∧ Flat Z.hom ∧
      ∀ (T : Over (Sp V)) (x : T ⟶ A), MemKL A L x ↔ ∃ z : T ⟶ Z, z ≫ i = x
def PolExtSt : Prop := AmpleOfGenericSt ∧ KernelFiniteFlatSt
namespace PolExtSt
variable {V K : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K]
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
end PolExtSt
end Published
end GlobalTheory


