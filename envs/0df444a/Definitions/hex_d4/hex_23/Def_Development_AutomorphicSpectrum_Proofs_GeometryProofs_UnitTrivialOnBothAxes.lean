-- Prove2me | Definitions.hex_d4.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitTrivialOnBothAxes
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitTrivialOnBothAxes
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T10:53:41.992311+00:00
-- url     : https://prove2.me/theorems/d4237669-9ccf-54fb-99d6-c88cc5827d0e
-- title:
--   Unit Trivial On Both Axes
-- statement:
--   Definitions and structural lemmas for Unit Trivial On Both Axes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/UnitTrivialOnBothAxes.lean

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_1b.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperHasPowerFns
import Definitions.hex_51.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNormalisedGen
import Definitions.hex_5e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsAppTopEqOfEffectiveEpi
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.FibUnit
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
abbrev pb {A C : Scheme.{0}} (f : A ⟶ C) : Γ(C, ⊤)ˣ →* Γ(A, ⊤)ˣ := Units.map f.appTop.hom.toMonoidHom
variable {S : Scheme.{0}}
section Whisker
variable {X Y : Over S} (f : X ⟶ Y) (Z : Over S)
end Whisker
section Orbit
variable {G B : Over S} [GrpObj G] [GrpObj B] {T : Over S} [GrpObj T]
end Orbit
section Act
variable {G T : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj T]
def act₁ (i : T ⟶ G) : T ⊗ (G ⊗ G) ⟶ G ⊗ G :=
  lift ((snd T (G ⊗ G) ≫ fst G G) * (fst T (G ⊗ G) ≫ i)) (snd T (G ⊗ G) ≫ snd G G)
def act₂ (i : T ⟶ G) : T ⊗ (G ⊗ G) ⟶ G ⊗ G :=
  lift (snd T (G ⊗ G) ≫ fst G G) ((snd T (G ⊗ G) ≫ snd G G) * (fst T (G ⊗ G) ≫ i))
end Act
section Act2
variable {G T : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj T] (i : T ⟶ G) [IsMonHom i]
end Act2
section Main
variable {G B : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj B] {Ch : Type} [AddCommGroup Ch] [Module.Free ℤ Ch]
end Main
end GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.FibUnit


