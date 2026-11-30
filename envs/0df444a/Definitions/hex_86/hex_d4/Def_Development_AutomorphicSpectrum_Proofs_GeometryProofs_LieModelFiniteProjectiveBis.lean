-- Prove2me | Definitions.hex_86.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveBis
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveBis
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T08:51:09.610604+00:00
-- url     : https://prove2.me/theorems/86d43fee-9318-519f-a39b-76d6dbf83ef9
-- title:
--   Lie Model Finite Projective Bis
-- statement:
--   Definitions and structural lemmas for Lie Model Finite Projective Bis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieModelFiniteProjectiveBis.lean

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_7c.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieChart
import Definitions.hex_22.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinearStatement
import Definitions.hex_62.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationSheafGlueModulesStatement
import Definitions.hex_f9.hex_40.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProjectiveModulesGlueCoverStatement
import Definitions.hex_ce.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizedModuleBaseChangeStatement
import Definitions.hex_4e.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualModuleFiniteProjectiveStatement
import Definitions.hex_ff.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualNumberPointsGlueStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.LieFin
variable {S : Scheme.{0}} {G : Over S} [GrpObj G]
theorem unit_of_dvd {R : Type} [CommRing R] {a g : R} (h : a ∣ g) :
    IsUnit (algebraMap R (Localization.Away g) a) :=
  isUnit_of_dvd_unit (map_dvd _ h) (IsLocalization.Away.algebraMap_isUnit g)
def cmap {R : Type} [CommRing R] {g g' : R} (h : g ∣ g') :
    Localization.Away g →ₐ[R] Localization.Away g' :=
  IsLocalization.liftAlgHom (M := Submonoid.powers g) (f := Algebra.ofId R (Localization.Away g'))
    (by
      rintro ⟨_, n, rfl⟩
      simpa [Algebra.ofId_apply] using (unit_of_dvd h).pow n)
abbrev Idx {R J : Type} [CommRing R] (f : J → R) : Type := {g : R // ∃ i, f i ∣ g}
abbrev ptAt {R : Type} [CommRing R] (x : Sp R ⟶ S) (g : R) : Sp (Localization.Away g) ⟶ S :=
  spMap (algebraMap R (Localization.Away g)) ≫ x
end GlobalTheory.CompanionTheory.Ar.LieFin


