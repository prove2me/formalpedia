-- Prove2me | solution 1 for GlobalTheory.ThetaObjCompare.coords_exists_unit
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:51:43.700353+00:00
-- url     : https://prove2.me/submissions/3bc37d84-e54a-4b2c-9622-f1849b3eb831

import Mathlib
import Definitions.hex_7e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NotMemBasicOpenOfGeom
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_a4.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsIdealOfLocally
import Definitions.hex_94.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChange
import Definitions.hex_a7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaConstantsUniqueUpToUnit
import Definitions.hex_75.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasTh
import Definitions.hex_57.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaPointsVanishingIdealRadicalHomogeneous
import Definitions.hex_25.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CoordsExistsUnit
import Theorems.hex_37.hex_e0.Thm_GlobalTheory_SegreCoord_eq_of_away
import Theorems.hex_e6.hex_ab.Thm_GlobalTheory_ThetaClosed_exists_unit_of_minors
import Theorems.hex_cd.hex_59.Thm_GlobalTheory_ThetaObjCompare_coords_baseChange
import Theorems.hex_d2.hex_eb.Thm_GlobalTheory_ThetaObjCompare_coords_minor
import Theorems.hex_61.hex_b9.Thm_GlobalTheory_ThetaObjCompare_coords_span
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.ZM GlobalTheory.IndefiniteRowSideFullHecke.ThetaCosetLabels
noncomputable section
open GlobalTheory GlobalTheory.ThetaObjCompare
attribute [local instance] MvPolynomial.gradedAlgebra
open MvPolynomial HomogeneousIdeal
variable {σ B R R' : Type} [CommRing B] [CommRing R] [CommRing R'] {y : Sp R ⟶ PJ σ B} {β : B →+* R} {v w : σ → R}
theorem solution (h : HasCoords y β v) (h' : HasCoords y β w) : ∃ u : Rˣ, ∀ a, v a = u * w a := by
  refine ThetaClosed.exists_unit_of_minors (coords_span h) (coords_span h') fun a c => ?_
  refine SegreCoord.eq_of_away fun q => ?_
  obtain ⟨i, hi⟩ : ∃ i, v i ∉ q.asIdeal := by
    by_contra! hc
    exact q.2.ne_top (top_le_iff.1 (coords_span h ▸ Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hc i)))
  refine ⟨v i, hi, ?_⟩
  simpa only [map_mul] using coords_minor (coords_baseChange h (algebraMap R (Localization.Away (v i))))
    (coords_baseChange h' _) (i := i) (IsLocalization.Away.algebraMap_isUnit _) a c
