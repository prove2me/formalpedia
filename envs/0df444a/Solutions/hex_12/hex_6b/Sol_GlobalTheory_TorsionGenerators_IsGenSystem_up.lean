-- Prove2me | solution 1 for GlobalTheory.TorsionGenerators.IsGenSystem.up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:32:36.863935+00:00
-- url     : https://prove2.me/submissions/b770ffd9-b3c4-415d-9a91-8c7c8949d329

import Mathlib
import Definitions.hex_7d.hex_76.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_PowObjGeometricallyConnected
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_48.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearEquivOfPeriod
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueWeilIs
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_04.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIntermediateFieldOfPowEqOne
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Definitions.hex_3d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsLieCombOneIffComp
import Definitions.hex_8a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HermFormPrincipalDimOne
import Definitions.hex_78.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SubsingletonPrimeSpectrum
import Definitions.hex_f0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsTorsionGeneratorsRational
import Theorems.hex_41.hex_c8.Thm_GlobalTheory_TorsionGenerators_weilIs_extPt
import Theorems.hex_d0.hex_d8.Thm_GlobalTheory_TorsionGenerators_exists_torsion_extPt
import Theorems.hex_90.hex_d1.Thm_GlobalTheory_TorsionGenerators_extPt_eq_one_iff
import Theorems.hex_69.hex_fa.Thm_GlobalTheory_TorsionGenerators_unitsMap_injective
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Serre
open scoped CategoryTheory.Obj UpperHalfPlane TensorProduct
open GlobalTheory GlobalTheory.TorsionGenerators
variable {R : Type} [CommRing R]
variable {O : Type} [CommRing O] (P : Out.PolAV (Sp R)) (a : OAct O P.A) (tr : O → ℤ)
variable {P a tr} {K k : Type} [Field K] [Field k] {t : R →+* K} {t' : R →+* k} {β : K →+* k}
namespace GlobalTheory.TorsionGenerators
namespace IsGenSystem
theorem _root_.solution (hL : Out.Laws) [IsCommMonObj P.A] [IsAlgClosed K] [IsAlgClosed k] [CharZero K]
    (e : β.comp t = t') {ε : ℕ → (Over.mk (spMap t) ⟶ P.A)} {ζ : ℕ → Kˣ} (h : IsGenSystem P a tr t ε ζ) :
    IsGenSystem P a tr t' (fun n => extPt e ≫ ε n) (fun n => Units.map β.toMonoidHom (ζ n)) := by
  refine ⟨fun n hn => (h.1 n hn).map_of_injective (unitsMap_injective β), fun n m hn hm => ⟨?_, ?_⟩,
    fun n hn => ⟨fun c => ?_, fun x => ⟨fun hx => ?_, ?_⟩, fun c => ?_⟩⟩
  · rw [← map_pow, (h.2.1 n m hn hm).1]
  · rw [← comp_pow, (h.2.1 n m hn hm).2]
  · rw [Category.assoc, extPt_eq_one_iff, (h.2.2 n hn).1]
  · obtain ⟨y, rfl⟩ := exists_torsion_extPt hL P e hn hx
    rw [← comp_pow, extPt_eq_one_iff] at hx
    obtain ⟨c, rfl⟩ := ((h.2.2 n hn).2.1 y).1 hx
    exact ⟨c, (Category.assoc _ _ _).symm⟩
  · rintro ⟨c, rfl⟩
    rw [Category.assoc, ← comp_pow, ((h.2.2 n hn).2.1 _).2 ⟨c, rfl⟩, comp_one]
  · rw [Category.assoc, ← map_zpow]
    exact weilIs_extPt hL P e ((h.2.2 n hn).2.2 c)
end IsGenSystem
end GlobalTheory.TorsionGenerators
