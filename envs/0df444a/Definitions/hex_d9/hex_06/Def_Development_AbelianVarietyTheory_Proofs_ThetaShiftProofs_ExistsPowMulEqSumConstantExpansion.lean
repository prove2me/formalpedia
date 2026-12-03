-- Prove2me | Definitions.hex_d9.hex_06.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowMulEqSumConstantExpansion
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowMulEqSumConstantExpansion
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T08:16:45.054287+00:00
-- url     : https://prove2.me/theorems/d90681c3-a976-5689-9161-07e9ce0d4191
-- title:
--   Exists Pow Mul Eq Sum Constant Expansion
-- statement:
--   Definitions and structural lemmas for Exists Pow Mul Eq Sum Constant Expansion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsPowMulEqSumConstantExpansion.lean

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c4.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IdealPart
import Definitions.hex_70.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsAdicCompleteIdealEps
import Definitions.hex_05.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecValFeTranslate
import Theorems.hex_09.hex_6f.Thm_GlobalTheory_FormalValue_toStkA_valR_eq_gs
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_13.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_add
import Theorems.hex_a9.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_injective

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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory.ConstTan
namespace GlobalTheory.ConstExpSpan
open GlobalTheory.ConstFam GlobalTheory.FieldBaseChange
def valLin {R Z : Type} [CommRing R] [CommRing Z] [IsLocalRing Z] {Y : Scheme.{0}} (π : Y ⟶ Sp R) (M : LB Y)
    (κ : R →+* Z) (p : Sp Z ⟶ Y) (hp : p ≫ π = spMap κ) (i : M.ι) (hi : ⊤ ≤ p ⁻¹ᵁ M.U i) :
    SecOver π M →ₛₗ[κ] Z where
  toFun s := valR p (M.U i) (LB.Sec.f s i)
  map_add' s t := toStkA_injective (by
    rw [map_add, FormalValue.toStkA_valR_eq_gs _ _ _ hi, FormalValue.toStkA_valR_eq_gs _ _ _ hi,
      FormalValue.toStkA_valR_eq_gs _ _ _ hi]
    exact gs_add p _ _ (hi trivial) _ _)
  map_smul' r s := toStkA_injective (by
    have H : constVal (p ≫ π) (cpt Z) r = toStkA (cpt Z) (κ r) := by
      rw [hp, ← Category.id_comp (spMap κ)]
      exact (constVal_specMap _ κ _ r).trans (gs_eq (𝟙 _) _ ⊤ trivial _)
    rw [smul_eq_mul, map_mul, FormalValue.toStkA_valR_eq_gs _ _ _ hi, FormalValue.toStkA_valR_eq_gs _ _ _ hi, ← H]
    exact gs_smul π p _ _ (hi trivial) r _)
end GlobalTheory.ConstExpSpan


