-- Prove2me | Definitions.hex_40.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcGenericFibrePointsBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcGenericFibrePointsBaseChange
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T10:09:33.027178+00:00
-- url     : https://prove2.me/theorems/401afc81-c2d2-518e-b161-30e4b4f22e12
-- title:
--   Exists Arc Generic Fibre Points Base Change
-- statement:
--   Definitions and structural lemmas for Exists Arc Generic Fibre Points Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsArcGenericFibrePointsBaseChange.lean

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Theorems.hex_88.hex_21.Thm_GlobalTheory_Points_valR_add
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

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
namespace GlobalTheory.ArcBaseChange
open GlobalTheory.FieldBaseChange GlobalTheory.Points
section Values
variable {K F : Type} [Field K] [Field F] {X Y Y' Z : Scheme.{0}}
theorem le_wchart {R : Type} [CommRing R] {L : LB Z} {q : Y ⟶ Z} {x : Sp R ⟶ Y} {j : L.ι}
    (h : ⊤ ≤ (x ≫ q) ⁻¹ᵁ L.U j) : ⊤ ≤ x ⁻¹ᵁ LB.wchart L (fun _ : Fin 1 => q) (fun _ => j) :=
  fun _ hz => Set.mem_iInter.2 fun _ => h hz
abbrev SecM {R : Type} [CommRing R] (π : Y ⟶ Sp R) (L : LB Z) (q : Y ⟶ Z) (m : ℕ) : Type :=
  SecOver π (LB.LinComb L (K := Fin 1) (fun _ => q) (fun _ => (m : ℤ)))
def evalAt {R : Type} [CommRing R] (π : Y ⟶ Sp R) {L : LB Z} {q : Y ⟶ Z} (m : ℕ) (x : Sp R ⟶ Y)
    (hx : x ≫ π = 𝟙 _) (j : L.ι) (h : ⊤ ≤ (x ≫ q) ⁻¹ᵁ L.U j) : SecM π L q m →ₗ[R] R where
  toFun s := ArcPts.sval (show SecP L q m from s) x j
  map_add' s t := valR_add x _ (le_wchart h) _ _
  map_smul' c s := by
    refine (valR_mul x _ (le_wchart h) _ _).trans (congrArg (· * _) ?_)
    refine (valR_res x le_top (le_wchart h) _).trans ?_
    refine (valR_comp x π ⊤ _).symm.trans ?_
    rw [hx, ← Spec.map_id]
    exact valR_specMap (𝟙 _) c
variable {π : Y ⟶ Sp K} {π' : Y' ⟶ Sp F} {f : K →+* F} {p : Y' ⟶ Y} (hp : p ≫ π = π' ≫ spMap f)
  {L : LB Z} {q : Y ⟶ Z} {q' : Y' ⟶ Z} (hq : q' = p ≫ q)
abbrev pullM (m : ℕ) : SecM π L q m →ₛₗ[f] SecM π' L q' m :=
  pullOver L (fun _ : Fin 1 => (m : ℤ)) hp (fun _ => hq)
end Values
section Fibre
variable {K F : Type} [Field K] [Field F] {S : Scheme.{0}} (G : Over S) (y : Sp K ⟶ S) (f : K →+* F)
def toSmall : Over.mk (spMap f ≫ y) ⟶ Over.mk y := Over.homMk (spMap f) rfl
def fibMap : pullback G.hom (spMap f ≫ y) ⟶ pullback G.hom y :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ spMap f) (by rw [pullback.condition, Category.assoc])
theorem fibMap_fst : pullback.fst G.hom (spMap f ≫ y) = fibMap G y f ≫ pullback.fst G.hom y :=
  (pullback.lift_fst _ _ _).symm
theorem fibMap_snd : fibMap G y f ≫ pullback.snd G.hom y = pullback.snd G.hom (spMap f ≫ y) ≫ spMap f :=
  pullback.lift_snd _ _ _
variable {G y}
abbrev pullFib (L : LB G.left) (m : ℕ) : SecM (pullback.snd G.hom y) L (pullback.fst G.hom y) m →ₛₗ[f]
    SecM (pullback.snd G.hom (spMap f ≫ y)) L (pullback.fst G.hom (spMap f ≫ y)) m :=
  pullM (fibMap_snd G y f) (fibMap_fst G y f) m
end Fibre
section Ext
variable {K F : Type} [Field K] [Field F] [Algebra K F] {S : Scheme.{0}} {G : Over S} [GrpObj G] {y : Sp K ⟶ S}
  {L : LB G.left}
end Ext
section Theta
variable {O : Type} [CommRing O] [StarRing O] (A : AnArc O)
end Theta
end GlobalTheory.ArcBaseChange


