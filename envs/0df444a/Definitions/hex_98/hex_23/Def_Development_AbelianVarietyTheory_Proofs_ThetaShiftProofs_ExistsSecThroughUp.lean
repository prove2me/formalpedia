-- Prove2me | Definitions.hex_98.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSecThroughUp
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSecThroughUp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T07:45:56.847794+00:00
-- url     : https://prove2.me/theorems/9823799f-fa5b-590b-9b21-cb3ea8003713
-- title:
--   Exists Sec Through Up
-- statement:
--   Definitions and structural lemmas for Exists Sec Through Up, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsSecThroughUp.lean

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ArcPts.Transfer
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts GlobalTheory.ConstFam GlobalTheory.FormalValue
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
section Sec
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {K : Type} [Fintype K]
  {w : LB.Iso L' (L.pull F)} {φ' : K → (Y' ⟶ X')} {φ : K → (Y ⟶ X)} {ε : K → ℤ} {h : Y' ⟶ Y}
end Sec
section Frm
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {R : Type} [CommRing R] [IsLocalRing R]
def wv (w : LB.Iso L' (L.pull F)) (x : Sp R ⟶ X') (j : L.ι) (k : L'.ι) : R :=
  valR x ((LB.div (L.pull F) L').U (fun _ => j, k)) (w.s (fun _ => j, k)).val
def FrmRel (w : LB.Iso L' (L.pull F)) (x : Sp R ⟶ X') (τ : L.ι → R) (τ' : L'.ι → R) : Prop :=
  ∀ j k, ⊤ ≤ x ⁻¹ᵁ (LB.div (L.pull F) L').U (fun _ => j, k) → τ j = wv w x j k * τ' k
variable {w : LB.Iso L' (L.pull F)} {x : Sp R ⟶ X'}
end Frm
section Main
open MonObj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {S S' : Scheme.{0}}
  {t : SAB H S} {t' : SAB H S'} {f : S' ⟶ S} (m : SABMap t' t f) {R : Type} [CommRing R] (y' : Sp R ⟶ S')
theorem isPullback_fibre : IsPullback (pullback.fst t'.G.hom y' ≫ m.φ) (pullback.snd t'.G.hom y') t.G.hom (y' ≫ f) :=
  (IsPullback.of_hasPullback t'.G.hom y').paste_horiz m.cart.1
def fibIso : pullback t'.G.hom y' ≅ pullback t.G.hom (y' ≫ f) := (isPullback_fibre m y').isoPullback
variable [IsLocalRing R] {w : LB.Iso t'.PP.L (t.PP.L.pull m.φ)}
end Main
section Gen
open MonObj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} [StarRing (𝓞 E)] {S S' : Scheme.{0}}
  {A : AnArc (𝓞 E)} {t : SAB H S} {t' : SAB H S'} {f : S' ⟶ S} {m : SABMap t' t f}
  {w : LB.Iso t'.PP.L (t.PP.L.pull m.φ)} {y' : Sp ℂ⸨X⸩ ⟶ S'}
end Gen
end GlobalTheory.ArcPts.Transfer
namespace GlobalTheory.ArcPts
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped LaurentSeries
end GlobalTheory.ArcPts


