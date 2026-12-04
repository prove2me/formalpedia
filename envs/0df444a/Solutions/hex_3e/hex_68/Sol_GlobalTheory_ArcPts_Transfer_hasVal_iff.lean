-- Prove2me | solution 1 for GlobalTheory.ArcPts.Transfer.hasVal_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:53:14.475283+00:00
-- url     : https://prove2.me/submissions/7754fb45-455e-4dc6-8eea-b4577dedcf65

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_24.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GermEqZeroOfThickenings
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_98.hex_23.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsSecThroughUp
import Theorems.hex_64.hex_26.Thm_GlobalTheory_ArcPts_Transfer_toStkA_wv
import Theorems.hex_62.hex_43.Thm_GlobalTheory_ArcPts_Transfer_agree_iff
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_09.hex_6f.Thm_GlobalTheory_FormalValue_toStkA_valR_eq_gs
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a9.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_injective
import Theorems.hex_f9.hex_01.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_top_le_iff_cpt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcPts GlobalTheory.ArcPts.Transfer
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts GlobalTheory.ConstFam GlobalTheory.FormalValue
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {R : Type} [CommRing R] [IsLocalRing R]
variable {w : LB.Iso L' (L.pull F)} {x : Sp R ⟶ X'}
namespace GlobalTheory.ArcPts.Transfer
theorem _root_.solution (hL : L.IsLB) (hL' : L'.IsLB) {p' : Y' ⟶ X'} {p : Y ⟶ X} {h : Y' ⟶ Y} (hψ : p' ≫ F = h ≫ p)
    {n : ℕ} {a : SecP L' p' n} {t : SecP L p n}
    (H : SecThrough w (fun _ : Fin 1 => p') (fun _ => p) (fun _ => (n : ℤ)) a t h) {z : Sp R ⟶ Y'}
    {τ : L.ι → R} {τ' : L'.ι → R} (hτ : FrmRel w (z ≫ p') τ τ') (r : R) :
    HasVal a z τ' r ↔ HasVal t (z ≫ h) τ r := by
  have e : (z ≫ h) ≫ p = (z ≫ p') ≫ F := by rw [Category.assoc, Category.assoc, hψ]
  unfold HasVal
  rw [e]
  refine agree_iff hL hL' (a := fun j => ArcPts.sval t (z ≫ h) j) (a' := fun k => ArcPts.sval a z k) hτ fun j k hj hk => ?_
  apply toStkA_injective
  have hj' : ⊤ ≤ (z ≫ h) ⁻¹ᵁ LB.wchart L (fun _ : Fin 1 => p) (fun _ => j) :=
    (top_le_iff_cpt _ _).2 (Set.mem_iInter.2 fun _ => by
      show ((z ≫ h) ≫ p) (cpt R) ∈ L.U j
      rw [e]; exact hj)
  have hk' : ⊤ ≤ z ⁻¹ᵁ LB.wchart L' (fun _ : Fin 1 => p') (fun _ => k) :=
    (top_le_iff_cpt _ _).2 (Set.mem_iInter.2 fun _ => hk)
  rw [map_mul, map_pow, toStkA_wv hj hk]
  refine (toStkA_valR_eq_gs _ _ _ hj' _).trans
    ((H _ z (cpt R) (fun _ => j) (fun _ => k) (fun _ => hj) (fun _ => hk)).trans
      (congrArg₂ (· * ·) ?_ (toStkA_valR_eq_gs _ _ _ hk' _).symm))
  rw [Fintype.prod_unique, zpow_natCast, Units.val_pow_eq_pow_val]
end GlobalTheory.ArcPts.Transfer
