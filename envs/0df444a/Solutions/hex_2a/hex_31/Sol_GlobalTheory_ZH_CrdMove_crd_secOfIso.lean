-- Prove2me | solution 1 for GlobalTheory.ZH.CrdMove.crd_secOfIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:00:12.103409+00:00
-- url     : https://prove2.me/submissions/ac5b1692-fba6-408e-a163-8715b2fdf707

import Mathlib
import Definitions.hex_87.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_EqOfValHomEq
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_87.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsSecKIsUnit
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_c1.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValRConstHom
import Theorems.hex_14.hex_c4.Thm_ReciprocityTheory_ChartRestriction_G_DVR_secOfIso_spec
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
namespace GlobalTheory.ZH.CrdMove
open GlobalTheory.VeryAmpleCharts GlobalTheory.ZH.CrdCalc GlobalTheory.FieldBaseChange
variable {X X' Y : Scheme.{0}} {R : Type} [CommRing R] {I : Type}
private lemma valR_rs_eq_valR {R : Type} [CommRing R] (x : Sp R ⟶ Y) {U V : Y.Opens} (hVU : V ≤ U)
    (h : ⊤ ≤ x ⁻¹ᵁ V) (f : Γ(Y, U)) : valR x V (rs hVU f) = valR x U f := by
  have h' : ⊤ ≤ x ⁻¹ᵁ U := fun p hp => hVU (h hp)
  have k : Y.presheaf.map (homOfLE hVU).op ≫ x.appLE V ⊤ h = x.appLE U ⊤ h' := by
    rw [Scheme.Hom.map_appLE]
  unfold rs
  rw [valR, valR, dif_pos h, dif_pos h', ← k]
  rfl
private lemma valR_mul_lemma_2 {R : Type} [CommRing R] (x : Sp R ⟶ Y) (U : Y.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U)
    (f g : Γ(Y, U)) : valR x U (f * g) = valR x U f * valR x U g := by
  rw [valR, valR, valR, dif_pos h, dif_pos h, dif_pos h, map_mul, map_mul]
private lemma isUnit_valR_of_unit {R : Type} [CommRing R] (x : Sp R ⟶ Y) (U : Y.Opens) (h : ⊤ ≤ x ⁻¹ᵁ U)
    (u : Γ(Y, U)ˣ) : IsUnit (valR x U (u : Γ(Y, U))) := by
  rw [valR, dif_pos h]
  exact (u.isUnit.map _).map _
end GlobalTheory.ZH.CrdMove
end
end

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.CrdMove
open GlobalTheory.VeryAmpleCharts GlobalTheory.ZH.CrdCalc GlobalTheory.FieldBaseChange
variable {X X' Y : Scheme.{0}} {R : Type} [CommRing R] {I : Type}
namespace GlobalTheory.ZH.CrdMove
theorem _root_.solution [IsLocalRing R] {A B : LB Y} {u : LB.Iso A B} (hu : u.IsGen) (hA : A.IsLB) (hB : B.IsLB)
    (t : I → B.Sec) {x : Sp R ⟶ Y} {v : I → R} (h : Crd A (fun i => secOfIso (t i) hu hA hB) x v) :
    Crd B t x v := by
  obtain ⟨l, c, hl, hv⟩ := h
  obtain ⟨b, hb⟩ : ∃ b, x (IsLocalRing.closedPoint R) ∈ A.U l ⊓ B.U b := by
    have := cover_inf hB l (hl (Set.mem_univ (IsLocalRing.closedPoint R)))
    simpa [TopologicalSpace.Opens.mem_iSup] using this
  have hV : ⊤ ≤ x ⁻¹ᵁ (A.U l ⊓ B.U b) := fun p _ =>
    (IsLocalRing.specializes_closedPoint (R := R) p).mem_open (x ⁻¹ᵁ (A.U l ⊓ B.U b)).isOpen hb
  obtain ⟨w, hw⟩ := isUnit_valR_of_unit x _ hV ((res (divLe l b) (u.s (b, l)))⁻¹)
  refine ⟨b, c * w, hV.trans (Scheme.Hom.preimage_mono x inf_le_right), fun j => ?_⟩
  have e := congrArg (valR x (A.U l ⊓ B.U b)) (secOfIso_spec (t j) hu hA hB l b)
  rw [valR_rs_eq_valR x _ hV] at e
  unfold isoCand at e
  rw [valR_mul_lemma_2 x _ hV, valR_rs_eq_valR x _ hV] at e
  show v j = _
  rw [hv j]
  show (c : R) * valR x (A.U l) ((secOfIso (t j) hu hA hB).f l) = _
  rw [e, ← hw, Units.val_mul]
  ring
end GlobalTheory.ZH.CrdMove
