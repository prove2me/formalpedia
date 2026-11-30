-- Prove2me | solution 1 for GlobalTheory.ZH.GeoModel.exists_intGood
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:56:20.3709+00:00
-- url     : https://prove2.me/submissions/16592b8b-81f0-43fd-8fcf-3efddf7ba8f8

import Mathlib
import Definitions.hex_6a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsBasisB
import Definitions.hex_2b.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsLevelPoint
import Theorems.hex_b2.hex_65.Thm_GlobalTheory_ZH_GeoModel_isDominant_gPt
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.GeoModel
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.UT
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
variable {ρ : S.Real} {p : ℕ} [Fact p.Prime] {y₀ : S.R →+* PadicAlgCl p}
namespace GlobalTheory.ZH.GeoModel
theorem _root_.solution (u : ρ.UTest p y₀) :
    ∃ J, u.IntGood J ∧ ∀ z, Good u.D.toPre.P.L z J := by
  classical
  have hsep : IsSeparated u.D.toPre.P.A.hom := by
    have := u.D.toPre.P.isAb.proper
    infer_instance
  have hc : ∀ x : u.D.toPre.P.A.left, ∃ i, x ∈ u.D.toPre.P.L.U i := fun x =>
    TopologicalSpace.Opens.mem_iSup.1 (by rw [u.D.toPre.P.isLB.cover]; trivial)
  choose ch hch using hc
  have := isDominant_gPt p
  let P : (Sp (PadicAlgCl p) ⟶ u.D.toPre.P.A.left) → Prop := fun φ =>
    ∃ ψ : Sp (OO p) ⟶ u.D.toPre.P.A.left, ψ ≫ u.D.toPre.P.A.hom = spMap u.j ∧ gPt p ≫ ψ = φ
  let J : (Sp (PadicAlgCl p) ⟶ u.D.toPre.P.A.left) → u.D.toPre.P.L.ι := fun φ =>
    if h : P φ then ch (h.choose (cPt p)) else ch (φ (IsLocalRing.closedPoint _))
  have key : ∀ (ψ : Sp (OO p) ⟶ u.D.toPre.P.A.left) (w : Sp (OO p)), ψ w ∈ u.D.toPre.P.L.U (ch (ψ (cPt p))) :=
    fun ψ w => ((IsLocalRing.specializes_closedPoint w).map ψ.continuous).mem_open
      (u.D.toPre.P.L.U _).isOpen (hch _)
  refine ⟨J, fun ψ hψ => ?_, fun z φ => ?_⟩
  · have h : P (gPt p ≫ ψ) := ⟨ψ, hψ, rfl⟩
    have e : h.choose = ψ :=
      ext_of_isDominant_of_isSeparated u.D.toPre.P.A.hom (h.choose_spec.1.trans hψ.symm) (gPt p) h.choose_spec.2
    have hJ : J (gPt p ≫ ψ) = ch (ψ (cPt p)) := by
      simp only [J]; rw [dif_pos h, e]
    intro w _
    show ψ w ∈ u.D.toPre.P.L.U (J (gPt p ≫ ψ))
    rw [hJ]; exact key ψ w
  · show φ z ∈ u.D.toPre.P.L.U (J φ)
    by_cases h : P φ
    · have hJ : J φ = ch (h.choose (cPt p)) := by simp only [J]; rw [dif_pos h]
      rw [hJ]
      have e : φ z = h.choose (gPt p z) := by
        conv_lhs => rw [← h.choose_spec.2]
        rfl
      rw [e]; exact key _ _
    · have hJ : J φ = ch (φ (IsLocalRing.closedPoint _)) := by simp only [J]; rw [dif_neg h]
      rw [hJ]
      have e : z = IsLocalRing.closedPoint (PadicAlgCl p) := Subsingleton.elim (α := PrimeSpectrum (PadicAlgCl p)) _ _
      rw [e]; exact hch _
end GlobalTheory.ZH.GeoModel
