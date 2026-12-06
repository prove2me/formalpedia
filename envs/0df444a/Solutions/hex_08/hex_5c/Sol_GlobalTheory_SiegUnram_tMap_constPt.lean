-- Prove2me | solution 1 for GlobalTheory.SiegUnram.tMap_constPt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T19:45:10.417696+00:00
-- url     : https://prove2.me/submissions/3ce75a71-9abe-4c32-8584-847646d8c725

import Mathlib
import Definitions.hex_e3.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsSeparatedOfIsQProjOver
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_c5.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelAbelianSchemeConstOverDualNumbers
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullback
import Definitions.hex_71.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsGrpPullbackOfLoc
import Definitions.hex_79.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UnramifiedQuasiFiniteOfTangent
import Definitions.hex_2b.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SymplecticDatumTorsionLevel
import Theorems.hex_92.hex_20.Thm_GlobalTheory_ConstTheta_fst_comp_const
import Theorems.hex_0c.hex_34.Thm_GlobalTheory_ConstTheta_tMap_of_const
import Theorems.hex_b0.hex_4b.Thm_GlobalTheory_FamRep_IsTM_cancel
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_24.hex_fc.Thm_GlobalTheory_FamRep_tMap_comp
import Theorems.hex_bb.hex_71.Thm_GlobalTheory_tObj_pull
import Theorems.hex_da.hex_62.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_cancel
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.SiegUnram
open GlobalTheory.FamRep
variable {o : Type} [CommRing o] {S S' : Scheme.{0}} {g k : ℕ} {J : Type} {b : TBase o k} {s : S ⟶ Sp o}
  {s' : S' ⟶ Sp o}
namespace GlobalTheory.SiegUnram
theorem _root_.solution (L₁ : Out.Laws) (L₂ : Out.Laws2)
    (L₃ : ∀ (S : Scheme.{0}) (P : Out.PolAV S) (M : LB P.A.left), M.IsLB → ∃ t : LB.Gen (Theta P.A M), t.IsGen)
    {K : Type} [Field K] {s : Sp (DualNumber K) ⟶ Sp o} (t : TObj g k J b s) {w w' : J} (prim : t.Prim w w')
    {Y : Scheme.{0}} {G : Over Y} [GrpObj G] {y : Sp (DualNumber K) ⟶ Y} {χ : t.A.left ⟶ G.left}
    (h : IsGrpPullback t.A G y χ) (hy : y = constPt y) : TMap t t (constPt (𝟙 _)) := by
  let q : Sp K ⟶ Sp (DualNumber K) := spMap (TrivSqZeroExt.fstHom K K K).toRingHom
  let r : Sp (DualNumber K) ⟶ Sp K := spMap (algebraMap K (DualNumber K))
  have hqr : q ≫ r = 𝟙 _ := GlobalTheory.ConstTheta.fst_comp_const
  have hy' : y = r ≫ q ≫ y := hy
  obtain ⟨t₀, io, c₁, c₂, c₃, c₄⟩ := GlobalTheory.tObj_pull o g k J b _ _ s (q ≫ s) q t rfl
  have h₀ : IsGrpPullback t₀.A G (q ≫ y) (io ≫ χ) := c₁.comp h
  let ψ : t.A.left ⟶ t₀.A.left := h₀.1.lift χ (t.A.hom ≫ r) (by rw [h.1.w, Category.assoc, ← hy'])
  have i₁ : ψ ≫ io ≫ χ = χ := h₀.1.lift_fst _ _ _
  have i₂ : ψ ≫ t₀.A.hom = t.A.hom ≫ r := h₀.1.lift_snd _ _ _
  have k₀ : IsGrpPullback t.A t₀.A r ψ := h₀.cancel (h.congr hy' i₁.symm) i₂
  have k₁ : io ≫ ψ = 𝟙 _ := by
    apply h₀.1.hom_ext
    · rw [Category.assoc, i₁, Category.id_comp]
    · rw [Category.assoc, i₂, ← Category.assoc, c₁.1.w, Category.assoc, hqr, Category.id_comp, Category.comp_id]
  have T₁ := GlobalTheory.ConstTheta.tMap_of_const L₁ L₂ L₃ o g k J b w w' K _ _ t t₀ io ψ prim c₁ c₂ c₃ c₄ k₀ k₁
  have T₂ := tMap_comp T₁ ⟨io, c₁, c₂, c₃, c₄⟩
  unfold constPt
  rw [Category.comp_id]
  exact T₂
end GlobalTheory.SiegUnram
