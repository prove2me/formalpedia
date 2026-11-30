-- Prove2me | solution 1 for P2M_GlobalTheory_GtAn__exists_lifts_e2c672a96dd6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:22:48.193575+00:00
-- url     : https://prove2.me/submissions/79188b96-0600-4813-85b8-9334e3573036

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_a0.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsPrimitiveRootArcRoot
import Definitions.hex_5d.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CoeffFSumDerivEqFderiv
import Definitions.hex_82.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ExistsChartComplexPoint
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CardLeOfLinearIndependentTheta
import Definitions.hex_ca.hex_06.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_NonemptyGtAnOfToric
import Theorems.hex_6a.hex_82.Thm_GlobalTheory_GtDict_qk_equiv_add
import Theorems.hex_0d.hex_29.Thm_GlobalTheory_GtDict_qk_equiv_iff
import Theorems.hex_65.hex_29.Thm_GlobalTheory_GtDict_qk_surjective
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_cc.hex_aa.Thm_GlobalTheory_TorusExt_existsUnique_qkExt
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable {D : Datum H} {l : Level H} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable [Algebra (FractionRing ℂ) ℂ] [IsScalarTower ℂ (FractionRing ℂ) ℂ]
open GlobalTheory.GtAn₀
variable {b : O →+* ℂ} {a : ArcIn D l β ℂ b} (Λ : GtAn₀ a)
namespace GlobalTheory.GtAn₀
theorem _root_.solution {k : ℕ} [NeZero k] (p : Out.QkPt a.D₀ (FractionRing ℂ) k) : letI := H.starRing
    ∃ la : Λ.A.La, ∀ la', Λ.Lifts p la' ↔ ∃ m, la' = la + k • m := by
  letI := H.starRing
  have hf : (algebraMap (FractionRing ℂ) ℂ).comp (algebraMap (FractionRing ℂ) (FractionRing ℂ)) =
      algebraMap (FractionRing ℂ) ℂ := by
    rw [Algebra.algebraMap_self, RingHom.comp_id]
  obtain ⟨q, hq, huniq⟩ := TorusExt.existsUnique_qkExt a.bimult (algebraMap (FractionRing ℂ) ℂ) hf p
  obtain ⟨la, rfl⟩ := Λ.toGtDict.qk_surjective k q
  refine ⟨la, fun la' => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨m, hm⟩ := (Λ.toGtDict.qk_equiv_iff k la' la).1 (h _ hq)
    exact ⟨-m, by rw [hm, smul_neg, add_neg_cancel_right]⟩
  · rintro ⟨m, rfl⟩ q' hq'
    rw [huniq q' hq']
    exact TorusExt.equiv_symm a.bimult (Λ.toGtDict.qk_equiv_add k la m)
end GlobalTheory.GtAn₀
