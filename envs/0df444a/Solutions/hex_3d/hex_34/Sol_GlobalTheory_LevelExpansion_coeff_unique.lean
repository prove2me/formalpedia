-- Prove2me | solution 1 for GlobalTheory.LevelExpansion.coeff_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:44:25.473895+00:00
-- url     : https://prove2.me/submissions/1f14774e-9ba0-459c-9d6e-5d16099253c8

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_65.hex_20.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDescentOfIsReduced
import Definitions.hex_7a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusStableAffineOpenFunctionsWeightGraded
import Definitions.hex_0c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValTorusPointAndTranslate
import Definitions.hex_41.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalEqZeroOfSumMulCoord
import Definitions.hex_a2.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_StalkMapInjectiveOfFlat
import Definitions.hex_e2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThickTorusLevelWeightExpansion
import Theorems.hex_af.hex_71.Thm_GlobalTheory_LevelExpansion_good_comp
import Theorems.hex_1b.hex_e4.Thm_GlobalTheory_LevelExpansion_sval_comp
import Theorems.hex_7e.hex_23.Thm_GlobalTheory_LevelExpansion_val_comp
import Theorems.hex_ca.hex_16.Thm_GlobalTheory_LevelExpansion_sval_secSub
import Theorems.hex_ed.hex_20.Thm_GlobalTheory_LevelExpansion_sval_eq_zero
import Theorems.hex_fa.hex_a2.Thm_GlobalTheory_LiftTest_main
import Theorems.hex_1c.hex_24.Thm_GlobalTheory_TorusGrading_val_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_ed.hex_eb.Thm_GlobalTheory_sval_eq_zero_of_sum_mul_coord
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_79.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_ext_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory
open GlobalTheory.LevelExpansion
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegPre R} {e : ℕ}
  {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] (g : GtCoord I D e G)
namespace GlobalTheory.LevelExpansion
theorem _root_.solution (k : ℕ)
    (f f' : ∀ α : D.X, LB.Sec (LB.LinComb D.P.L (fun i => (D.prBe I e).left ≫ D.famφB α i) (DegPre.famε k)))
    (s s' : Finset D.X) (h₀ : ∀ α ∉ s, ∀ j, (f α).f j = 0) (h₀' : ∀ α ∉ s', ∀ j, (f' α).f j = 0)
    (h : ∀ (z : (thickObj R I e G).left) (J), Good D.P.L z J →
      ∑ α ∈ s, sval (f α) g.q.left z J * (val (g.t α) (𝟙 (thickObj R I e G).left) z J).val =
        ∑ α ∈ s', sval (f' α) g.q.left z J * (val (g.t α) (𝟙 (thickObj R I e G).left) z J).val) : f = f' := by
  classical
  have : IsClosedImmersion (thick R I e) := IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
  have : Mono (D.prBe I e).left := inferInstanceAs (Mono (pullback.fst D.P.A.hom (thick R I e)))
  funext α
  by_cases hα : α ∈ s ∪ s'
  swap
  · rw [Finset.mem_union, not_or] at hα
    exact DVR.SecOps.sec_ext fun j => (h₀ α hα.1 j).trans (h₀' α hα.2 j).symm
  have H := sval_eq_zero_of_sum_mul_coord R I D e G g _ (D.prBe I e) _ _ _ (fun α => secSub (f α) (f' α)) (s ∪ s')
    (fun Z x r hr z J hJ => by
      obtain rfl : r = x ≫ g.q.left := (cancel_mono (D.prBe I e).left).1 (hr.trans (Category.assoc _ _ _).symm)
      have hJ' := good_comp x hJ
      have E := h (x z) _ hJ'
      rw [Finset.sum_subset (Finset.subset_union_left (s₂ := s')) (fun β _ hβ => by
          rw [sval_eq_zero _ (h₀ β hβ) _ hJ', zero_mul]),
        Finset.sum_subset (Finset.subset_union_right (s₁ := s) (s₂ := s')) (fun β _ hβ => by
          rw [sval_eq_zero _ (h₀' β hβ) _ hJ', zero_mul]), ← sub_eq_zero, ← Finset.sum_sub_distrib] at E
      have E' := congrArg (x.stalkMap z).hom E
      rw [map_sum, map_zero] at E'
      refine Eq.trans (Finset.sum_congr rfl fun β _ => ?_) E'
      rw [← sub_mul, map_mul]
      refine congrArg₂ (· * ·) ((sval_comp _ x g.q.left hJ).trans (congrArg _ (sval_secSub _ _ _ hJ'))) ?_
      exact (congrArg (fun y => (val (g.t β) y z J).val) (Category.comp_id x).symm).trans (val_comp _ x (𝟙 _) hJ))
    α hα
  have H' := LiftTest.main R I D e G g _ (D.prBe I e) _ D.P.L D.P.isLB _ _ _ _ H
  refine DVR.SecOps.sec_ext (sec_ext_val D.P.isLB fun y J hJ => sub_eq_zero.1 ((sval_secSub _ _ _ hJ).symm.trans
    (H' _ (𝟙 _) ⟨(thickObj R I e D.P.A).hom, (Category.id_comp _).symm⟩ y J hJ)))
end GlobalTheory.LevelExpansion
