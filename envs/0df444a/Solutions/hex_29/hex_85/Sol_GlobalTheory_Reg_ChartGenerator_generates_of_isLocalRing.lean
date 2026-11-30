-- Prove2me | solution 1 for GlobalTheory.Reg.ChartGenerator.generates_of_isLocalRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:46:59.901516+00:00
-- url     : https://prove2.me/submissions/67d8eef5-85d7-4ee3-9342-f7d95bd01e4a

import Mathlib
import Definitions.hex_b6.hex_72.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_MatrixTwoByTwoCongr
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_55.hex_40.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFibreSectionNowhereZeroOfPullbackTriple
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_MemNonzeroLocusOfPull
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_42.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsSecPullNonzeroOnFibres
import Definitions.hex_1d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsChartGeneratorPullbackGeneratesFibre
import Theorems.hex_03.hex_91.Thm_GlobalTheory_SectionBaseChange_mem_nonzeroLocus
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1b.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_not_isUnit
import Theorems.hex_64.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_nonzeroLocus
import Theorems.hex_ce.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_eq_iff
import Theorems.hex_b1.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Reg
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.ChartGenerator
open TopologicalSpace ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.H1 GlobalTheory.SectionBaseChange GlobalTheory.SecTransport GlobalTheory.Frames
namespace GlobalTheory.Reg.ChartGenerator
theorem _root_.solution (hT : SecTwistSt) {S : Scheme.{0}} (P : PolAV S) (C : Type) [CommRing C] [IsLocalRing C]
    (t : Sp C ⟶ S) (θ : (twistLB P.A P.L 1 (1 : Over.mk t ⟶ P.A)).Sec)
    (hθ : ∃ y, (fst (Over.mk t) P.A).left y = IsLocalRing.closedPoint C ∧ y ∈ nonzeroLocus θ)
    (s : (twistLB P.A P.L 1 (1 : Over.mk t ⟶ P.A)).Sec) :
    ∃! a : C, ∀ j, ∀ y ∈ (twistLB P.A P.L 1 (1 : Over.mk t ⟶ P.A)).U j,
      gs (𝟙 _) y _ (s.f j) = cst (fst (Over.mk t) P.A).left y a * gs (𝟙 _) y _ (θ.f j) := by
  obtain ⟨⟨b, hb⟩, -⟩ := hT S P 1 le_rfl C t 1
  have hq : Unique (Fin (1 ^ P.g)) := by rw [one_pow]; infer_instance
  have bij := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of C)).inv
  have basis : ∀ σ : (twistLB P.A P.L 1 (1 : Over.mk t ⟶ P.A)).Sec, ∃! a : C,
      ∀ j, ∀ y ∈ (twistLB P.A P.L 1 (1 : Over.mk t ⟶ P.A)).U j,
      gs (𝟙 _) y _ (σ.f j) = cst (fst (Over.mk t) P.A).left y a * gs (𝟙 _) y _ ((b hq.default).f j) := fun σ => by
    obtain ⟨r, hr, hu⟩ := hb σ
    obtain ⟨a, ha⟩ := bij.2 (r hq.default)
    refine ⟨a, (sec_eq_iff (fst (Over.mk t) P.A).left σ _ a).1 fun j => ?_, fun a' ha' => bij.1 ?_⟩
    · rw [hr j, Fintype.sum_unique, ← ha]; rfl
    · have e := (sec_eq_iff (fst (Over.mk t) P.A).left σ _ a').2 ha'
      have := hu (fun _ => (Scheme.ΓSpecIso (CommRingCat.of C)).inv.hom a') fun j => by
        rw [e j, Fintype.sum_unique]; rfl
      exact (congrFun this hq.default).trans ha.symm
  obtain ⟨u, hu, -⟩ := basis θ
  have un : IsUnit u := by
    by_contra hn
    obtain ⟨y, hy, hy'⟩ := hθ
    obtain ⟨j, hj, h⟩ := (SectionBaseChange.mem_nonzeroLocus θ y).1 hy'
    rw [hu j y hj] at h
    exact cst_not_isUnit _ y hy hn (isUnit_of_mul_isUnit_left h)
  obtain ⟨u, rfl⟩ := un
  obtain ⟨r, hr, hru⟩ := basis s
  refine ⟨r * (u⁻¹).val, fun j y hy => ?_, fun a ha => ?_⟩
  · rw [hr j y hy, hu j y hy, ← _root_.mul_assoc, ← cst_mul, Units.inv_mul_cancel_right]
  · refine (Units.eq_mul_inv_iff_mul_eq u).2 (hru _ fun j y hy => ?_)
    rw [ha j y hy, hu j y hy, ← _root_.mul_assoc, ← cst_mul]
end GlobalTheory.Reg.ChartGenerator
