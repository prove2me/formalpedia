-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etaleSimplicialCochain_scheme_class_of_evaluation_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:55:30.327007+00:00
-- url     : https://prove2.me/submissions/f29d889f-b7d7-47c6-96a0-92e7fa1807d5

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_e1.hex_7d.Def_Development_EtaleCohomology_TateTwists_EtaleSchemeGlobalSectionCohomologyClass
import Definitions.hex_c7.hex_f0.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainExistsFromNaturalSections
import Theorems.hex_41.hex_65.Thm_LateralTheory_EtaleFoundations_etaleSimplicialCochain_scheme_section_extension_degree_zero
import Theorems.hex_91.hex_d4.Thm_LateralTheory_EtaleFoundations_res_id
import Theorems.hex_c6.hex_5b.Thm_LateralTheory_EtaleFoundations_map_res
import Theorems.hex_79.hex_d2.Thm_LateralTheory_EtaleFoundations_etaleSimplicialCochain_scheme_section_extension_naturality
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.EtaleFoundations
namespace LateralTheory.EtaleFoundations
theorem _root_.solution (hmk : EtaleSimplicialCochainExistsFromNaturalSections) (hdl : EtaleSimplicialCochainEvaluationDifferentialFormula)
    (hb : EtaleSimplicialCochainEvaluationProperties) (hcob : EtaleSimplicialSchemeCocycleVanishingAtIdIsCoboundary) : EtaleSchemeGlobalSectionCohomologyClass := by
  intro R _ X I m n k hmn hnk

  have v0 : ∀ {q : ℤ} (β : Cochain ((chains R).obj (sch.obj X)) I q) (U : Scheme.{0}) (x : Sx (sch.obj X) 0 U),
      ev β 0 q (by simp) U x = Sec.res (x : U ⟶ X) (ev β 0 q (by simp) X (𝟙 X)) := by
    intro q β U x
    rw [(hb R).2.1 β 0 q (by simp) U X x (𝟙 X)]
    rfl
  refine ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨α, hα⟩ := hmk R (a0 X I n z) (etaleSimplicialCochain_scheme_section_extension_naturality X I n z)
    have hδ : δ n k α = 0 := by
      apply (hb R).2.2.1
      intro p s h U x
      rw [((hb R).1 (δ n k α) (δ n k α) p s h U x).2.2.1]
      cases p with
      | zero =>
        obtain rfl : s = k := by omega
        rw [(hdl R hnk α U).1 x, hα, etaleSimplicialCochain_scheme_section_extension_degree_zero]
        exact (map_res (I.d n s) (x : U ⟶ X) z).trans (by rw [hz]; simp [Sec.res])
      | succ p =>
        rw [(hdl R hnk α U).2 p (-((p + 1 : ℕ) : ℤ) + n) s rfl h x]
        simp only [hα]
        cases p with
        | zero =>
          obtain rfl : s = n := by omega
          simp [a0, Fin.sum_univ_two]
          rw [show x.face 0 = x from rfl, show x.face 1 = x from rfl]
          exact add_neg_cancel _
        | succ p => simp [a0]
    refine ⟨Cocycle.mk α k hnk hδ, ?_, ?_⟩
    · intro U x; exact hα 0 n (by simp) U x
    · intro p s h U x; rw [show (Cocycle.mk α k hnk hδ).1 = α from rfl, hα]; rfl
  · intro α
    have hd0 : Sec.map (I.d n k) (ev α.1 0 n (by simp) X (𝟙 X)) = 0 := by
      rw [← (hdl R hnk α.1 X).1 (𝟙 X), Cocycle.δ_eq_zero]
      exact ((hb R (E := sch.obj X) (I := I) (n := k)).1 0 0 0 k (by simp) X (𝟙 X)).2.2.1
    refine ⟨hd0, ?_⟩
    rw [CohomologyClass.mk_eq_zero_iff, mem_coboundaries_iff α m hmn]
    constructor
    · rintro ⟨β, hβ⟩
      refine ⟨ev β 0 m (by simp) X (𝟙 X), ?_⟩
      rw [← (hdl R hmn β X).1 (𝟙 X), hβ]
    · rintro ⟨y, hy⟩
      obtain ⟨γ, hγ⟩ := hmk R (a0 X I m y) (etaleSimplicialCochain_scheme_section_extension_naturality X I m y)
      have hc : δ n k (α.1 - δ m n γ) = 0 := by
        rw [δ_sub, Cocycle.δ_eq_zero, δ_δ, sub_zero]
      obtain ⟨β, hβ⟩ := hcob R X I m n hmn (Cocycle.mk (α.1 - δ m n γ) k hnk hc) (by
        have e := ((hb R).1 (α : Cochain ((chains R).obj (sch.obj X)) I n) (δ m n γ) 0 n (by simp) X (𝟙 X)).2.1
        have e2 : ev (δ m n γ) 0 n (by simp) X (𝟙 X) = Sec.map (I.d m n) y := by
          rw [(hdl R hmn γ X).1 (𝟙 X)]
          exact congrArg (Sec.map (I.d m n)) ((hγ 0 m (by simp) X (𝟙 X)).trans (res_id y))
        exact e.trans ((congrArg (ev (α : Cochain ((chains R).obj (sch.obj X)) I n) 0 n (by simp) X (𝟙 X) - ·) e2).trans
          (sub_eq_zero.mpr hy.symm)))
      refine ⟨β + γ, ?_⟩
      rw [δ_add, hβ]
      show α.1 - δ m n γ + δ m n γ = α.1
      abel
end LateralTheory.EtaleFoundations
