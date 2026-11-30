-- Prove2me | solution 1 for PositivityTheory.Xgn.TestLift.onto_of_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:00:50.870149+00:00
-- url     : https://prove2.me/submissions/46f9635b-5244-4c4d-bb0f-2b602d3ef1b2

import Mathlib
import Definitions.hex_5e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FromNAdd
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_4c.hex_0d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharacterDataBaseChange
import Definitions.hex_06.hex_9f.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TestLiftExists
import Theorems.hex_67.hex_ac.Thm_PositivityTheory_Xgn_TestLift_std_smul
import Theorems.hex_f9.hex_a0.Thm_PositivityTheory_Xgn_TestLift_exists_basis
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_2a.hex_22.Thm_PositivityTheory_Xgn_A_graph_restrict_bc_smul_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestLift
open PositivityTheory.Xgn.A_graph_restrict_bc GlobalTheory.CompanionTheory.Ar.Num.FamEx.TestPt
variable {o C : Type} [CommRing o] [Field C] [Algebra o C] {RC : Subalgebra o C}
  {v : Valuation C NNReal}
namespace PositivityTheory.Xgn.TestLift
theorem _root_.solution (hv : ∀ c, c ∈ RC ↔ v c ≤ 1) {w : C} (hw : v w < 1) {s n : ℕ}
    {om : AddSubgroup (Fin s → C)} (hom : LocFree RC s om) (q : (Fin n → C) →ₗ[C] (Fin s → C))
    (h : ∀ z ∈ om, ∃ b ∈ stdLat RC (Fin n), ∃ z' ∈ om, z = q b + w • z') :
    ∀ z ∈ om, ∃ b ∈ stdLat RC (Fin n), q b = z := by
  obtain ⟨g, hg⟩ := exists_basis hv hom
  let N : Submodule RC (Fin s → C) :=
    { toAddSubmonoid := om.toAddSubmonoid
      smul_mem' := fun c x hx => hom.1 c c.2 x hx }
  let N' : Submodule RC (Fin s → C) :=
    { toAddSubmonoid := ((stdLat RC (Fin n)).map q.toAddMonoidHom).toAddSubmonoid
      smul_mem' := by
        rintro c _ ⟨x, hx, rfl⟩
        exact ⟨(c : C) • x, std_smul c.2 hx, map_smul q (c : C) x⟩ }
  have hN : N = Submodule.span RC (Set.range g) := by
    apply le_antisymm
    · intro x hx
      rw [← g.sum_repr x]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ (⟨_, (hg x).1 hx k⟩ : RC)
        (Submodule.subset_span ⟨k, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      refine (hg _).2 fun j => ?_
      rw [g.repr_self, Finsupp.single_apply]
      split_ifs
      · exact RC.one_mem
      · exact RC.zero_mem
  have hfg : N.FG := hN ▸ Submodule.fg_span (Set.finite_range _)
  let w₀ : RC := ⟨w, (hv _).2 hw.le⟩
  have hj : Ideal.span {w₀} ≤ Ideal.jacobson ⊥ := by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_jacobson_bot]
    intro y
    have h1 : v (w * y) < 1 := by
      rw [map_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left zero_le hw ((hv _).1 y.2)
    have h2 : v (w * y + 1) = 1 := by rw [add_comm]; exact v.map_one_add_of_lt h1
    have h3 : w * y + 1 ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h2
      exact zero_ne_one h2
    refine IsUnit.of_mul_eq_one (⟨(w * y + 1)⁻¹, (hv _).2 (by simp [h2])⟩ : RC) (Subtype.ext ?_)
    exact mul_inv_cancel₀ h3
  have hle : N ≤ N' := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot hfg hj fun z hz => ?_
    obtain ⟨b, hb, z', hz', rfl⟩ := h z hz
    exact Submodule.add_mem_sup ⟨b, hb, rfl⟩
      (Submodule.smul_mem_smul (Ideal.mem_span_singleton_self w₀) hz')
  intro z hz
  exact hle hz
end PositivityTheory.Xgn.TestLift
