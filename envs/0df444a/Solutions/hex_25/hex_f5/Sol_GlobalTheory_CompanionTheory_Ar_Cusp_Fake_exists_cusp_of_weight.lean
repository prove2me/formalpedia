-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.Fake.exists_cusp_of_weight
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:15:34.267183+00:00
-- url     : https://prove2.me/submissions/5fc3807f-30fc-4f76-abc6-44e5b07aa8f4

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_69.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsCuspDataForTorusInvariant
import Theorems.hex_e2.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Fake_scaledCusp_Nz
import Theorems.hex_91.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_Fake_exists_iso_line
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.Fake
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.Fake
theorem _root_.solution [Nonempty Ψ] (D : ComponentData II Ψ K J Ω E) (U : ((Σ k, J k) → ℂ) → ℝ)
    (hU0 : ∀ z, 0 ≤ U z) (hU : ∀ z ∈ D.Xo, ∀ c : K → ℂ, (∀ k, c k ≠ 0) → U (torusSmul c z) = U z) :
    ∃ Cd : CuspData D ℤ (Fin 2 → ℤ), Cd.cuspWeight = U := by
  classical
  have hf : (0 : ℝ) < 2 * Fintype.card Ψ := by
    have : (0 : ℝ) < Fintype.card Ψ := by exact_mod_cast Fintype.card_pos
    linarith
  let C0 := scaledCusp D (fun _ => 0) (fun _ _ _ _ => rfl)
  let T : Set ℝ := {x | ∃ I : Submodule ℤ (Fin 2 → ℤ), I ≠ ⊥ ∧ IsSaturated I ∧ IsIsoSub sympForm I ∧
    x = -Real.log (C0.Nz 0 I)}
  have hTne : T.Nonempty := by
    obtain ⟨I, h1, h2, h3⟩ := exists_iso_line
    exact ⟨_, I, h1, h2, h3, rfl⟩
  have hTb : BddAbove T := by
    refine ⟨0, ?_⟩
    rintro x ⟨I, h1, -, h3, rfl⟩
    obtain ⟨c, hc, h⟩ := scaledCusp_Nz D h1 h3
    simp only [C0, h, Real.exp_zero, one_pow, _root_.one_mul]
    linarith [Real.log_nonneg hc]
  let l : ((Σ k, J k) → ℂ) → ℝ := fun z => (sSup T - U z) / (2 * Fintype.card Ψ)
  have hl : ∀ z ∈ D.Xo, ∀ c : K → ℂ, (∀ k, c k ≠ 0) → l (torusSmul c z) = l z :=
    fun z hz c hc => by simp only [l, hU z hz c hc]
  have hlog : ∀ z (I : Submodule ℤ (Fin 2 → ℤ)), I ≠ ⊥ → IsIsoSub sympForm I →
      -Real.log ((scaledCusp D l hl).Nz z I) = (U z - sSup T) + -Real.log (C0.Nz 0 I) := by
    intro z I h1 h3
    obtain ⟨c, hc, h⟩ := scaledCusp_Nz D h1 h3
    simp only [C0, h, Real.exp_zero, one_pow, _root_.one_mul]
    rw [Real.log_mul (by positivity) (by linarith), Real.log_pow, Real.log_exp]
    simp only [l]
    push_cast
    field_simp
    ring
  have hset : ∀ z, {x | ∃ I : Submodule ℤ (Fin 2 → ℤ), I ≠ ⊥ ∧ IsSaturated I ∧
      IsIsoSub (scaledCusp D l hl).form I ∧ x = -Real.log ((scaledCusp D l hl).Nz z I)} =
      (fun x => (U z - sSup T) + x) '' T := by
    intro z
    ext x
    constructor
    · rintro ⟨I, h1, h2, h3, rfl⟩
      exact ⟨_, ⟨I, h1, h2, h3, rfl⟩, (hlog z I h1 h3).symm⟩
    · rintro ⟨_, ⟨I, h1, h2, h3, rfl⟩, rfl⟩
      exact ⟨I, h1, h2, h3, (hlog z I h1 h3).symm⟩
  refine ⟨scaledCusp D l hl, funext fun z => ?_⟩
  have h := (OrderIso.addLeft (U z - sSup T)).map_csSup' hTne hTb
  have h' : sSup ((fun x => (U z - sSup T) + x) '' T) = U z := by
    refine h.symm.trans ?_
    simp
  rw [CuspData.cuspWeight, hset, h', max_eq_right (hU0 z)]
end GlobalTheory.CompanionTheory.Ar.Cusp.Fake
