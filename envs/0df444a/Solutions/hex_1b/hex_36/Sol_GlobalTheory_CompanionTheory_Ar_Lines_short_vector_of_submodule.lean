-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Lines.short_vector_of_submodule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:23:40.986132+00:00
-- url     : https://prove2.me/submissions/cc3f8e5f-f7e4-466e-b7dc-b6e3f77ded8c

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_ef.hex_a6.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PLineDegreeBundle
import Definitions.hex_1a.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_BaseChangeIndex
import Definitions.hex_9f.hex_eb.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_GramMat
import Definitions.hex_7b.hex_31.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealNormPrincipalInExtensionStatement
import Definitions.hex_88.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_IdealLineLatticeIndexStatement
import Definitions.hex_1f.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_GramMatrixPosDefConjugateStatement
import Definitions.hex_0d.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LinearIndependentCoordinatesDenominatorStatement
import Definitions.hex_82.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_HermitianLatticeDegreeEqBundleDegreeStatement
import Definitions.hex_71.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_SpanBaseChangeCoordinatesStatement
import Definitions.hex_e0.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_ShortVectorOfSubmodule
import Theorems.hex_dc.hex_13.Thm_GlobalTheory_CompanionTheory_Ar_Lines_lattice_line
import Theorems.hex_d6.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_HodgeForm_conj
import Theorems.hex_24.hex_6b.Thm_GlobalTheory_CompanionTheory_Ar_HodgeIP_conj
import Theorems.hex_c8.hex_01.Thm_GlobalTheory_CompanionTheory_Ar_PB_Inputs_degree
import Theorems.hex_02.hex_7b.Thm_GlobalTheory_T_baseChange_inner_self_eq_gramMat_form
import Theorems.hex_10.hex_c9.Thm_GlobalTheory_T_gram_matrix_pos_def_conjugate
import Theorems.hex_9d.hex_ee.Thm_GlobalTheory_T_hermitian_lattice_degree_eq_bundle_degree
import Theorems.hex_57.hex_8b.Thm_GlobalTheory_T_linear_independent_coordinates_denominator
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_20.hex_51.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_LineDegreeBundle_quad_pos_4b2ebda8dd85
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Lines
noncomputable section
open scoped ComplexOrder nonZeroDivisors
open Matrix
namespace GlobalTheory.CompanionTheory.Ar.Lines
theorem _root_.solution : LineOfLargeDegree.Statement → ∀ (L : Type) [Field L] [NumberField L] (B : HermitianBundle.{0} L) (F : Submodule (𝓞 L) B.carrier), F ≠ ⊥ → ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (x : (B.baseChange L').carrier), x ≠ 0 ∧ B.slope F - 1 / 2 * Real.log (Module.finrank (𝓞 L) B.carrier) - 1 ≤ -mean L' (fun σ => Real.log (Real.sqrt (((B.baseChange L').metric.form σ).inner ((1 : ComplexAt σ) ⊗ₜ[𝓞 L'] x) ((1 : ComplexAt σ) ⊗ₜ[𝓞 L'] x) : ℂ).re)) := by
  intro hS L _ _ B F hF
  classical
  haveI : Module.IsTorsionFree (𝓞 L) B.carrier := inferInstance
  haveI : Module.IsTorsionFree (𝓞 L) F :=
    Function.Injective.moduleIsTorsionFree F.subtype Subtype.val_injective (fun _ _ => rfl)
  haveI : Module.Finite (𝓞 L) F := inferInstance
  set i : ℕ := B.rank F with hi
  set f : Fin i → F := (HermitianBundle.exists_linearIndependent_rank B F).choose with hfdef
  have hf : LinearIndependent (𝓞 L) f := (HermitianBundle.exists_linearIndependent_rank B F).choose_spec
  have hf' : LinearIndependent (𝓞 L) (fun j => (f j : B.carrier)) := hf.map' F.subtype (Submodule.ker_subtype F)
  obtain ⟨c, hcinj, hcf, hcD⟩ := GlobalTheory.T.linear_independent_coordinates_denominator L F i f hf rfl
  obtain ⟨hpos, hconj⟩ := GlobalTheory.T.gram_matrix_pos_def_conjugate L B i _ hf'
  have hspan : Submodule.span L ((LinearMap.range c : Submodule (𝓞 L) (Fin i → L)) : Set (Fin i → L)) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun L (Fin i)).span_eq]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨j, rfl⟩
    refine Submodule.subset_span ⟨f j, ?_⟩
    rw [hcf j]
    funext k
    simp [Pi.single_apply, Pi.basisFun_apply]
  let Fl : HermLattice L i :=
    { lattice := LinearMap.range c
      fg := by
        have : (⊤ : Submodule (𝓞 L) F).FG := Module.Finite.fg_top
        rw [LinearMap.range_eq_map]
        exact this.map c
      span_eq := hspan
      metric := fun σ => gramMat B σ (fun j => (f j : B.carrier))
      posDef := hpos
      conj := hconj }
  have hdeg : Fl.degree = B.degreeWith F f := GlobalTheory.T.hermitian_lattice_degree_eq_bundle_degree L B F i f c Fl hf rfl hcinj hcf rfl (fun _ => rfl)
  have hslope : Fl.slope = B.slope F := by
    rw [HermLattice.slope, normalise, hdeg]
    rfl
  have hne : ∃ x : F, x ≠ 0 := by
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff F).mp hF
    exact ⟨⟨x, hx⟩, fun h => hx0 (congrArg Subtype.val h)⟩
  have hi1 : 1 ≤ i := by
    obtain ⟨x, hx⟩ := hne
    have h1 : LinearIndependent (𝓞 L) (fun _ : Fin 1 => x) := by
      rw [linearIndependent_unique_iff]
      exact fun h => hx h
    have h2 := h1.fintype_card_le_finrank
    rw [Fintype.card_fin] at h2
    exact h2
  have hile : i ≤ Module.finrank (𝓞 L) B.carrier := Submodule.finrank_le F
  obtain ⟨K', _, _, _, v, hv, hle⟩ := hS L i hi1 Fl 1 one_pos
  obtain ⟨K'', _, _, _, x, hx0, hxM, hlin⟩ := lattice_line L i Fl K' v hv
  obtain ⟨X, hX⟩ := GlobalTheory.T.baseChange_inner_self_eq_gramMat_form L B F i f c hcD K'' x hxM
  refine ⟨K'', inferInstance, inferInstance, inferInstance, X, ?_, ?_⟩
  · rintro rfl
    obtain ⟨τ⟩ : Nonempty (K'' →+* ℂ) := inferInstance
    have h := hX τ
    have hne' : (fun j => τ (x j)) ≠ 0 := by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hx0
      intro h
      exact hj ((map_eq_zero _).mp (congrFun h j))
    have hq := (GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.LineDegreeBundle.quad_pos (Fl.posDef (τ.comp (algebraMap L K''))) hne').2
    change 0 < (star (fun j => τ (x j)) ⬝ᵥ (gramMat B (τ.comp (algebraMap L K'')) (fun j => (f j : B.carrier)) *ᵥ fun j => τ (x j))).re at hq
    rw [← h, TensorProduct.tmul_zero] at hq
    have h0 := ((B.baseChange K'').metric.form τ).add_left 0 0 0
    simp only [add_zero] at h0
    have h00 : ((B.baseChange K'').metric.form τ).inner 0 0 = 0 := by simpa using h0
    rw [h00] at hq
    simp at hq
  · have hlog : Real.log i ≤ Real.log (Module.finrank (𝓞 L) B.carrier) :=
      Real.log_le_log (by exact_mod_cast hi1) (by exact_mod_cast hile)
    have hmean : (fun σ : K'' →+* ℂ => Real.log (Real.sqrt (((B.baseChange K'').metric.form σ).inner ((1 : ComplexAt σ) ⊗ₜ[𝓞 K''] X) ((1 : ComplexAt σ) ⊗ₜ[𝓞 K''] X) : ℂ).re)) =
        (fun τ => Real.log (Real.sqrt
        (star (fun j => τ (x j)) ⬝ᵥ (Fl.metric (τ.comp (algebraMap L K'')) *ᵥ fun j => τ (x j))).re)) := by
      funext τ
      rw [hX τ]
    rw [hmean]
    rw [hslope] at hle
    linarith
end GlobalTheory.CompanionTheory.Ar.Lines
