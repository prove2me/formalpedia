-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Rep.exists_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:00:26.911973+00:00
-- url     : https://prove2.me/submissions/4c1d1434-dc4d-43cd-b3fc-529b30477026

import Mathlib
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_9a.hex_39.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsFlatAnIffIsConstMul
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f0.hex_20.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Geometry__GagaSections_c8ce35651d051f04
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_d3.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeEqSpanOfIsFrameAt
import Definitions.hex_c0.hex_05.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundOfFlag
import Definitions.hex_ed.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenLatticeVectorBundleStatement
import Definitions.hex_0b.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsValFam
import Definitions.hex_a0.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCombMatrixMulStatement
import Definitions.hex_4e.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCombIdentityMatrixStatement
import Definitions.hex_a5.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenvectorLinearCombinationStatement
import Definitions.hex_9d.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsCombFieldExtensionStatement
import Definitions.hex_7c.hex_3d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EigenFrameFieldExtensionStatement
import Definitions.hex_66.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemSpanOfIotaMultiProportionalStatement
import Definitions.hex_ac.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IotaMultiChangeOfBasisDetStatement
import Definitions.hex_bd.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IotaMultiNeZeroOfLinIndepStatement
import Definitions.hex_e0.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentSpecializationTangentCombStatement
import Definitions.hex_a3.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentSpecializationFieldExtStatement
import Definitions.hex_0f.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentPointCmEigenFrameStatement
import Definitions.hex_f6.hex_79.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WedgeEigenLineGenerator
import Theorems.hex_36.hex_2a.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_wedge_ne_zero
import Theorems.hex_a5.hex_0e.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_exists_valFam
import Theorems.hex_bf.hex_26.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_val_mul
import Theorems.hex_40.hex_31.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_spec_pt
import Theorems.hex_1d.hex_17.Thm_GlobalTheory_CompanionTheory_Ar_Flat_Rep_pt_mem_genFib
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_1e.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ZUnit_inv
import Theorems.hex_6d.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_Lat_wedge_eq_span_of_isFrameAt
import Theorems.hex_8a.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_LieTangent_valAt_unique
import Theorems.hex_30.hex_10.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_Pick_exists_valAt
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul
import Theorems.hex_8c.hex_ae.Thm_GlobalTheory_T_eigen_lattice_vector_bundle
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl GlobalTheory.CompanionTheory.Ar.Flat Filter Topology Metric
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Rep
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
variable {Y : Model Xo c β} {U : Set (Xo.XF c)}
variable (Z : CptOver Y U) (τ : E →+* ℂ) (a : ⋀[Z.Ω]^D.p Z.V) (b : ⋀[Z.Ω]^D.q Z.V)
namespace GlobalTheory.CompanionTheory.Ar.Flat.Rep
theorem _root_.solution
    (hβ : Function.Injective β ∧ IsNoetherianRing O ∧ ∀ x : c.F, ∃ a b : O, β b ≠ 0 ∧ x * β b = β a)
    (hτ : τ (H.rt : E) = H.rt0)
    (hg : IsLineGenOn (Z.eig τ) (Z.eig (ComplexEmbedding.conjugate τ)) D.p D.q a b Z.genFib)
    {F : Type} [Field F] (βF : c.F →+* F) (y : Sp F ⟶ Xo.XF c)
    (hy : y ≫ pullback.snd _ _ = spMap βF) (hU : Set.range y ⊆ U) :
    ∃ (h : genPt (Z.ξ₀ ≫ Y.j) ⤳ centre (y ≫ Y.j)) (c₁ : Fin D.p → Z.V) (c₂ : Fin D.q → Z.V) (α₀ κ₀ : Z.Ω)
      (v₀ : Vecs y D.p) (w₀ : Vecs y D.q) (r₀ : F),
      (Z.eig τ).IsFrameAt c₁ ⟨_, h⟩ ∧ (Z.eig (ComplexEmbedding.conjugate τ)).IsFrameAt c₂ ⟨_, h⟩ ∧
      a = α₀ • exteriorPower.ιMulti Z.Ω D.p c₁ ∧ b = κ₀ • exteriorPower.ιMulti Z.Ω D.q c₂ ∧
      IsValFam Z y c₁ v₀ ∧ IsValFam Z y c₂ w₀ ∧ IsFramed U τ βF y v₀ w₀ ∧
      ValAt (Z.ξ₀ ≫ Y.j) (y ≫ Y.j) (α₀ / κ₀) r₀ ∧ r₀ ≠ 0 := by
  have h := spec_pt Z hU
  have hx := pt_mem_genFib Z y h
  obtain ⟨hvb₁, hvb₂, -, -⟩ := GlobalTheory.T.eigen_lattice_vector_bundle E H D l Xo c O β Y U Z τ hβ hτ
  obtain ⟨W₁, hW₁, c₁, -, hc₁⟩ := hvb₁ _ hx
  obtain ⟨W₂, hW₂, c₂, -, hc₂⟩ := hvb₂ _ hx
  have f₁ := hc₁ _ hx hW₁
  have f₂ := hc₂ _ hx hW₂
  obtain ⟨-, -, hco⟩ := hg
  obtain ⟨α', β', hα', -, hA, hB, e⟩ := hco _ hx
  rw [_root_.one_mul] at e
  subst e
  rw [Lat.wedge_eq_span_of_isFrameAt _ _ _ _ _ _ _ _ f₁] at hA
  rw [Lat.wedge_eq_span_of_isFrameAt _ _ _ _ _ _ _ _ f₂] at hB
  obtain ⟨u, hu, e₁⟩ := ZUnit.exists_of_span_eq (wedge_ne_zero f₁.1) hA
  obtain ⟨u', hu', e₂⟩ := ZUnit.exists_of_span_eq (wedge_ne_zero f₂.1) hB
  have hu0 := hu.1
  have hu0' := hu'.1
  obtain ⟨v₀, hv₀, hf₁⟩ := exists_valFam Z τ hβ hτ βF y hy hU h τ c₁ f₁
  obtain ⟨w₀, hw₀, hf₂⟩ := exists_valFam Z τ hβ hτ βF y hy hU h (ComplexEmbedding.conjugate τ) c₂ f₂
  have hq : (u * α')⁻¹ / (u' * α')⁻¹ = u' * u⁻¹ := by field_simp
  have hun : unitAt (Z.ξ₀ ≫ Y.j) ⟨_, h⟩ (u' * u⁻¹) := ZUnit.mul hu' (ZUnit.inv hu)
  obtain ⟨r₀, hr₀⟩ := RootHt.Pick.exists_valAt hun.2.1
  obtain ⟨r₁, hr₁⟩ := RootHt.Pick.exists_valAt hun.2.2
  have hne : r₀ ≠ 0 := by
    intro h0
    have h1 : ValAt (Z.ξ₀ ≫ Y.j) (y ≫ Y.j) (1 : Z.Ω) (r₀ * r₁) := by
      have := val_mul hr₀ hr₁
      rwa [mul_inv_cancel₀ hun.1] at this
    have h2 : ValAt (Z.ξ₀ ≫ Y.j) (y ≫ Y.j) (1 : Z.Ω) (1 : F) := ⟨h, 1, map_one _, map_one (RootHt.Pick.valMap _)⟩
    have := LieTangent.valAt_unique Z.gen h1 h2
    rw [h0, MulZeroClass.zero_mul] at this
    exact zero_ne_one this
  refine ⟨h, c₁, c₂, (u * α')⁻¹, (u' * α')⁻¹, v₀, w₀, r₀, f₁, f₂, ?_, ?_, hv₀, hw₀, ⟨hy, hU, hf₁, hf₂⟩, ?_, hne⟩
  · rw [e₁, smul_smul, smul_smul, show (u * α')⁻¹ * (u : Z.Ω) * α' = 1 by field_simp, one_smul]
  · rw [e₂, smul_smul, smul_smul, show (u' * α')⁻¹ * (u' : Z.Ω) * α' = 1 by field_simp, one_smul]
  · rw [hq]
    exact hr₀
end GlobalTheory.CompanionTheory.Ar.Flat.Rep
