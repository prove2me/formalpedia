-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieFibre.form_conj_of_pure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T11:13:10.725628+00:00
-- url     : https://prove2.me/submissions/cfecfc30-c1f4-4171-ab42-15dc326cfbe3

import Mathlib
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_33.hex_ea.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_ClopenCondOnto
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_f2.hex_e2.Def_Development_AbelianVarietyTheory_PublishedTheorems_SemiabelianTori_GeometricallyConnectedSplitTorusAff
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_3a.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinear
import Definitions.hex_fa.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteProjectiveStatement
import Definitions.hex_db.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelIsBaseChangeStatement
import Definitions.hex_6f.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieMetricHermitianBundle
import Theorems.hex_6a.hex_f3.Thm_GlobalTheory_CompanionTheory_Ar_LieFibre_core_add_right
import Theorems.hex_60.hex_f6.Thm_GlobalTheory_CompanionTheory_Ar_LieFibre_core_smul_right
import Theorems.hex_1c.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_LieFibre_core_zero_left
import Theorems.hex_e7.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_LieFibre_core_zero_right
import Theorems.hex_4e.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_add
import Theorems.hex_05.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_add
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_22.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_conjMap_smul_962c21f8b3dc
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieFibre
open GroundTheory.Heights₂.Heights NumberField.ComplexEmbedding
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {K : Type} {J : K → Type} {y : (Σ k, J k) → Ω} {ξ : Sp Ω ⟶ X}
  {G : Over X} [GrpObj G] [IsCommMonObj G] [Smooth G.hom] {Li : Type} [AddCommGroup Li] [Module Ω Li]
  {M : LieModel G ξ Li} {L : Type} [Field L] [NumberField L] {z : Sp (𝓞 L) ⟶ X}
  {E : Type} [AddCommGroup E] [Module (𝓞 L) E]
namespace GlobalTheory.CompanionTheory.Ar.LieFibre
theorem _root_.solution (core : ∀ σ : L →+* ℂ, InnerProductSpace.Core ℂ (Fibre σ E))
    (h : ∀ (σ : L →+* ℂ) (e f : E),
      (core (NumberField.ComplexEmbedding.conjugate σ)).inner
        ((1 : ComplexAt (NumberField.ComplexEmbedding.conjugate σ)) ⊗ₜ[𝓞 L] e)
        ((1 : ComplexAt (NumberField.ComplexEmbedding.conjugate σ)) ⊗ₜ[𝓞 L] f) =
      starRingEnd ℂ ((core σ).inner ((1 : ComplexAt σ) ⊗ₜ[𝓞 L] e) ((1 : ComplexAt σ) ⊗ₜ[𝓞 L] f)))
    (σ : L →+* ℂ) (x y : Fibre σ E) :
    (core (NumberField.ComplexEmbedding.conjugate σ)).inner (conjMap σ E x) (conjMap σ E y) =
      starRingEnd ℂ ((core σ).inner x y) := by
  have h1 : ∀ e : E, conjMap σ E ((1 : ComplexAt σ) ⊗ₜ[𝓞 L] e) =
      (1 : ComplexAt (NumberField.ComplexEmbedding.conjugate σ)) ⊗ₜ[𝓞 L] e := fun e => by
    rw [conjMap_tmul, map_one]
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero, core_zero_left]
  | add x x' hx hx' => simp only [map_add, (core _).add_left, hx, hx']
  | tmul a e =>
    induction y using TensorProduct.induction_on with
    | zero => simp only [map_zero, core_zero_right]
    | add y y' hy hy' => simp only [map_add, core_add_right, hy, hy']
    | tmul b f =>
      rw [pure_smul σ a e, pure_smul σ b f, conjMap_smul, conjMap_smul, h1, h1, (core _).smul_left, core_smul_right,
        (core _).smul_left, core_smul_right, h]
      simp only [map_mul, Complex.conj_conj]
end GlobalTheory.CompanionTheory.Ar.LieFibre
