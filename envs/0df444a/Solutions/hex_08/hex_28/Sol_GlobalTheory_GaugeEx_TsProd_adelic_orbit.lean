-- Prove2me | solution 1 for GlobalTheory.GaugeEx.TsProd.adelic_orbit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:05:16.65029+00:00
-- url     : https://prove2.me/submissions/12c4f082-2c96-4590-8951-43500a976e70

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_af.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemenStatement
import Definitions.hex_8d.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponentsStatement
import Definitions.hex_18.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralPointsFinitePlaceTensorPropertiesStatement
import Definitions.hex_ad.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNiceLocalFieldProductRingInfiniteAdelesComplet
import Definitions.hex_a3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductMeasureBasicPropertiesStatement
import Definitions.hex_ee.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianQuadraticUnitaryLocalComponents
import Definitions.hex_16.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableSetOrbitExistsMeasurableSectionStatement
import Definitions.hex_f2.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwoStepPairMeasureFiniteOnCompactsStatement
import Definitions.hex_2e.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WittTheoremAdelicOneVectorStatement
import Definitions.hex_cd.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralWittTheoremAlmostAllPlacesStatement
import Definitions.hex_d4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProductFormulaChangeSetsOutsideFiniteSetStatement
import Definitions.hex_98.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductTailSplitFiniteFactorsStatement
import Definitions.hex_36.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TailProdMulOfLatticeMassMulStatement
import Definitions.hex_1a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LintegralOrthogonalComplementPairIndepGroupElemeStatement
import Definitions.hex_31.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EventuallyIntegralOrthogonalComplementPairStatement
import Definitions.hex_3d.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianQuadraticFormOrbitRationalVectorEqStatement
import Definitions.hex_37.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalComponentsAdelicUnitaryElementStatement
import Definitions.hex_5f.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousUnitaryTwoStepVectorAndTranslatePairStatement
import Definitions.hex_58.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicTwoStepMeasureIsRestrictedProductLocal
import Theorems.hex_46.hex_4c.Thm_GlobalTheory_GaugeEx_TsProd_exists_sec
import Theorems.hex_75.hex_cf.Thm_GlobalTheory_GaugeEx_q_and_unitary_local_components
import Theorems.hex_ff.hex_f0.Thm_GlobalTheory_T_hermitian_quadratic_form_orbit_rational_vector_eq
import Theorems.hex_c1.hex_98.Thm_GlobalTheory_T_restrictedProductMeasure_basic_properties
import Theorems.hex_d8.hex_9e.Thm_GlobalTheory_T_witt_theorem_adelic_one_vector


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal
open GlobalTheory GlobalTheory.GaugeEx GlobalTheory.GaugeEx.TsProd
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin (M + 1)) (Fin (M + 1)) E} {x : Fin 1 → Fin (M + 1) → E}
  {a : F} {B : Matrix (Fin (M + 1)) (Fin M) E} {J' : Matrix (Fin M) (Fin M) E}
variable {d : ℕ} (b : Module.Basis (Fin d) F E)
namespace GlobalTheory.GaugeEx.TsProd
theorem _root_.solution (hCM : IsCMExt F E σ) (hS : StepData σ J x a B J')
    {ν : Measure (Fin 1 → Fin (M + 1) → AF F ⊗[F] E)}
    {mi : Measure (Fin 1 → Fin (M + 1) → Ainf F ⊗[F] E)}
    {mv : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fin 1 → Fin (M + 1) → Fv F v ⊗[F] E)}
    (h : IsProd b ν mi mv) (hi : OnOrbit (Ainf F) σ J x mi) (hv : ∀ v, OnOrbit (Fv F v) σ J x (mv v)) :
    ∀ᵐ y ∂ν, ∃ g : HA (AF F) σ J, g • ratTup (F := F) (AF F) x = y := by
  have h1 := (GlobalTheory.T.restrictedProductMeasure_basic_properties F E d b 1 (M + 1) ν mi mv h).2.2.2
    {y | ∃ g : HA (Ainf F) σ J, g • ratTup (F := F) (Ainf F) x = y}
    (fun v => {y | ∃ g : HA (Fv F v) σ J, g • ratTup (F := F) (Fv F v) x = y})
    (exists_sec (σ := σ) (J := J) (B := B) (Ainf F) x).1
    (fun v => (exists_sec (σ := σ) (J := J) (B := B) (Fv F v) x).1) hi hv
  have h2 : ∀ᵐ y ∂ν, projInf y ∈ {y | ∃ g : HA (Ainf F) σ J, g • ratTup (F := F) (Ainf F) x = y} ∧
      ∀ v, projV v (projFin y) ∈ {y | ∃ g : HA (Fv F v) σ J, g • ratTup (F := F) (Fv F v) x = y} := h1
  filter_upwards [h2] with y ⟨⟨gi, hgi⟩, hy⟩
  refine GlobalTheory.T.witt_theorem_adelic_one_vector F E σ hCM (M + 1) J x a hS.1 hS.2.1 hS.2.2.1 y ?_
  refine ((q_and_unitary_local_components F E σ (M + 1) J).1 (y 0) a).2 ⟨?_, fun v => ?_⟩
  · have := GlobalTheory.T.hermitian_quadratic_form_orbit_rational_vector_eq F E σ hCM _ _ J x a hS.2.2.1 gi
    rw [hgi] at this
    exact this
  · obtain ⟨g, hg⟩ := hy v
    have := GlobalTheory.T.hermitian_quadratic_form_orbit_rational_vector_eq F E σ hCM _ _ J x a hS.2.2.1 g
    rw [hg] at this
    exact this
end GlobalTheory.GaugeEx.TsProd
