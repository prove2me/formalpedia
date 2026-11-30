-- Prove2me | Definitions.hex_d7.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductMeasureBasicProperties
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductMeasureBasicProperties
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T00:44:27.48805+00:00
-- url     : https://prove2.me/theorems/d75325c2-12cf-5ab7-b69b-442686a584e0
-- title:
--   Restricted Product Measure Basic Properties
-- statement:
--   Definitions and structural lemmas for Restricted Product Measure Basic Properties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RestrictedProductMeasureBasicProperties.lean

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_0f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponents
import Definitions.hex_5b.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductIntegralPureTensorEqProdStatement
import Definitions.hex_ad.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicTupleMeasureExtOfPureTensorIntegralsStatement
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
namespace GlobalTheory.GaugeEx.ProdBasic
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {d : ℕ} (b : Module.Basis (Fin d) F E) {n M : ℕ}
def box (S : Finset (HeightOneSpectrum (𝓞 F))) : Set (Fin n → Fin M → AF F ⊗[F] E) :=
  {X | ∀ v ∉ S, projV v (projFin X) ∈ latV b v}
variable {b} {ν : Measure (Fin n → Fin M → AF F ⊗[F] E)}
  {mi : Measure (Fin n → Fin M → Ainf F ⊗[F] E)}
  {mv : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fin n → Fin M → Fv F v ⊗[F] E)}
end GlobalTheory.GaugeEx.ProdBasic


