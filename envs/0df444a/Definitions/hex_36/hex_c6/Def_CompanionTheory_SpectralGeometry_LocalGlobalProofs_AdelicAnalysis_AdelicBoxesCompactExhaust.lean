-- Prove2me | Definitions.hex_36.hex_c6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicBoxesCompactExhaust
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicBoxesCompactExhaust
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T14:56:13.388267+00:00
-- url     : https://prove2.me/theorems/36c61134-5422-5e1d-a778-8114d9ace5e3
-- title:
--   Adelic Boxes Compact Exhaust
-- statement:
--   Definitions and structural lemmas for Adelic Boxes Compact Exhaust, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/AdelicBoxesCompactExhaust.lean

import Mathlib
import Definitions.hex_3a.hex_c5.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_HypJ
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_af.hex_09.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleLocalGlobalProperties
import Definitions.hex_ef.hex_df.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ContDiffOnChartGlobalWhittakerCoefficient
import Definitions.hex_fe.hex_56.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TotallyRealContinuousEmbeddingInfiniteAdeles
import Theorems.hex_5c.hex_40.Thm_GlobalTheory_LocalDensityCompare_topRing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
namespace GlobalTheory.CompanionTheory.SW.BoxF
section Alg
variable {F E : Type} [Field F] [Field E] [Algebra F E]
end Alg
section Top
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
theorem topRing : IsTopologicalRing (R ⊗[F] E) := by
  haveI : IsModuleTopology R (R ⊗[F] E) := ⟨rfl⟩
  exact IsModuleTopology.isTopologicalRing R _
def coordH {d : ℕ} (b : Module.Basis (Fin d) F E) : R ⊗[F] E ≃ₜ (Fin d → R) := by
  haveI : IsModuleTopology R (R ⊗[F] E) := ⟨rfl⟩
  haveI : IsTopologicalRing (R ⊗[F] E) := topRing R
  exact
  { (Algebra.TensorProduct.basis R b).equivFun.toEquiv with
    continuous_toFun := IsModuleTopology.continuous_of_linearMap
      (Algebra.TensorProduct.basis R b).equivFun.toLinearMap
    continuous_invFun := IsModuleTopology.continuous_of_linearMap
      (Algebra.TensorProduct.basis R b).equivFun.symm.toLinearMap }
end Top
section Inf
variable {F : Type} [Field F] [NumberField F]
end Inf
section Den
variable {F : Type} [Field F] [NumberField F]
def intS (N : ℕ) : Set (Af F) :=
  {y | ∀ v, (N : Fv F v) * evalV F v y ∈ v.adicCompletionIntegers F}
end Den
section Main
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] [FiniteDimensional F E]
  {d : ℕ} (b : Module.Basis (Fin d) F E) {n M : ℕ}
def intT (N : ℕ) : Set (Fin n → Fin M → AF F ⊗[F] E) :=
  {X | ∀ a i k, sndA F ((Algebra.TensorProduct.basis (AF F) b).repr (X a i) k) ∈ intS (F := F) N}
end Main
section Scale
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
  {d : ℕ} (b : Module.Basis (Fin d) F E) {n M : ℕ}
end Scale
end GlobalTheory.CompanionTheory.SW.BoxF


