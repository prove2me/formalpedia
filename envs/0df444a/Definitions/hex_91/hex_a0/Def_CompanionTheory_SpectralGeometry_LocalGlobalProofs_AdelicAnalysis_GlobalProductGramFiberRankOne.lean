-- Prove2me | Definitions.hex_91.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GlobalProductGramFiberRankOne
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GlobalProductGramFiberRankOne
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T23:22:55.35113+00:00
-- url     : https://prove2.me/theorems/91a0b14d-4d8f-5304-acd0-3e11d3380a66
-- title:
--   Global Product Gram Fiber Rank One
-- statement:
--   Definitions and structural lemmas for Global Product Gram Fiber Rank One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/AdelicAnalysis/GlobalProductGramFiberRankOne.lean

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_54.hex_fa.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleHaarPiRestrictedProductStatement
import Definitions.hex_a8.hex_df.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleHaarEqProductLocalMeasuresStatement
import Definitions.hex_24.hex_ff.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalGramFiberRankOneSetFormulaStatement
import Definitions.hex_d6.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjectionsStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_d6.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountableStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_06.hex_20.Thm_GlobalTheory_T_adeles_locally_compact_second_countable
import Theorems.hex_64.hex_f0.Thm_GlobalTheory_T_completion_is_local_ring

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
namespace GlobalTheory.CompanionTheory.SW.EulerDens
section Real
end Real
section Box
variable (F : Type) [Field F] [NumberField F]
end Box
section Alg
variable {F E : Type} [Field F] [Field E] [Algebra F E]
variable {R R' : Type} [CommRing R] [Algebra F R] [CommRing R'] [Algebra F R']
def qF (R : Type) [CommRing R] [Algebra F R] (σ : E →ₐ[F] E) {M : ℕ}
    (J : Matrix (Fin M) (Fin M) E) (X : Fin 1 → Fin M → R ⊗[F] E) : R :=
  algebraMap F R (1 / 2) * Algebra.trace R (R ⊗[F] E) (gramR R σ J X 0 0)
end Alg
section Places
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
def sA {d M : ℕ} (b : Module.Basis (Fin d) F E) (v : HeightOneSpectrum (𝓞 F)) (a : ℕ) :
    Set (Fin 1 → Fin M → Fv F v ⊗[F] E) :=
  {X | (fun p i => (a : Fv F v ⊗[F] E) * X p i) ∈ latV b v}
end Places
section Main
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local instance instLCv (v : HeightOneSpectrum (𝓞 F)) : LocallyCompactSpace (Fv F v) := by
  have h := GlobalTheory.T.completion_is_local_ring F v
  unfold IsLocR at h
  exact h.2.1
local instance instSCv (v : HeightOneSpectrum (𝓞 F)) : SecondCountableTopology (Fv F v) := by
  have h := GlobalTheory.T.completion_is_local_ring F v
  unfold IsLocR at h
  exact h.2.2.1
local instance instBorv (v : HeightOneSpectrum (𝓞 F)) : BorelSpace (Fv F v) := ⟨rfl⟩
local instance instBorf : BorelSpace (Af F) := ⟨rfl⟩
local instance instLCf : LocallyCompactSpace (Af F) := (GlobalTheory.T.adeles_locally_compact_second_countable F).2.1
local instance instSCf : SecondCountableTopology (Af F) := (GlobalTheory.T.adeles_locally_compact_second_countable F).2.2.1
def box (S : Finset (HeightOneSpectrum (𝓞 F))) (V : ∀ v : HeightOneSpectrum (𝓞 F), Set (Fv F v)) :
    Set (Af F) :=
  {y | (∀ v ∈ S, y v ∈ V v) ∧ ∀ v, v ∉ S → y v ∈ v.adicCompletionIntegers F}
end Main
end GlobalTheory.CompanionTheory.SW.EulerDens


