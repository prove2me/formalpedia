-- Prove2me | Definitions.hex_c7.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ISupMulISupMono
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ISupMulISupMono
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T16:26:58.822435+00:00
-- url     : https://prove2.me/theorems/c7714fcf-5d67-514b-93fb-e6f71c447e0b
-- title:
--   ISup Mul ISup Mono
-- statement:
--   Definitions and structural lemmas for ISup Mul ISup Mono, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ISupMulISupMono.lean

import Mathlib
import Definitions.hex_01.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCovolOne
import Definitions.hex_4a.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulerProductLintegralLimitStatement
import Definitions.hex_88.hex_d0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_PureAdelicFunctionMeasurableStatement
import Definitions.hex_d6.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ISupFiniteProductTailLimit
import Definitions.hex_56.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_EulerProductMeasureZero
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep
namespace GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimFormula
section Places
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
open Classical in

def phi (σ : E →ₐ[F] E) {M d : ℕ} (J : Matrix (Fin M) (Fin M) E) (b : Module.Basis (Fin d) F E)
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    (Ψ : ∀ v : HeightOneSpectrum (𝓞 F), (Fin 1 → Fin (M + 2) → Fv F v ⊗[F] E) → ℝ≥0∞)
    (v : HeightOneSpectrum (𝓞 F)) : (Fin 1 → Fin (M + 2) → Fv F v ⊗[F] E) → ℝ≥0∞ :=
  if v ∈ S then Ψ v else (primV σ J b v).indicator fun _ => 1
def cut (σ : E →ₐ[F] E) {M d : ℕ} (J : Matrix (Fin M) (Fin M) E) (b : Module.Basis (Fin d) F E)
    (S T : Finset (HeightOneSpectrum (𝓞 F))) : Set (Fin 1 → Fin (M + 2) → AF F ⊗[F] E) :=
  {y | (∀ v, v ∉ T → projV v (projFin y) ∈ latV b v) ∧
    ∀ v, v ∈ T → v ∉ S → projV v (projFin y) ∈ primV σ J b v}
end Places
section Finite
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end Finite
end GlobalTheory.CompanionTheory.WeilSiegel.HypStep.PrimFormula


