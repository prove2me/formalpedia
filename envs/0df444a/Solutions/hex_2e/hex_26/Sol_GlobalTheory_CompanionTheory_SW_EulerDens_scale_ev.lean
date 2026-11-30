-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.EulerDens.scale_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:08:28.738637+00:00
-- url     : https://prove2.me/submissions/225f4331-7684-4b56-917b-a1407b2179aa

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_54.hex_fa.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleHaarPiRestrictedProductStatement
import Definitions.hex_a8.hex_df.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleHaarEqProductLocalMeasuresStatement
import Definitions.hex_24.hex_ff.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalGramFiberRankOneSetFormulaStatement
import Definitions.hex_d6.hex_49.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicTupleProjectionsStatement
import Definitions.hex_06.hex_03.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRingStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_d6.hex_54.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelesLocallyCompactSecondCountableStatement
import Definitions.hex_91.hex_a0.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GlobalProductGramFiberRankOne
import Theorems.hex_f2.hex_bf.Thm_GlobalTheory_CompanionTheory_SW_EulerDens_scale_repr
import Theorems.hex_19.hex_f3.Thm_GlobalTheory_CompanionTheory_SW_EulerDens_int_ev
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.EulerDens
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.SW.EulerDens
theorem _root_.solution {d M : ℕ} (b : Module.Basis (Fin d) F E) {a : ℕ} (ha : 0 < a) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in Filter.cofinite,
      ∀ X : Fin 1 → Fin M → Fv F v ⊗[F] E, X ∈ sA b v a ↔ X ∈ latV b v := by
  filter_upwards [int_ev ((a : F)⁻¹)] with v hv X
  have haF : (a : F) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
  have hinv : algebraMap F (Fv F v) (a : F)⁻¹ * (a : Fv F v) = 1 := by
    rw [← map_natCast (algebraMap F (Fv F v)) a, ← map_mul, inv_mul_cancel₀ haF, map_one]
  constructor
  · intro h p i k
    have h1 := h p i k
    rw [scale_repr] at h1
    have h2 := mul_mem hv h1
    rwa [← mul_assoc, hinv, one_mul] at h2
  · intro h p i k
    rw [scale_repr]
    exact mul_mem (natCast_mem _ a) (h p i k)
end GlobalTheory.CompanionTheory.SW.EulerDens
