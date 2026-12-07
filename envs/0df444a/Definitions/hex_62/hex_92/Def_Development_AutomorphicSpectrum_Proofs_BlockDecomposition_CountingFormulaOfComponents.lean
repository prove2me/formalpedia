-- Prove2me | Definitions.hex_62.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CountingFormulaOfComponents
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CountingFormulaOfComponents
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:18:08.835418+00:00
-- url     : https://prove2.me/theorems/62922236-29e1-5683-a17f-2a8dc58e836f
-- title:
--   Counting Formula Of Components
-- statement:
--   Definitions and structural lemmas for Counting Formula Of Components, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CountingFormulaOfComponents.lean

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_35.hex_11.Def_Development_WeilBound_CoreStatements_ThetaDilations_SdTransport
import Definitions.hex_98.hex_eb.Def_Formalism_SharpRestriction_Divisibility_SlopeExcess_SummableAbsNormRpow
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
open GroundTheory.Global PositivityTheory.SiegelWeilFormula.Densx PositivityTheory.Rg.Base1
open scoped TensorProduct ENNReal NNReal Matrix Classical
namespace GlobalTheory.CompanionTheory.RgBaseCnt
section Ideles
variable {F : Type} [Field F] [NumberField F]
def ray (θ : ℝ →+* Ainf F) (δ : ℝ) : (AF F)ˣ :=
  if h : δ = 0 then 1 else
    ⟨(θ δ, 1), (θ δ⁻¹, 1), by
      refine Prod.ext ?_ (mul_one _)
      change θ δ * θ δ⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ h, map_one], by
      refine Prod.ext ?_ (mul_one _)
      change θ δ⁻¹ * θ δ = 1
      rw [← map_mul, inv_mul_cancel₀ h, map_one]⟩
end Ideles
section Norms
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end Norms
section Euler
variable {F : Type} [Field F] [NumberField F] (E : Type) [Field E] [NumberField E] [Algebra F E]
def fac (s : ℝ) (v : HeightOneSpectrum (𝓞 F)) : ℝ := 1 - eR E v * (Ideal.absNorm v.asIdeal : ℝ) ^ (-s)
end Euler
end GlobalTheory.CompanionTheory.RgBaseCnt
end


