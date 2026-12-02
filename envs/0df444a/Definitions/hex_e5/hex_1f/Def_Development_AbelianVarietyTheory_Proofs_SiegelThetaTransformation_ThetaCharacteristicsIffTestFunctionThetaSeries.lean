-- Prove2me | Definitions.hex_e5.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaCharacteristicsIffTestFunctionThetaSeries
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaCharacteristicsIffTestFunctionThetaSeries
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T11:17:42.159555+00:00
-- url     : https://prove2.me/theorems/e51f435b-ccf2-5a36-988e-aa39435e59c4
-- title:
--   Theta Characteristics Iff Test Function Theta Series
-- statement:
--   Definitions and structural lemmas for Theta Characteristics Iff Test Function Theta Series, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ThetaCharacteristicsIffTestFunctionThetaSeries.lean

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_a7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SummableNormSiegelThetaSeriesTerms
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardToMultisetEqDegree
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_93.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FirstMinimumPrincipalTorusAtOrthonormalFrame
import Theorems.hex_d2.hex_66.Thm_ReciprocityTheory_L2DbarEstimates_Ck_cexp
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi
import Theorems.hex_08.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_cexp
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
namespace GlobalTheory.SW.CharLink
noncomputable section
variable {n g : ℕ}
def chi (a b : Fin n → Fin g → ℚ) : TF n g := fun m =>
  if ∀ k i, IsIntegral ℤ (m k i - a k i) then cexp (2 * π * I * ((∑ k, m k ⬝ᵥ b k : ℚ) : ℂ)) else 0
def spanChi (n g : ℕ) : Submodule ℂ (TF n g) :=
  Submodule.span ℂ (Set.range fun p : (Fin n → Fin g → ℚ) × (Fin n → Fin g → ℚ) => chi p.1 p.2)
def avg (R : ℕ) (q : ℚ) : ℂ := (R : ℂ)⁻¹ * ∑ s ∈ Finset.range R, cexp (2 * π * I * (q / R)) ^ s
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r q0 : ℕ} {X : Data E r}
  (hr : X.p0 + q0 = r) {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} (idx : Fin g ≃ X.Ψ × Fin r)
end
end GlobalTheory.SW.CharLink


