-- Prove2me | Definitions.hex_51.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedDominantEvaluation
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedDominantEvaluation
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:13:30.478587+00:00
-- url     : https://prove2.me/theorems/5166e805-b57a-5716-b5cd-185771b67a4b
-- title:
--   Unramified Dominant Evaluation
-- statement:
--   Definitions and structural lemmas for Unramified Dominant Evaluation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedDominantEvaluation.lean

import Mathlib
import Definitions.hex_5b.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FintypeResidue
import Definitions.hex_32.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalSectionNonvanishing
import Definitions.hex_22.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeVolumeGlTwoTranslateStatement
import Definitions.hex_d5.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeCharacterIntegralZeroStatement
import Definitions.hex_03.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeCharacterIntegralValueStatement
import Definitions.hex_c8.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalInnerProductSupportStatement
import Definitions.hex_da.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalInnerProductLeftIntegralStatement
import Definitions.hex_c2.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralRightCosetDecompositionStatement
import Definitions.hex_5f.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralMatrixRowRepExistsStatement
import Definitions.hex_67.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RowRepsDistinctCosetsStatement
import Definitions.hex_0d.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DigitCharacterSumValuesStatement
import Definitions.hex_d9.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TorusRowRepFactorizationStatement
import Definitions.hex_fc.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerUnipotentEquivariantHoldsStatement
import Definitions.hex_74.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerTorusValueFormulaHoldsStatement
import Definitions.hex_6c.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedCharacterUniformizerPowerStatement
import Definitions.hex_46.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetTorusPowerStatement
import Definitions.hex_13.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DetRowRepStatement
import Definitions.hex_e1.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerZpowMemIntegersIffStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical GroundTheory.Automorphic.Iwasawa GroundTheory.Automorphic.GLnLocal
open scoped ValuativeRel
namespace GlobalTheory.CompanionTheory.LFUDom
open Ad3 Ad3.LFS
section Main
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
local notation "ϖ" => (GLnLocal.uniformizer F : F)
def f1 (ψ : AddChar F Circle) (ν : Fˣ →* ℂˣ) (l : Fin 3 → ℤ) (k : GL (Fin 2) F) : ℂ :=
  s2 ψ ν (k * (torusPow F 2 ![l 0, l 1])⁻¹)⁻¹ *
    mp (GeneralLinearGroup.det (k * (torusPow F 2 ![l 0, l 1])⁻¹)) (3 / 2) *
    inn ψ (Φ0 F) (k * (torusPow F 2 ![l 0, l 1])⁻¹) (torusPow F 3 l)
abbrev V2 (ψ : AddChar F Circle) : ℝ := (vol2 ψ).real {x : Fin 2 → F | ∀ i, x i ∈ 𝒪[F]}
def Cc (ψ : AddChar F Circle) (l : Fin 3 → ℤ) (i j : ℕ) : ℂ :=
  sqrtQ F ^ (-(3 * ((i : ℤ) + j - l 0 - l 1))) * sqrtQ F ^ (2 * (2 * l 2 + i + j - l 0 - l 1)) *
    ((V2 ψ : ℝ) : ℂ)
end Main
end GlobalTheory.CompanionTheory.LFUDom


