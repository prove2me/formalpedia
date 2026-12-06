-- Prove2me | Definitions.hex_21.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPositiveComplexStructureDarbouxPair
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPositiveComplexStructureDarbouxPair
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T04:07:34.226043+00:00
-- url     : https://prove2.me/theorems/214f7fa1-0f57-5778-a534-885ec3242935
-- title:
--   Exists Positive Complex Structure Darboux Pair
-- statement:
--   Definitions and structural lemmas for Exists Positive Complex Structure Darboux Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPositiveComplexStructureDarbouxPair.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_69.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsComplexStructureGaussVacuumFockEquations
import Definitions.hex_e1.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceSympNegOne
import Definitions.hex_84.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorCartanInvolutionInvariantAndPositiveStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
noncomputable section
namespace GlobalTheory.GaussFockPair
open GlobalTheory.GaussFockJ
def tensC {n d : ℕ} (JX : Matrix (Fin n) (Fin n) ℂ) (JW : Matrix (Fin d) (Fin d) ℂ) (x y : Matrix (Fin n) (Fin d) ℂ) : ℂ :=
  ∑ i, ∑ j, ∑ k, ∑ l, x i j * JX i k * JW j l * star (y k l)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.GaussFockPair


