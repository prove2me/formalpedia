-- Prove2me | Definitions.hex_25.hex_26.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_OrderedCechToCatCochainsOneApplyValueAtSubset
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_OrderedCechToCatCochainsOneApplyValueAtSubset
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:05:50.31985+00:00
-- url     : https://prove2.me/theorems/2526fd36-d234-5708-a447-aea44618f643
-- title:
--   Ordered Cech To Cat Cochains One Apply Value At Subset
-- statement:
--   Definitions and structural lemmas for Ordered Cech To Cat Cochains One Apply Value At Subset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/AdelicGaussians/OrderedCechToCatCochainsOneApplyValueAtSubset.lean

import Definitions.hex_29.hex_53.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_AdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_43.hex_5c.Def_GroundTheory_AutomorphicForms_GL2Classical_ExistsIntOfMemIntegralFiniteAdeles
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_c0.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableLatticeWeightThreeStatement
import Definitions.hex_39.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactAdelicColumnNormLowerStatement
import Definitions.hex_f6.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicNormRatVectorBoundStatement
import Definitions.hex_e6.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatDoubleCosetEqOfRowDetStatement
import Definitions.hex_2b.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNormDiagonalReductionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open scoped NumberField.AdeleRing
namespace Ad3.GA
local notation "M3A" => Matrix (Fin 3) (Fin 3) 𝔸[ℚ]
namespace majorantEstimates
local notation "𝔸f" => FiniteAdeleRing (𝓞 ℚ) ℚ
def F (M : ℕ) (p : ℚ × ℚ × ℚ) : ℝ :=
  if ((M : ℚ) * p.1).den = 1 ∧ ((M : ℚ) * p.2.1).den = 1 ∧ ((M : ℚ) * p.2.2).den = 1 then
    ((1 + |(p.1 : ℝ)| + |(p.2.1 : ℝ)|) ^ 3 * (1 + |(p.2.2 : ℝ)|) ^ 2)⁻¹ else 0
def ιU (q : NQ) : ℚ × ℚ × ℚ :=
  ((q.out : Matrix (Fin 2) (Fin 2) ℚ) 1 1, -(q.out : Matrix (Fin 2) (Fin 2) ℚ) 1 0,
    (q.out : Matrix (Fin 2) (Fin 2) ℚ).det)
def ιV (q : NQ) : ℚ × ℚ × ℚ :=
  ((q.out : Matrix (Fin 2) (Fin 2) ℚ) 1 0 / (q.out : Matrix (Fin 2) (Fin 2) ℚ).det,
    (q.out : Matrix (Fin 2) (Fin 2) ℚ) 1 1 / (q.out : Matrix (Fin 2) (Fin 2) ℚ).det,
    ((q.out : Matrix (Fin 2) (Fin 2) ℚ).det)⁻¹)
end majorantEstimates
end Ad3.GA


