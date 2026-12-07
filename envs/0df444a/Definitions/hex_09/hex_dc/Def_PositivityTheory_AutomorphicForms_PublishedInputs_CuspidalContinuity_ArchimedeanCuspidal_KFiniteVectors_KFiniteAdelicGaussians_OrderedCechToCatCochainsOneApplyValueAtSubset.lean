-- Prove2me | Definitions.hex_09.hex_dc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_OrderedCechToCatCochainsOneApplyValueAtSubset
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_OrderedCechToCatCochainsOneApplyValueAtSubset
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:11:01.89083+00:00
-- url     : https://prove2.me/theorems/09dcde55-bc28-5328-b820-3ca76fd4ccb2
-- title:
--   Ordered Cech To Cat Cochains One Apply Value At Subset
-- statement:
--   Definitions and structural lemmas for Ordered Cech To Cat Cochains One Apply Value At Subset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/KFiniteVectors/KFiniteAdelicGaussians/OrderedCechToCatCochainsOneApplyValueAtSubset.lean

import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_ba.hex_80.Def_GroundTheory_AutomorphicForms_ReductionFinite
import Definitions.hex_68.hex_ce.Def_GroundTheory_AutomorphicForms_ReductionMahler
import Definitions.hex_ce.hex_34.Def_GroundTheory_GlobalFields_TateThesis_AdelePoissonUniform
import Definitions.hex_e8.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SummableLatticeHeightSeriesStatement
import Definitions.hex_ba.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactColumnsNormLowerBoundStatement
import Definitions.hex_67.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImaginaryQuadraticAdelicNormBoundStatement
import Definitions.hex_96.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientEqOfBottomRowDetAltBis
import Definitions.hex_ad.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerNormDiagonalReductionAltBis
import Definitions.hex_9e.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralOfIntegralFiniteAdeleStatement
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
namespace Ad3.K.GA
variable {K : Type} [Field K] [NumberField K]
local notation "M3A" => Matrix (Fin 3) (Fin 3) 𝔸[K]
namespace majorantEstimates
local notation "𝔸f" => FiniteAdeleRing (𝓞 K) K
open scoped Classical in

def F (w : InfinitePlace K) (M : ℕ) (p : K × K × K) : ℝ :=
  if (∃ a : 𝓞 K, (a : K) = (M : K) * p.1) ∧ (∃ a : 𝓞 K, (a : K) = (M : K) * p.2.1) ∧
      (∃ a : 𝓞 K, (a : K) = (M : K) * p.2.2) then
    ((1 + w p.1 + w p.2.1) ^ 5 * (1 + w p.2.2) ^ 3)⁻¹ else 0
def ιU (q : NQ K) : K × K × K :=
  ((q.out : Matrix (Fin 2) (Fin 2) K) 1 1, -(q.out : Matrix (Fin 2) (Fin 2) K) 1 0,
    (q.out : Matrix (Fin 2) (Fin 2) K).det)
def ιV (q : NQ K) : K × K × K :=
  ((q.out : Matrix (Fin 2) (Fin 2) K) 1 0 / (q.out : Matrix (Fin 2) (Fin 2) K).det,
    (q.out : Matrix (Fin 2) (Fin 2) K) 1 1 / (q.out : Matrix (Fin 2) (Fin 2) K).det,
    ((q.out : Matrix (Fin 2) (Fin 2) K).det)⁻¹)
end majorantEstimates
end Ad3.K.GA


