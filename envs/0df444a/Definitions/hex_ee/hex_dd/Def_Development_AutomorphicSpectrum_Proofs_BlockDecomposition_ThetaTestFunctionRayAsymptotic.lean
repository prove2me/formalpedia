-- Prove2me | Definitions.hex_ee.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaTestFunctionRayAsymptotic
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaTestFunctionRayAsymptotic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:06:14.909723+00:00
-- url     : https://prove2.me/theorems/eedd7ec3-26a1-5d23-b591-060000946eb8
-- title:
--   Theta Test Function Ray Asymptotic
-- statement:
--   Definitions and structural lemmas for Theta Test Function Ray Asymptotic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaTestFunctionRayAsymptotic.lean

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OfE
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
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter PositivityTheory.Rg.Base1 GroundTheory.Global GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil
open scoped TensorProduct ENNReal NNReal Matrix Classical
namespace GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.Box
open GlobalTheory.CompanionTheory.SW.WBox (cK)
section Coord
variable {F E : Type} [Field F] [Field E] [Algebra F E] {R : Type} [CommRing R] [Algebra F R] {d : ℕ}
  (b : Module.Basis (Fin d) F E)
end Coord
section Scale
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
end Scale
end GlobalTheory.CompanionTheory.SW.RankOneSiegelWeil.Box
end


