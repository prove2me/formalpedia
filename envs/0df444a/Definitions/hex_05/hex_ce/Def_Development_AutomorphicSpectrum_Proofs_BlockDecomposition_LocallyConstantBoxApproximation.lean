-- Prove2me | Definitions.hex_05.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantBoxApproximation
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantBoxApproximation
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T23:43:29.038732+00:00
-- url     : https://prove2.me/theorems/05cefa08-813c-5888-bbfb-f0b9c6a39ce9
-- title:
--   Locally Constant Box Approximation
-- statement:
--   Definitions and structural lemmas for Locally Constant Box Approximation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocallyConstantBoxApproximation.lean

import Mathlib
import Definitions.hex_0a.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetOff
import Definitions.hex_ca.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarMeasureLocalBallStatement
import Definitions.hex_89.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFactorSandwichApprox
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_74.hex_9a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsFurtherSide
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology Filter GlobalTheory.CompanionTheory.Equi
open scoped Classical
noncomputable section
namespace GlobalTheory.CompanionTheory.Equi.LocApprox
variable {F : Type} [Field F] [NumberField F]
def box0 (v : HeightOneSpectrum (𝓞 F)) (ι : Type) (k : ℕ) : Set (ι → Fv F v) :=
  Set.pi Set.univ fun _ => ballV v k
def boxS (v : HeightOneSpectrum (𝓞 F)) {ι : Type} (k : ℕ) (c : ι → Fv F v) : Set (ι → Fv F v) :=
  Set.pi Set.univ fun i => (fun z => z - c i) ⁻¹' ballV v k
end GlobalTheory.CompanionTheory.Equi.LocApprox
end


