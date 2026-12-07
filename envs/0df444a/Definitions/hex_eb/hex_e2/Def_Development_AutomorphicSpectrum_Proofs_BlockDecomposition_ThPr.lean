-- Prove2me | Definitions.hex_eb.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThPr
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThPr
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:21:42.366186+00:00
-- url     : https://prove2.me/theorems/ebe2f3c5-8505-5d8b-bf60-e1219400d6b7
-- title:
--   Th Pr
-- statement:
--   Definitions and structural lemmas for Th Pr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThPr.lean

import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_ec.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormThetaMul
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
open GroundTheory.Global PositivityTheory.Rg.Base1
open scoped ENNReal NNReal Classical
namespace GlobalTheory.CompanionTheory.BasePsi
variable {F : Type} [Field F] [NumberField F]
def phiA (G : Ainf F → ℝ) (a : (AF F)ˣ) : (Unit → Ainf F) → ℝ := fun y => G ((a : AF F).1 * y ())
def psiA (S : Finset (HeightOneSpectrum (𝓞 F))) (g : ∀ v : HeightOneSpectrum (𝓞 F), Fv F v → ℝ) (a : (AF F)ˣ)
    (v : HeightOneSpectrum (𝓞 F)) : (Unit → Fv F v) → ℝ := fun y =>
  if v ∈ S then g v ((a : AF F).2 v * y ())
  else if (a : AF F).2 v * y () ∈ v.adicCompletionIntegers F then 1 else 0
end GlobalTheory.CompanionTheory.BasePsi
end


