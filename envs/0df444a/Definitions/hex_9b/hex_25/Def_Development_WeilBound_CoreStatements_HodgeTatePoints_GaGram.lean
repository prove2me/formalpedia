-- Prove2me | Definitions.hex_9b.hex_25.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GaGram
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_GaGram
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:55:11.759829+00:00
-- url     : https://prove2.me/theorems/9b250f56-062a-4d30-80a4-eeb4cf84f60e
-- title:
--   Ga Gram
-- statement:
--   Definitions and structural lemmas for Ga Gram, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GaGram.lean

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.HtPt.Ga
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
section
variable {E : Type} [Field E] [NumberField E] {N : ℕ}
def vb (E : Type) [Field E] [NumberField E] {N : ℕ}
    (q : Fin N × Module.Free.ChooseBasisIndex ℤ (𝓞 E)) : Fin N → 𝓞 E :=
  Pi.single q.1 (RingOfIntegers.basis E q.2)
end
end PositivityTheory.HtPt.Ga


