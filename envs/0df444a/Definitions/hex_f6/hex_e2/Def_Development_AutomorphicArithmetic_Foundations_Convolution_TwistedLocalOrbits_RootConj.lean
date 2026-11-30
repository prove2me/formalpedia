-- Prove2me | Definitions.hex_f6.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_RootConj
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_RootConj
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T15:13:50.857129+00:00
-- url     : https://prove2.me/theorems/f6e2bccc-f0be-51f1-a21e-8681653a250c
-- title:
--   Root Conj
-- statement:
--   Definitions and structural lemmas for Root Conj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/RootConj.lean

import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets UpperTheory.ConvolutionTheory.Loc
section SlopeTestRemainingChoices
variable {E : Type} [Field E] {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {n : ℕ}
def Bd (v : Valuation E Γ) (X : Matrix (Fin n) (Fin n) E) (c : Γ) : Prop := ∀ i j, v (X i j) ≤ c
end SlopeTestRemainingChoices


