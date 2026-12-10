-- Prove2me | Definitions.hex_2a.hex_78.Def_Formalism_SharpRestriction_GrowthBounds_MonomialSupport_PhMonomialMul
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialSupport_PhMonomialMul
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T08:35:06.166786+00:00
-- url     : https://prove2.me/theorems/2a7885c0-e1f1-5e10-8cde-3b09caa67428
-- title:
--   Ph Monomial Mul
-- statement:
--   Definitions and structural lemmas for Ph Monomial Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialSupport/PhMonomialMul.lean

import Definitions.hex_70.hex_83.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_PlDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.LetterSubstitution
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.PairMembershipBlocks Formalism.MainNotions.TraceSpectra
section Ph
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J]
  (Dt : SignedChainData p O r J)
def phV : ML J Dt.nL r × Fin r → TL J Dt.nL r × Fin r
  | (ML.ll j l, a) => (⟨j, Sum.inl l⟩, a)
  | (ML.lab j m, a) => (⟨j, Sum.inr m⟩, a)
  | (ML.wc j m, a) => (⟨j, Sum.inr m⟩, a)
  | (ML.tp j m _, a) => (⟨j, Sum.inr m⟩, a)
def phW : ML J Dt.nL r × Fin r → ℕ
  | (ML.wc j m, _) => Dt.P j m
  | _ => 1
end Ph
section Alg2
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J]
  (Dt : SignedChainData p O r J)
end Alg2
section Dig
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J]
  (Dt : SignedChainData p O r J)
end Dig
end Formalism.MainNotions.LetterSubstitution


