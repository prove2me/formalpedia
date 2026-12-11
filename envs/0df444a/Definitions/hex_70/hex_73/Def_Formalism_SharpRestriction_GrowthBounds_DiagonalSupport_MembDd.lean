-- Prove2me | Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
-- name    : Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T21:05:07.616923+00:00
-- url     : https://prove2.me/theorems/7073e5b7-a912-5b20-a7dd-f644afc54365
-- title:
--   Memb Dd
-- statement:
--   Definitions and structural lemmas for Memb Dd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDd.lean

import Definitions.hex_c3.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_RestValBdG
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
namespace Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
namespace DdG
section Fr
variable {n' r : ℕ} [NeZero n'] (Fr : Frames n' r)
end Fr
section Ph
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ}
def eV (Dt : SignedChainData p O r J) : ML J Dt.nL r × Fin r → (TL J Dt.nL r × Fin r →₀ ℕ)
  | (ML.ll j l, a) => Finsupp.single (⟨j, Sum.inl l⟩, a) 1
  | (ML.lab j m, a) => Finsupp.single (⟨j, Sum.inr m⟩, a) 1
  | (ML.wc j m, a) => Finsupp.single (⟨j, Sum.inr m⟩, a) (Dt.P j m)
  | (ML.tp j m _, a) => Finsupp.single (⟨j, Sum.inr m⟩, a) 1
end Ph
end DdG
end Formalism.MainNotions.Proposition5Numerics


