-- Prove2me | Definitions.hex_fc.hex_70.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDegF
-- name    : Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDegF
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-11T05:19:49.187325+00:00
-- url     : https://prove2.me/theorems/fc702bc2-1a9a-58dd-838a-0a3b6851bbed
-- title:
--   Memb Deg F
-- statement:
--   Definitions and structural lemmas for Memb Deg F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/MembDegF.lean

import Definitions.hex_c2.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_HomCompRename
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
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
section ND
variable {n' r K m : ℕ} [NeZero n'] (Fr : Frames n' r) (p : ℕ) (hk : m + 1 = r + K) {J : ℕ} [NeZero J]
  (nL : ZMod J → ℕ)
def oOf (rho : TL J nL r × Fin (r + K) → ℕ) (dPl dNo : TL J nL r → ℕ) : ℕ :=
  ∑ x : TL J nL r, if Even (posOf n' (posTL Fr x)).val then
    ∑ b : Fin K, rho (x, Fin.natAdd r b) + lowP Fr p x * dNo x
    else ∑ a : Fin r, rho (x, Fin.castAdd K a) + lowP Fr p x * dPl x
end ND
end Formalism.MainNotions.Proposition5Numerics


