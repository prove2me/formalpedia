-- Prove2me | Definitions.hex_6b.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_TlNonempty
-- name    : Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_TlNonempty
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T13:50:00.62768+00:00
-- url     : https://prove2.me/theorems/6bbc7bb5-f2e2-542d-b37e-da42b302a4a9
-- title:
--   Tl Nonempty
-- statement:
--   Definitions and structural lemmas for Tl Nonempty, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/PolynomialLevels/TlNonempty.lean

import Definitions.hex_d8.hex_cc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_PlaneCoeffOneTTens
import Definitions.hex_2b.hex_1f.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValuationOneEqZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
namespace Formalism.MainNotions.NormalSetCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.PairMembershipBlocks
instance tlNonempty {J r : ℕ} [NeZero J] [NeZero r] (nL : ZMod J → ℕ) : Nonempty (TL J nL r) :=
  ⟨⟨0, Sum.inr 0⟩⟩
def gT {n' r : ℕ} [NeZero n'] [NeZero r] (Fr : Frames n' r) {J : ℕ} [NeZero J] (nL : ZMod J → ℕ) : ℤ → TL J nL r :=
  Function.invFun (posTL Fr)
def Rn {n' r : ℕ} [NeZero n'] [NeZero r] (Fr : Frames n' r) {J : ℕ} [NeZero J] (nL : ZMod J → ℕ) {K : ℕ}
    {O : Type} [CommRing O] [IsDomain O] (A : MvPolynomial (ℤ × Fin K) O) : MvPolynomial (TL J nL r × Fin K) (KK O) :=
  rename (fun v : ℤ × Fin K => (gT Fr nL v.1, v.2)) (MvPolynomial.map (algebraMap O (KK O)) A)
end Formalism.MainNotions.NormalSetCounting


