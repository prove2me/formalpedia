-- Prove2me | Definitions.hex_7e.hex_42.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_IsotypicSumInfStandardWordsOutsideEqBot
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_IsotypicSumInfStandardWordsOutsideEqBot
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T22:52:51.614985+00:00
-- url     : https://prove2.me/theorems/7e42bca3-407f-55b1-a24b-52b6bc7d4d65
-- title:
--   Isotypic Sum Inf Standard Words Outside Eq Bot
-- statement:
--   Definitions and structural lemmas for Isotypic Sum Inf Standard Words Outside Eq Bot, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/IsotypicSumInfStandardWordsOutsideEqBot.lean

import Definitions.hex_20.hex_47.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_GlOperatorsFormRepresentation
import Definitions.hex_d0.hex_9a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_LiePolarizationDerEqZeroOfDisjoint
import Definitions.hex_78.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_FormalSeriesConditionsB1ToB4
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
namespace Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints Formalism.MainNotions.LemmaBAlt
section proj
variable {K : Type*} [Field K] {ι : Type*} {r : ℕ}
end proj
section main
variable (D : Formalism.BasicNotions.D7) (F : Type) [Field F] [CharZero F] {N m : ℕ} (LL : Letters (Fin N)) (i : Fin (N + 1))
  (pi : Set (Fin m → ℤ))
abbrev isotypicSumInitialLetters : Submodule F (MvPolynomial (Fin N × Fin m) F) :=
  ⨆ a ∈ pi, isoSub (glOps F m LL {l | l.val < i.val}) a
def standardWordsWeightOutside : Submodule F (MvPolynomial (Fin N × Fin m) F) :=
  Submodule.span F {H | ∃ (b : Fin N → ℕ) (P : PPath m N LL b) (I : ℤ → Finset (Fin m)),
    IsSt P.mu I ∧ P.mu i ∉ pi ∧ H = Psi F P.mu I}
end main
section ev
variable {F : Type} [Field F] {N m m' k : ℕ}
end ev
end Formalism.MainNotions.G.ColumnFamilies


