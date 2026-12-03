-- Prove2me | Definitions.hex_b7.hex_6e.Def_Formalism_LocalToGlobal_Columns_CardPathsEqSubmodulePairs
-- name    : Formalism_LocalToGlobal_Columns_CardPathsEqSubmodulePairs
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T08:10:58.855119+00:00
-- url     : https://prove2.me/theorems/b76ed2d3-e578-59e0-b544-ba7c2ab32ec6
-- title:
--   Card Paths Eq Submodule Pairs
-- statement:
--   Definitions and structural lemmas for Card Paths Eq Submodule Pairs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/CardPathsEqSubmodulePairs.lean

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
section Count
variable {E : Type} [Field E] [NumberField E] [StarRing E] (Q : HeightOneSpectrum (𝓞 E))
def submoduleChainSet (X : Type) [AddCommGroup X] [Module (𝓞 E) X] (i j : ℕ) : Set (Submodule (𝓞 E) X) :=
  {Y | Q.asIdeal • (⊤ : Submodule (𝓞 E) X) ≤ Y ∧ Q.asIdeal • Y = ⊥ ∧
    Nat.card (X ⧸ Y) = Nat.card (𝓞 E ⧸ Q.asIdeal) ^ i ∧ Nat.card Y = Nat.card (𝓞 E ⧸ Q.asIdeal) ^ j}
end Count
section Paths
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
end Paths
end Formalism.L2.Col


