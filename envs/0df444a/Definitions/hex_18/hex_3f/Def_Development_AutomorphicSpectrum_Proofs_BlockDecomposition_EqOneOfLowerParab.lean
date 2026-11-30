-- Prove2me | Definitions.hex_18.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqOneOfLowerParab
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqOneOfLowerParab
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T05:53:28.196127+00:00
-- url     : https://prove2.me/theorems/183ff207-b572-5883-bfb8-276bd83a936d
-- title:
--   Eq One Of Lower Parab
-- statement:
--   Definitions and structural lemmas for Eq One Of Lower Parab, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqOneOfLowerParab.lean

import Mathlib
import Definitions.hex_cb.hex_25.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_ElementaryCosets_JPred
import Definitions.hex_04.hex_6c.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_BlockDiagonalLeviEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel
namespace GlobalTheory.CompanionTheory.LbcKillN
section Abstract
variable {G : Type} [Group G]
def Fil (Jm Jt Jp V : Subgroup G) : Prop :=
  V ≤ Jp ∧ ∃ W : Subgroup G, Jm ≤ W ∧ Jt ≤ W ∧ V ≤ W ∧
    ∀ w ∈ W, ∃ a ∈ Jm, ∃ b ∈ Jt, ∃ v ∈ V, w = a * b * v
variable {J Jm Jt Jp Nl T Nu : Subgroup G} {ψ : MulAut G}
end Abstract
section Matrices
variable {R : Type} [CommRing R] {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α]
  [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)] [Fintype n] [DecidableEq n]
end Matrices
section Twist
variable {G : Type} [Group G]
end Twist
section Main
open PositivityTheory.Lbc
end Main
end GlobalTheory.CompanionTheory.LbcKillN


