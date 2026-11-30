-- Prove2me | Definitions.hex_f9.hex_f6.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleMonoMuTwistQuotientOfRootListsLocally
-- name    : Development_EtaleCohomology_TateTwists_ExistsEtaleMonoMuTwistQuotientOfRootListsLocally
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T20:29:36.507764+00:00
-- url     : https://prove2.me/theorems/f9f6b12e-4028-5c2f-a971-8ae13f9d6253
-- title:
--   Exists Etale Mono Mu Twist Quotient Of Root Lists Locally
-- statement:
--   Definitions and structural lemmas for Exists Etale Mono Mu Twist Quotient Of Root Lists Locally, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/ExistsEtaleMonoMuTwistQuotientOfRootListsLocally.lean

import Definitions.hex_a9.hex_8d.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleMonoMuTwistQuotientOfLocalCriterionAn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.EtaleFoundations
def MuRootListProductOneSumEtaleLocallyZero : Prop :=
  ∀ (q : ℕ) [NeZero q] (U : Scheme.{0}) (l : List (Prim q Γ(U, ⊤))), (l.map fun ζ => ζ.1).prod = 1 →
    Loc U fun _ g => ((twF q 1).map g.appTop).hom (l.map fun ζ => twGenR Γ(U, ⊤) ζ).sum = 0
end LateralTheory.EtaleFoundations


