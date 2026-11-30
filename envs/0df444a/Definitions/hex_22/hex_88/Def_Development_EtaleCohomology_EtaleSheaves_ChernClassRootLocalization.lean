-- Prove2me | Definitions.hex_22.hex_88.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassRootLocalization
-- name    : Development_EtaleCohomology_EtaleSheaves_ChernClassRootLocalization
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T20:25:45.644361+00:00
-- url     : https://prove2.me/theorems/22884cd3-b3a1-5272-b796-6b34c28ede63
-- title:
--   Chern Class Root Localization
-- statement:
--   Definitions and structural lemmas for Chern Class Root Localization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ChernClassRootLocalization.lean

import Definitions.hex_b3.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_ChernClassSpecialization
import Definitions.hex_2f.hex_25.Def_Development_EtaleCohomology_TateTwists_EtaleLocallyExistsQthRootOfUnitWhenQInvertible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.E.ChernClassRootLocalization
open LateralTheory.E.CupProductRingLaws LateralTheory.E.ChernCocycleExistenceAndUniqueness
def LeafRootLoc : Prop := ∀ (q : ℕ) [NeZero q] (U : Scheme.{0}), IsUnit (q : Γ(U, ⊤)) → ∀ u : (Γ(U, ⊤))ˣ,
  Loc U fun V g => ∃ v : (Γ(V, ⊤))ˣ, v ^ q = Units.map g.appTop.hom.toMonoidHom u
end LateralTheory.E.ChernClassRootLocalization


