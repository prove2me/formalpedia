-- Prove2me | Definitions.hex_ba.hex_ac.Def_Development_EtaleCohomology_CohomologicalPurity_LeafFreeCovPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafFreeCovPf
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:48:52.355344+00:00
-- url     : https://prove2.me/theorems/baaceb1b-0446-5348-9f21-11411a1ca692
-- title:
--   Leaf Free Cov Pf
-- statement:
--   Definitions and structural lemmas for Leaf Free Cov Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafFreeCovPf.lean

import Definitions.hex_e0.hex_a7.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHtpyMVPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.CohomologicalPurity.FreeCovPf
variable {X : Scheme.{0}} (U V : X.Opens)
def pieces : Bool → Scheme.{0}
  | true => U.toScheme
  | false => V.toScheme
def incl : (b : Bool) → pieces U V b ⟶ (U ⊔ V : X.Opens).toScheme
  | true => X.homOfLE le_sup_left
  | false => X.homOfLE le_sup_right
end LateralTheory.CohomologicalPurity.FreeCovPf


