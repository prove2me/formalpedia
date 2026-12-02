-- Prove2me | Definitions.hex_50.hex_0c.Def_Development_EtaleCohomology_EtaleSheaves_DomCoverPf
-- name    : Development_EtaleCohomology_EtaleSheaves_DomCoverPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T09:38:17.317148+00:00
-- url     : https://prove2.me/theorems/500c9edd-f618-55e5-b7c3-ea713a035329
-- title:
--   Dom Cover Pf
-- statement:
--   Definitions and structural lemmas for Dom Cover Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DomCoverPf.lean

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_02.hex_15.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CommonDenom
import Definitions.hex_79.hex_e8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailTer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Polynomial GlobalTheory.EtC
namespace LateralTheory.E.DomCoverPf
def IdemCover : Prop := ∀ (C : CommRingCat.{0}), ∃ (D : CommRingCat.{0}) (g : C ⟶ D),
  g.hom.IsIntegral ∧ t_E3Cut.SpS g ∧ ∀ (r : Ideal D) [r.IsPrime], IsDomain (Localization.AtPrime r) ∧
    ∀ z : Localization.AtPrime r, ∃ a b : C, IsUnit (algebraMap D (Localization.AtPrime r) (g.hom b)) ∧
      z * algebraMap D (Localization.AtPrime r) (g.hom b) = algebraMap D (Localization.AtPrime r) (g.hom a)
end LateralTheory.E.DomCoverPf


