-- Prove2me | Definitions.hex_31.hex_79.Def_Development_EtaleCohomology_EtaleTrace_GenOfAwayPf
-- name    : Development_EtaleCohomology_EtaleTrace_GenOfAwayPf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T19:30:53.88584+00:00
-- url     : https://prove2.me/theorems/3179aaa2-7017-58de-b28d-697493528803
-- title:
--   Gen Of Away Pf
-- statement:
--   Definitions and structural lemmas for Gen Of Away Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleTrace/GenOfAwayPf.lean

import Definitions.hex_05.hex_2d.Def_Development_EtaleCohomology_EtaleTrace_GenInPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization
attribute [local instance] MvPolynomial.gradedAlgebra
namespace LateralTheory.EtaleTrace.Cov.GenInPf
variable {k : Type} [Field k] {N : ℕ}
def pg {X : Scheme.{0}} [IsIntegral X] (ι : X ⟶ PN k N) (U : (PN k N).Opens)
    (hU : genericPoint X ∈ ι ⁻¹ᵁ U) : Γ(PN k N, U) →+* X.functionField :=
  (ι.app U ≫ X.presheaf.germ _ (genericPoint X) hU).hom
end LateralTheory.EtaleTrace.Cov.GenInPf


