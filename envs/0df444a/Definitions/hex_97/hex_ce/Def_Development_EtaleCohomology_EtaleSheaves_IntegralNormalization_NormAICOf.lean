-- Prove2me | Definitions.hex_97.hex_ce.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_NormAICOf
-- name    : Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_NormAICOf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T19:58:58.283064+00:00
-- url     : https://prove2.me/theorems/97ce4bd7-4685-5d5b-9673-b054d94ef296
-- title:
--   Norm AICOf
-- statement:
--   Definitions and structural lemmas for Norm AICOf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/IntegralNormalization/NormAICOf.lean

import Definitions.hex_6a.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_OpenPf
import Definitions.hex_36.hex_ee.Def_Development_EtaleCohomology_EtaleSheaves_IntegralNormalization_AlgClosedOfAic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.t_E2Cut
namespace LateralTheory.E.NormPf.AICPf
def AffAIC : Prop := ∀ (K : Type) [Field K] [IsAlgClosed K] {W : Scheme.{0}} (g : Spec (CommRingCat.of K) ⟶ W)
  [QuasiCompact g] [QuasiSeparated g] (U : W.Opens), IsAffineOpen U →
  GlobalTheory.EtC.AIC Γ(g.normalization, g.fromNormalization ⁻¹ᵁ U)
def LocAIC : Prop := ∀ (X : Scheme.{0}) [IsIntegral X],
  (∀ x : X, ∃ U : X.Opens, x ∈ U ∧ IsAffineOpen U ∧ GlobalTheory.EtC.AIC Γ(X, U)) → AICSch X
end LateralTheory.E.NormPf.AICPf
end


