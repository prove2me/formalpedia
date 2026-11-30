-- Prove2me | Definitions.hex_fe.hex_40.Def_Development_EtaleCohomology_EtaleSheaves_RelNormPfGlue
-- name    : Development_EtaleCohomology_EtaleSheaves_RelNormPfGlue
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T19:49:12.976135+00:00
-- url     : https://prove2.me/theorems/fe403a1b-dcdf-4a6b-9176-3a71f6ea0116
-- title:
--   Rel Norm Pf Glue
-- statement:
--   Definitions and structural lemmas for Rel Norm Pf Glue, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RelNormPfGlue.lean

import Definitions.hex_d9.hex_50.Def_Development_EtaleCohomology_EtaleSheaves_SteinPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
namespace LateralTheory.E.RelNormPf
def ClosedAt {X T : Scheme.{0}} (c : X ⟶ T) (W : T.Opens) : Prop :=
  ∀ b : Γ(X, c ⁻¹ᵁ W), (c.app W).hom.IsIntegralElem b → ∃ a, c.app W a = b
def NormClosed : Prop := ∀ {Z S : Scheme.{0}} (g : Z ⟶ S) [QuasiCompact g] [QuasiSeparated g], IsIntegral Z →
  ∀ V : g.normalization.Opens, IsAffineOpen V → ∀ b : Γ(Z, g.toNormalization ⁻¹ᵁ V),
    (g.toNormalization.app V).hom.IsIntegralElem b → ∃ a, g.toNormalization.app V a = b
def NormLocal : Prop := ∀ {Z S : Scheme.{0}} (g : Z ⟶ S) [QuasiCompact g] [QuasiSeparated g], IsIntegral Z →
  ∀ U : S.Opens, IsAffineOpen U → ∀ t : Γ(g.normalization, g.fromNormalization ⁻¹ᵁ U),
    ClosedAt g.toNormalization (g.normalization.basicOpen t)
end LateralTheory.E.RelNormPf


