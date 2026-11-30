-- Prove2me | Definitions.hex_fb.hex_31.Def_Development_EtaleCohomology_EtaleSheaves_HasLimPf
-- name    : Development_EtaleCohomology_EtaleSheaves_HasLimPf
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T20:01:53.933512+00:00
-- url     : https://prove2.me/theorems/fb31ff11-96b2-5adb-b5de-ad6e82123de2
-- title:
--   Has Lim Pf
-- statement:
--   Definitions and structural lemmas for Has Lim Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/HasLimPf.lean

import Definitions.hex_ea.hex_3e.Def_Development_EtaleCohomology_EtaleSheaves_SysOf
import Mathlib.AlgebraicGeometry.AffineTransitionLimit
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
namespace LateralTheory.E.HasLimPf
def Loc : Prop := ∀ {J : Type} [SmallCategory J] [IsCofiltered J] (D : J ⥤ Scheme.{0}) (j₀ : J),
  (∀ {j k : J} (f : j ⟶ k), IsAffineHom (D.map f)) →
  (∀ U : (D.obj j₀).Opens, IsAffineOpen U → HasLimit (opensDiagram D j₀ U)) → HasLimit (Over.forget j₀ ⋙ D)
end LateralTheory.E.HasLimPf


