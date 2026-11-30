-- Prove2me | Definitions.hex_3d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSheafGlueOfOpenImmersions
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSheafGlueOfOpenImmersions
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T12:07:25.821519+00:00
-- url     : https://prove2.me/theorems/3d3bd704-d383-4809-b709-70cc20757969
-- title:
--   Ideal Sheaf Glue Of Open Immersions
-- statement:
--   Definitions and structural lemmas for Ideal Sheaf Glue Of Open Immersions, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealSheafGlueOfOpenImmersions.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
universe u
namespace GlobalTheory.IdealGlue
noncomputable def loc {P X : Scheme.{u}} (f : P ⟶ X) (J : P.IdealSheafData) (W : X.affineOpens)
    (h : IsAffineOpen (f ⁻¹ᵁ W.1)) : Ideal Γ(X, W) :=
  (J.ideal ⟨f ⁻¹ᵁ W.1, h⟩).comap (f.app W.1).hom
end GlobalTheory.IdealGlue
namespace GlobalTheory.IdealGlue
end GlobalTheory.IdealGlue


