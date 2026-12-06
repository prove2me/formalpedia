-- Prove2me | Definitions.hex_f6.hex_ed.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_TypeLoc
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_TypeLoc
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T21:05:47.024527+00:00
-- url     : https://prove2.me/theorems/f6ed9c57-b131-5f14-8018-2ba208cea50f
-- title:
--   Type Loc
-- statement:
--   Definitions and structural lemmas for Type Loc, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/TypeLoc.lean

import Definitions.hex_d2.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_CoefficientRepTrivialOnUnramified
import Definitions.hex_8f.hex_70.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_LeSpanIntegralValuedOfGaloisStable
import Definitions.hex_f7.hex_23.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ExistsIntegralRepDetectingInvariantSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CuspRep
noncomputable section
namespace UpperTheory.V.Hi.TyLoc
def Tw (_γ : ℂ ≃+* ℂ) (V : Type) : Type := V
instance (γ : ℂ ≃+* ℂ) (V : Type) [h : AddCommGroup V] : AddCommGroup (Tw γ V) := h
instance (γ : ℂ ≃+* ℂ) (V : Type) [AddCommGroup V] [Module ℂ V] : Module ℂ (Tw γ V) :=
  Module.compHom V γ.toRingHom
end UpperTheory.V.Hi.TyLoc


