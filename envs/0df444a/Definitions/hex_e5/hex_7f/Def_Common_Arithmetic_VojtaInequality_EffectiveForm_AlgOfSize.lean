-- Prove2me | Definitions.hex_e5.hex_7f.Def_Common_Arithmetic_VojtaInequality_EffectiveForm_AlgOfSize
-- name    : Common_Arithmetic_VojtaInequality_EffectiveForm_AlgOfSize
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:11.566479+00:00
-- url     : https://prove2.me/theorems/e57fa07a-de4f-5163-a0dc-99771716e1ca
-- title:
--   Algebraic of given size over a tuple
-- statement:
--   Holds when $x$ together with a tuple $y$ is a root of a nonzero integer polynomial of size at most $g$.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:19 (identical copy shared by BombieriLangConjecture.lean, BombieriLangHeights.lean, BombieriLangHypersurface.lean, EffectiveFaltingsCosets.lean, VojtaConjecture.lean)

import Mathlib
import Definitions.hex_56.hex_1e.Def_Common_Arithmetic_VojtaInequality_EffectiveForm_Exceptional

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Arithmetic.VojtaInequality.EffectiveForm
open MvPolynomial

def AlgOfSize (g : ℕ) {τ K : Type} [CommRing K] (y : τ → K) (x : K) : Prop :=
  Exceptional g fun o : Option τ => o.elim x y


