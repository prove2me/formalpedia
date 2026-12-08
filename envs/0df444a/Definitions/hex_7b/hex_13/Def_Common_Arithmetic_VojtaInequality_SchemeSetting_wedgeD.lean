-- Prove2me | Definitions.hex_7b.hex_13.Def_Common_Arithmetic_VojtaInequality_SchemeSetting_wedgeD
-- name    : Common_Arithmetic_VojtaInequality_SchemeSetting_wedgeD
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:36:46.899177+00:00
-- url     : https://prove2.me/theorems/7b1361bc-582f-5728-931d-2db093712af2
-- title:
--   Wedge of differentials
-- statement:
--   The wedge product of the Kahler differentials of $n$ elements of a field.
-- source:
--   alpo.ge/statements_only, BombieriLangConjecture.lean:73 (identical copy shared by BombieriLangConjecture.lean, BombieriLangHeights.lean, BombieriLangHypersurface.lean)

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace Arithmetic.VojtaInequality.SchemeSetting
open MvPolynomial
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

noncomputable def wedgeD (n : ℕ) (z : Fin n → K) : ⋀[K]^n (Ω[K⁄k]) :=
  exteriorPower.ιMulti K n fun i => KaehlerDifferential.D k K (z i)


