-- Prove2me | Definitions.hex_e0.hex_ee.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_wedge
-- name    : VojtaConjecture_Arithmetic_CompleteVarieties_Variety_wedge
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:35.588231+00:00
-- url     : https://prove2.me/theorems/e0ee2326-e137-5bbd-b20d-803706b88750
-- title:
--   Wedge of differentials
-- statement:
--   The top-degree differential form obtained by wedging the differentials of a family of functions on a variety.
-- source:
--   alpo.ge/statements_only, VojtaConjecture.lean:134

import Mathlib
import Definitions.hex_6c.hex_18.Def_VojtaConjecture_Arithmetic_CompleteVarieties_Variety_K

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedVariables false
namespace VojtaConjecture
section
noncomputable section
namespace Arithmetic.CompleteVarieties
open AlgebraicGeometry CategoryTheory NumberField Module IsLocalRing Filter
namespace Variety
variable {k : Type} [Field k] (V : Variety k)
variable {V}

def wedge (z : Fin V.dim → V.K) : ⋀[V.K]^V.dim Ω[V.K⁄k] :=
  exteriorPower.ιMulti V.K V.dim fun i => KaehlerDifferential.D k V.K (z i)


