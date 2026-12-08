-- Prove2me | Definitions.hex_e2.hex_7f.Def_SerreUniformityQuestion_LargeImageAbove_v2
-- name    : SerreUniformityQuestion_LargeImageAbove_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:45:28.378159+00:00
-- url     : https://prove2.me/theorems/e27f6d5d-5cf2-552a-9dd8-940d0bc3f714
-- title:
--   Large image above a constant multiple of degree to the fourth
-- statement:
--   A predicate on $c$: for every elliptic curve without complex multiplication over a number field and prime $p > c[F:\mathbb{Q}]^4$, the image contains the special linear group, and is full when $p$ is unramified.
-- source:
--   alpo.ge/statements_only, SerreUniformityQuestion.lean:100

import Mathlib
import Definitions.hex_4a.hex_b6.Def_SerreUniformityQuestion_GaloisImages_ContainsSpecialLinear_v2
import Definitions.hex_ca.hex_c8.Def_SerreUniformityQuestion_GaloisImages_Full_v2
import Definitions.hex_7c.hex_04.Def_SerreUniformityQuestion_GaloisImages_WithoutComplexMultiplication_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace SerreUniformityQuestion

open NumberField Module GaloisImages in
def LargeImageAbove (c : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) [W.IsElliptic], WithoutComplexMultiplication W → ∀ p : ℕ, p.Prime →
    c * finrank ℚ F ^ 4 < p → ContainsSpecialLinear W p ∧ (¬(p : ℤ) ∣ discr F → Full W p)


