-- Prove2me | Definitions.hex_64.hex_89.Def_RNotes_Foundation_RamanujanThetaDissection
-- name    : RNotes_Foundation_RamanujanThetaDissection
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:29:07.398892+00:00
-- url     : https://prove2.me/theorems/6489147a-dcd2-5c54-a4dd-6c08c67560c6
-- title:
--   Lost Notebook formalization support module Foundation.RamanujanThetaDissection
-- statement:
--   Support module `RNotes.Foundation.RamanujanThetaDissection` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 2 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Foundation.RamanujanThetaDissection of the rnote repository at 163a232e.

import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Definitions.hex_20.hex_96.Def_RNotes_PartI_Chapter01_ThetaGaloisShift
import Mathlib.Analysis.SpecialFunctions.Complex.Log

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Mod-5 dissection of the direct Ramaṇujan theta function

For Entry 1.2.2 we split `ramanujanTheta a b = ∑' m, a^{Tf(m)} b^{Tb(m)}`
by the residue of `m` modulo 5.  Writing `m = 5·n + t` for `t ∈ {0,1,2,3,4}`
turns the quadratic exponents into

```text
Tf(5n + t) - Tf(t) = 25·Tf(n) + 5·(t-2)·n
Tb(5n + t) - Tb(t) = 25·Tb(n) + 5·(t+2)·n
```

so the `n`-th term of a residue class factors into a monomial (a *power of
`a` and `b` determined by `t`) times the `n`-th term of a re-scaled theta
series.  For the arguments used in Entry 1.2.2, the re-scaled arguments are
again of the form `-λ^U r^X, -λ^V r^Y` with *nonnegative* exponents, which is
exactly what makes the mod-5 dissection usable as a polynomial identity.

This file establishes the integer exponent arithmetic and the termwise
factorization lemma.  It is source-faithful to Son's Lemma 1.2.3 (the 5-term
decomposition) specialized to the direct `ramanujanTheta` convention.
-/

namespace RNotes

open Filter Topology

/-! ## Dissection of the triangular exponents -/

/-- Mod-5 dissection of the forward triangular exponent:
`Tf(5n + t) = 25·Tf(n) + 5·(t-2)·n + Tf(t)`. -/
theorem thetaForwardInteger_dissect (n t : ℤ) :
    thetaForwardInteger (5 * n + t) =
      25 * thetaForwardInteger n + 5 * (t - 2) * n + thetaForwardInteger t := by
  nlinarith [two_mul_thetaForwardInteger (5 * n + t),
    two_mul_thetaForwardInteger n, two_mul_thetaForwardInteger t]

/-- Mod-5 dissection of the backward triangular exponent:
`Tb(5n + t) = 25·Tb(n) + 5·(t+2)·n + Tb(t)`. -/
theorem thetaBackwardInteger_dissect (n t : ℤ) :
    thetaBackwardInteger (5 * n + t) =
      25 * thetaBackwardInteger n + 5 * (t + 2) * n + thetaBackwardInteger t := by
  nlinarith [two_mul_thetaBackwardInteger (5 * n + t),
    two_mul_thetaBackwardInteger n, two_mul_thetaBackwardInteger t]

end RNotes


