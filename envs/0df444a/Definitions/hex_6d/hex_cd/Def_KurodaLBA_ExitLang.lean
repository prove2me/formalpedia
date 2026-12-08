-- Prove2me | Definitions.hex_6d.hex_cd.Def_KurodaLBA_ExitLang
-- name    : KurodaLBA_ExitLang
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:12.884547+00:00
-- url     : https://prove2.me/theorems/6dcd20df-198f-5899-a30f-3a66429217d2
-- title:
--   Section 2: the languages L(M, D, Σ′) and L(M, ω)
-- statement:
--   For a linear-bounded automaton $M$ and a set $\Sigma'$ of its states, $L(M,D,\Sigma')$ ($D=L$ or $R$) is the set of inputs $x$ for which some computation of $M$ stops off the left end ($D=L$) or off the right end ($D=R$) of the tape in a state of $\Sigma'$. $L(M,\omega)$ is the set of inputs on which $M$ possibly never stops (some computation is infinite).
-- source:
--   Kuroda, Inform. Control 7 (1964), Section 2, p. 214

import Mathlib
import Definitions.hex_1d.hex_43.Def_KurodaLBA_LBA

/-!
The languages `L(M, D, Σ')` and `L(M, ω)` of Kuroda, Inform. Control 7 (1964), Section 2,
p. 214.
-/

namespace KurodaLBA

variable {Γ : Type}

/-- `L(M, D, Σ')` (p. 214): the strings `x` such that, given `x` as input, some computation of
`M` stops off the left end (`D = L`) or off the right end (`D = R`) of the tape in a state of
`Σ'` (the argument `Sig`). -/
def LBA.exitLang (M : LBA Γ) (D : Side) (Sig : Set M.Q) : Language Γ :=
  {x | ∃ c, M.Reaches x c ∧ ∃ s ∈ Sig, M.ExitsOff c D s}

/-- `L(M, ω)` (p. 214): the strings `x` such that, given `x` as input, `M` possibly never
stops. -/
def LBA.omegaLang (M : LBA Γ) : Language Γ :=
  {x | M.RunsForever x}

end KurodaLBA


