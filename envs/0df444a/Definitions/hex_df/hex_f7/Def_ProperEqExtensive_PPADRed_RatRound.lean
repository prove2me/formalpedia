-- Prove2me | Definitions.hex_df.hex_f7.Def_ProperEqExtensive_PPADRed_RatRound
-- name    : ProperEqExtensive_PPADRed_RatRound
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T08:15:50.109551+00:00
-- url     : https://prove2.me/theorems/dff7329d-7036-5dd2-83b8-ab272e5ce845
-- title:
--   Rational rounding via continued-fraction convergents
-- statement:
--   Rational rounding by continued fractions.
--
--   For a rational number $r$, let $c_0(r), c_1(r), \dots$ be the convergents of its regular continued fraction expansion:
--
--   $$c_0(r) = \lfloor r \rfloor, \qquad c_{n+1}(r) = \lfloor r \rfloor + \frac{1}{c_n\big(1/\{r\}\big)},$$
--
--   where $\{r\} = r - \lfloor r\rfloor$. The list `qconvs f r` contains the convergents $c_0(r), c_1(r), \dots$. It stops as soon as the fractional part vanishes, since $r$ is then an integer, and it stops in any case after at most $f+1$ entries.
--
--   Given $r \in \mathbb{Q}$ and a bound $H \in \mathbb{N}$, $\operatorname{ratRound}(r, H)$ is the convergent $c$ of $r$ that
--
--   1. has reduced denominator at most $H$, and
--   2. minimises $|c - r|$ among those (ties go to the earliest).
--
--   If there is no such convergent, the value is $0$. The fuel is $f = \operatorname{den}(r)$, which always suffices because the denominators strictly decrease along the expansion. The expansion itself has $O(\log \operatorname{den}(r))$ steps.
--
--   This is the rational reconstruction step used to recover an exact rational point with bounded denominators from a very close rational approximation: by Legendre's theorem, any fraction $b$ with $\operatorname{den}(b)\le H$ and $|b-r|<1/(2H^2)$ is a convergent of $r$, and then $\operatorname{ratRound}(r,H) = b$.
-- source:
--   Standard continued-fraction rational reconstruction (Legendre's theorem; cf. Grötschel–Lovász–Schrijver, Sec. 5.1). Used for arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Theorem 5.7 (2), PPAD membership: exact limit point recovery.

import Mathlib

namespace ProperEqExtensive.PPADRed

def qconvs : ℕ → ℚ → List ℚ
  | 0, r => [(⌊r⌋ : ℚ)]
  | f + 1, r =>
    if Int.fract r = 0 then [(⌊r⌋ : ℚ)]
    else (⌊r⌋ : ℚ) :: (qconvs f (Int.fract r)⁻¹).map (fun c => (⌊r⌋ : ℚ) + c⁻¹)

def closestTo (r : ℚ) : List ℚ → ℚ
  | [] => 0
  | c :: cs => cs.foldl (fun best d => if |d - r| < |best - r| then d else best) c

def ratRound (r : ℚ) (H : ℕ) : ℚ :=
  closestTo r ((qconvs r.den r).filter (fun c => decide (c.den ≤ H)))

end ProperEqExtensive.PPADRed


