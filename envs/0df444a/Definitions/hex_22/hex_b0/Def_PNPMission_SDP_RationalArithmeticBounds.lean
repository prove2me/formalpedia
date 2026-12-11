-- Prove2me | Definitions.hex_22.hex_b0.Def_PNPMission_SDP_RationalArithmeticBounds
-- name    : PNPMission_SDP_RationalArithmeticBounds
-- status  : Definition
-- author  : @intro_user0204
-- created : 2026-12-11T12:17:06.965929+00:00
-- url     : https://prove2.me/theorems/22b0e2d6-579d-59c2-828c-9795ee337f85
-- title:
--   Polynomial bit budgets for one rational ellipsoid cut step
-- statement:
--   The module introduces four explicit polynomial bit budgets for one step of the rational central-cut transition of the ellipsoid method in dimension $k$. They are pure integer-valued functions of the dimensions and of the input encoding lengths, and they are the exponents appearing in the one-step arithmetic-size theorem for the transition.
--
--   $\mathrm{stepMatrixBits}(k,G) = k(2G+1) + 2G + 60k + 59$ bounds the numerator and denominator exponent of every entry of the rational step matrix $M(g) = \gamma\,(\alpha\,I + (\beta-\alpha)\,P(g))$, where $P(g) = (g^{T}g)^{-1}\,g\,g^{T}$ is the rank-one projector on the normal $g$ and $G$ bounds the encoding size of the entries of $g$.
--
--   $\mathrm{stepShiftBits}(k,G) = 6k(2G+1) + 5k + G + 20$ bounds the same exponent for every coordinate of the rational step shift $s(g) = -\bigl((k+1)/\mathrm{normUpper}(g)\bigr)\,g$, where $\mathrm{normUpper}(g)$ is the rational upper approximation of $\lVert g\rVert$ produced by the integer square-root construction.
--
--   $\mathrm{nextFactorBits}(k,A,B) = k\bigl(B + \mathrm{stepMatrixBits}(k,\,k(A+B+1)) + 1\bigr)$ bounds the exponent for every entry of the next quadratic form $L' = L\,M(aL)$, given that the step vector $a$ has encoding length at most $A$ and the current form $L$ at most $B$; the intermediate vector $aL$ is itself bounded by $k(A+B+1)$.
--
--   $\mathrm{nextCenterBits}(k,A,B,C) = C + k\bigl(B + \mathrm{stepShiftBits}(k,\,k(A+B+1)) + 1\bigr) + 1$ bounds the exponent for every coordinate of the next centre $c' = c + L\,s(aL)$, given additionally that the centre $c$ has encoding length at most $C$.
--
--   The notion of "encoding length at most $B$" used in the theorems is the mission encoding of a rational $q$ (sign, binary digits of $\lvert q.\mathrm{num}\rvert$, binary digits of $q.\mathrm{den}$), which is equivalent to the pair of bounds $q.\mathrm{num}.\mathrm{natAbs}\le 2^{B}$ and $q.\mathrm{den}\le 2^{B}$ up to a linear factor. These budgets are one-step quantities only; no iteration, runtime or machine claim is attached to them.
-- source:
--   Prove2me mission P_vs_NP_from_MAX-XOROR_gap_hardness — intermediate rational bit growth obligation of the SDP ellipsoid solver, https://prove2.me/missions/P_vs_NP_from_MAX-XOROR_gap_hardness; budget definitions stepMatrixBits, stepShiftBits, nextFactorBits, nextCenterBits from github.com/frankvegadelgado/pnp, branch p-versus-np, commit 4511858, files prove2me/mission_goal/Theorems/Lemmas/RationalArithmeticBounds.lean and prove2me/mission_goal/Theorems/Lemmas/EllipsoidCutArithmeticSize.lean.

/-
Polynomial bit budgets for one step of the rational central-cut transition of the
ellipsoid method. These are the exponents used in the one-step arithmetic-size
statement `PNPMission.sdp_cut_arithmetic_bits`; they are budgets only, and no
iteration, runtime or machine claim is made here.
-/
import Mathlib
import Definitions.hex_3d.hex_9e.Def_PNPMission_SDP_SdpEncodingBounds
import Definitions.hex_6c.hex_79.Def_PNPMission_SDP_RationalEllipsoidIteration

namespace PNPMission.RationalArithmeticBounds

/-- Exponent budget for every entry of the rational step matrix `rationalStepMatrix g`,
where `G` bounds the encoding size of the entries of the normal `g`. -/
def stepMatrixBits (k G : ℕ) := k*(2*G+1)+2*G+60*k+59

/-- Exponent budget for every entry of the rational step shift `rationalStepShift g`,
where `G` bounds the encoding size of the entries of the normal `g`. -/
def stepShiftBits (k G : ℕ) := 6*(k*(2*G+1))+5*k+G+20

/-- Exponent budget for every entry of the next quadratic form `rationalNextMatrix a L`,
where `A` bounds the step vector `a` and `B` the current form `L`. -/
def nextFactorBits (k A B : ℕ) := k*(B+stepMatrixBits k (k*(A+B+1))+1)

/-- Exponent budget for every coordinate of the next centre `rationalNextCenter c a L`,
where `C` bounds the centre `c`, `A` the step vector `a` and `B` the current form `L`. -/
def nextCenterBits (k A B C : ℕ) := C+k*(B+stepShiftBits k (k*(A+B+1))+1)+1

end PNPMission.RationalArithmeticBounds


