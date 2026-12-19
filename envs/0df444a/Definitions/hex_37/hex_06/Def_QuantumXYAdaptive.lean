-- Prove2me | Definitions.hex_37.hex_06.Def_QuantumXYAdaptive
-- name    : QuantumXYAdaptive
-- status  : Definition
-- author  : @alingalatan
-- created : 2026-12-18T19:37:46.973186+00:00
-- url     : https://prove2.me/theorems/37066a9f-e9e0-58cc-9743-cff38a7a61d4
-- title:
--   Adaptive two-qubit amplitudes for the XY interaction
-- statement:
--   For a profile $k\in\{0,\ldots,269\}$ put $u=k/1000$ and $\ell=2u^2/(1+u^2)$. Given directions $z,w\in\mathbb C$, set $D=-\operatorname{Re}(\overline z w)$. For $b\in\{u,u/2,0\}$ define
--   $$
--   p_b=(1-\ell)\frac{1+b^2}{1-b^2},\qquad
--   g_b(D)=p_b\frac{2b}{1+b^2}|D|+(1-p_b)(2-D).
--   $$
--   Choose the largest $b$ maximizing $g_b(D)$ and write $G_k(D)$ for the maximum. Set $t=b$ if $D\ge0$ and $t=-b$ otherwise. With $r=\sqrt{zw}$ the principal complex square root, set
--   $$
--   a=\sqrt{\frac{p_b}{4(1+b^2)}},\qquad
--   A=a(1-t),\quad B=a(1+t),\quad C=\sqrt{(1-p_b)/2}.
--   $$
--   The four amplitudes in binary order are $(A,Bw+Cr,Bz-Cr,Azw)$. These formulas define the adaptive pair in §2.2 of [Galatan, v2](https://doi.org/10.5281/zenodo.25395811).
-- source:
--   https://github.com/agalatan/grothendieck-lean/blob/2decf449377343afd36c916ceda629c9c2805a48/quantum-xy/QuantumXY/EnhancedPair.lean#L11-L121

import Mathlib.Analysis.RCLike.Sqrt

/-! A matched two-qubit state with fixed one-site polarizations and an adaptive internal
reward. These definitions are from Galatan, Beyond 5/7 for the quantum XY Hamiltonian,
§2.2 (2026, v2), doi 10.5281/zenodo.25395811. -/

noncomputable section
namespace QuantumXY.Adaptive
open scoped ComplexConjugate

def lossK (k : Fin 270) : ℝ := 2*(k.val:ℝ)^2/(1000000+(k.val:ℝ)^2)
def boostK (k : Fin 270) : ℝ := 2000*(k.val:ℝ)/(1000000+(k.val:ℝ)^2)

def mixRate (k : Fin 270) (b : ℝ) : ℝ := (1-lossK k) * (1+b^2)/(1-b^2)
def mixGain (k : Fin 270) (b D : ℝ) : ℝ :=
  mixRate k b*(2*b/(1+b^2))*|D|+(1-mixRate k b)*(2-D)
def tentGain (k : Fin 270) (D : ℝ) : ℝ :=
  max (boostK k*|D|) (max (mixGain k ((k.val:ℝ)/2000) D) (mixGain k 0 D))

/-- Entries in computational basis order, with the first bit indexing the left site. -/
def block (a b c : ℝ) (z w : ℂ) : Bool → Bool → ℂ
  | false, false => a
  | false, true => b*w + c*Complex.sqrt (z*w)
  | true, false => b*z - c*Complex.sqrt (z*w)
  | true, true => a*(z*w)

/-- Select the largest exact internal reward, breaking ties in decreasing order of b. -/
def choose (k : Fin 270) (D : ℝ) : ℝ :=
  if max (mixGain k ((k.val:ℝ)/2000) D) (mixGain k 0 D) ≤ boostK k*|D| then
    (k.val:ℝ)/1000
  else if mixGain k 0 D ≤ mixGain k ((k.val:ℝ)/2000) D then
    (k.val:ℝ)/2000
  else 0

def base (k : Fin 270) (b : ℝ) : ℝ := √(mixRate k b/(4*(1+b^2)))
def signed (b D : ℝ) : ℝ := if 0 ≤ D then b else -b
def lo (k : Fin 270) (b D : ℝ) : ℝ := base k b * (1-signed b D)
def hi (k : Fin 270) (b D : ℝ) : ℝ := base k b * (1+signed b D)
def anti (k : Fin 270) (b : ℝ) : ℝ := √((1-mixRate k b)/2)

/-- A normalized coherent superposition with common contraction on both sites. -/
def pair (k : Fin 270) (z w : ℂ) : Bool → Bool → ℂ :=
  let D := -(conj z*w).re
  let t := choose k D
  block (lo k t D) (hi k t D) (anti k t) z w

end QuantumXY.Adaptive


