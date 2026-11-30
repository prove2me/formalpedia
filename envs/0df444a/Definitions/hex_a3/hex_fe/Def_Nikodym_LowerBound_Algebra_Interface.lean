-- Prove2me | Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
-- name    : Nikodym_LowerBound_Algebra_Interface
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T12:11:09.443985+00:00
-- url     : https://prove2.me/theorems/a3fe4a37-8135-554f-9892-cf7fd3b08776
-- title:
--   Interface
-- statement:
--   Definitions and structural lemmas for Interface, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Algebra/Interface.lean

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
set_option autoImplicit true
namespace Nikodym.LowerBound
open Polynomial Filter
variable {K : Type*} [Field K] {d : ℕ}
section QuotDim
noncomputable def quotDim (I : Ideal (MvPolynomial (Fin d) K)) : ℕ :=
  ((ringKrullDim (MvPolynomial (Fin d) K ⧸ I)).unbotD 0).toNat
end QuotDim
section Degree
open scoped Classical in
/-- Blueprint A03: the eventual polynomial of a function `h : ℕ → ℕ`, i.e. the unique
`p : ℚ[X]` with `h t = p.eval t` for all large `t` (junk `0` if none exists). -/
noncomputable def evPoly (h : ℕ → ℕ) : Polynomial ℚ :=
  if hp : ∃ p : Polynomial ℚ, ∀ᶠ t : ℕ in atTop, (h t : ℚ) = p.eval (t : ℚ) then hp.choose
  else 0
noncomputable def affineHilbertPoly (I : Ideal (MvPolynomial (Fin d) K)) : Polynomial ℚ :=
  evPoly (hilbert I)
noncomputable def degree (I : Ideal (MvPolynomial (Fin d) K)) : ℕ :=
  ⌊(affineHilbertPoly I).leadingCoeff * ((affineHilbertPoly I).natDegree.factorial : ℚ)⌋₊
noncomputable def choosePoly (d : ℕ) : Polynomial ℚ :=
  C ((d.factorial : ℚ)⁻¹) * (ascPochhammer ℚ d).comp (X + 1)
end Degree
structure AlgebraInterface (K : Type*) [Field K] (d : ℕ) : Prop where
  /-- Blueprint A08: the uniform Hilbert upper bound `H_I(t) ≤ Δ (t + k).choose k` for a prime `I`
  of quotient dimension `k` and degree `Δ`. -/
  hilbert_le_degree_mul_choose : ∀ (I : Ideal (MvPolynomial (Fin d) K)), I.IsPrime → ∀ t : ℕ,
    hilbert I t ≤ degree I * (t + quotDim I).choose (quotDim I)
  /-- Blueprint J02: the local jet minimum `j_{I,x}(r) ≥ (r + k - 1).choose k` for a prime `I` of
  quotient dimension `k` and a rational point `x` on `I`. -/
  choose_le_jetDim : ∀ (I : Ideal (MvPolynomial (Fin d) K)), I.IsPrime → ∀ x : Fin d → K,
    I ≤ pointIdeal x → ∀ r : ℕ, 1 ≤ r → (r + quotDim I - 1).choose (quotDim I) ≤ jetDim I x r
  /-- Blueprint B03: the affine proper cut. Cutting a prime `I` of quotient dimension `k ≥ 2` by a
  polynomial `g ∉ I` of degree at most `T` with `I + (g) ≠ P_d` produces finitely many primes of
  quotient dimension `k - 1` and positive degree, of total degree at most `T · deg I`, such that
  every prime containing `I + (g)` contains one of them. -/
  proper_cut : ∀ (I : Ideal (MvPolynomial (Fin d) K)), I.IsPrime → 2 ≤ quotDim I →
    ∀ (g : MvPolynomial (Fin d) K) (T : ℕ), g ∉ I → g.totalDegree ≤ T → I ⊔ Ideal.span {g} ≠ ⊤ →
    ∃ S : Finset (Ideal (MvPolynomial (Fin d) K)),
      (∀ J ∈ S, J.IsPrime) ∧ (∀ J ∈ S, I ⊔ Ideal.span {g} ≤ J) ∧
      (∀ J ∈ S, quotDim J + 1 = quotDim I) ∧ (∀ J ∈ S, 0 < degree J) ∧
      (∑ J ∈ S, degree J) ≤ T * degree I ∧
      (∀ Q : Ideal (MvPolynomial (Fin d) K), Q.IsPrime → I ⊔ Ideal.span {g} ≤ Q → ∃ J ∈ S, J ≤ Q)
  /-- Blueprint C08, algebraic part: a curve containing a line is that line. This field is
  redundant: it is proved unconditionally as `eq_lineIdeal_of_le_of_quotDim_le_one` (via
  `quotDim_lt_of_lt` and `quotDim_lineIdeal`), and `AlgebraInterface.mk'` builds the structure
  without it. It is kept for compatibility with the blueprint node list. -/
  eq_lineIdeal_of_quotDim_eq_one : ∀ (I : Ideal (MvPolynomial (Fin d) K)), I.IsPrime →
    quotDim I = 1 → ∀ b v : Fin d → K, v ≠ 0 → I ≤ lineIdeal b v → I = lineIdeal b v
namespace AlgebraInterface
variable (K)
variable {K}
end AlgebraInterface
end Nikodym.LowerBound


