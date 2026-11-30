-- Prove2me | Definitions.hex_95.hex_02.Def_RSLDCap1
-- name    : RSLDCap1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T04:36:43.417763+00:00
-- url     : https://prove2.me/theorems/95020b3a-e7b2-5c04-a102-45c74998eef5
-- title:
--   RS list decoding library, part 1
-- statement:
--   Part 1 of a library formalizing the interpolation step (Section 3) of the capacity-achieving list decoder for Reed–Solomon codes.
--
--   This part fixes the basic objects. Let $q$ be a prime, $\mathbb F_q=\mathbb Z/q$, and $d\ge 1$ the order of the differential equation.
--
--   1. **Parameters.** For rates $\varepsilon,\theta\in(0,1)$ and block length $n$: the multiplicity $m=d^3$, the agreement threshold $A=\lceil\varepsilon n\rceil$, the dimension $K=\lfloor(1-\theta)\varepsilon n\rfloor$ and the degree budget $B=\lceil mA/(K-1)\rceil$, together with the weight and higher-jet budgets of the interpolation space, and the elementary arithmetic facts about them.
--   2. **Hasse derivatives and Reed–Solomon codes.** The $l$-th Hasse derivative $P^{[l]}$ of a univariate polynomial and the message polynomials of dimension $K$.
--   3. **Differential polynomials.** Polynomials $Q(X,Y_0,\dots,Y_d)\in\mathbb F_q[X,Y_0,\dots,Y_d]$ and the differential specialization
--   $$Q(X,P,P^{[1]},\dots,P^{[d]})\in\mathbb F_q[X].$$
--   4. **The interpolation space** of differential polynomials with bounded $X$-degree, $Y$-degree, anisotropic weight and higher-jet degree.
--
--   The later parts build on these definitions; all statements are proved, without additional axioms.
-- source:
--   Brakensiek–Chen–Putterman–Zhang–Zheng, Algorithmic list decoding of Reed–Solomon codes up to capacity (STOC 2027 submission #565), Section 3 (Lemmas 3.1–3.12, Proposition 3.13), pp. 13–26

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Sym.Card
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Data.Finsupp.Order
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finsupp.SMul
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots

section
namespace RSListDecoding

noncomputable def derivativeOrder (ε θ : ℝ) : ℕ :=
  ⌈ε ^ (-3 / θ)⌉₊

def multiplicityAt (d : ℕ) : ℕ := d ^ 3

noncomputable def multiplicity (ε θ : ℝ) : ℕ :=
  derivativeOrder ε θ ^ 3

noncomputable def agreementThreshold (ε : ℝ) (n : ℕ) : ℕ :=
  ⌈ε * n⌉₊

noncomputable def ambientDimension (ε θ : ℝ) (n : ℕ) : ℕ :=
  ⌊(1 - θ) * ε * n⌋₊

noncomputable def interpolationDegreeBudgetAt
    (d : ℕ) (ε θ : ℝ) (n : ℕ) : ℕ :=
  ⌈(((multiplicityAt d * agreementThreshold ε n : ℕ) : ℝ) /
      ((ambientDimension ε θ n - 1 : ℕ) : ℝ))⌉₊

noncomputable def interpolationDegreeBudget (ε θ : ℝ) (n : ℕ) : ℕ :=
  ⌈(((multiplicity ε θ * agreementThreshold ε n : ℕ) : ℝ) /
      ((ambientDimension ε θ n - 1 : ℕ) : ℝ))⌉₊

noncomputable def interpolationWeightBudgetAt (θ : ℝ) (d : ℕ) : ℕ :=
  ⌊((1 + θ / 2) * (d : ℝ) * (multiplicityAt d : ℝ)) /
      (1 + Real.log (d : ℝ))⌋₊

noncomputable def interpolationWeightBudget (ε θ : ℝ) : ℕ :=
  ⌊((1 + θ / 2) * (derivativeOrder ε θ : ℝ) *
      (multiplicity ε θ : ℝ)) /
      (1 + Real.log (derivativeOrder ε θ : ℝ))⌋₊

noncomputable def higherJetDegreeBudgetAt (θ : ℝ) (d : ℕ) : ℕ :=
  ⌊(1 + 3 * θ / 4) * (multiplicityAt d : ℝ)⌋₊

noncomputable def higherJetDegreeBudget (ε θ : ℝ) : ℕ :=
  ⌊(1 + 3 * θ / 4) * (multiplicity ε θ : ℝ)⌋₊

noncomputable def interpolationBoxWidthAt (θ : ℝ) (d : ℕ) : ℕ :=
  ⌊θ * (multiplicityAt d : ℝ) / 16⌋₊

noncomputable def interpolationBoxWidth (ε θ : ℝ) : ℕ :=
  ⌊θ * (multiplicity ε θ : ℝ) / 16⌋₊

def publicListBoundAt (q d : ℕ) : ℕ :=
  q ^ (4 * d + 6)

noncomputable def publicListBound (q : ℕ) (ε θ : ℝ) : ℕ :=
  q ^ (4 * derivativeOrder ε θ + 6)

end RSListDecoding
end

section
namespace RSListDecoding

theorem exists_derivativeOrderThreshold_for_boxWidth
    {θ : ℝ} (hθ : 0 < θ) :
    ∃ D : ℕ, ∀ d : ℕ, D ≤ d →
      2 ≤ θ * ((d ^ 3 : ℕ) : ℝ) / 16 := by
  refine ⟨⌈32 / θ⌉₊, ?_⟩
  intro d hd
  have hthreshold_pos : 0 < ⌈32 / θ⌉₊ := by
    rw [Nat.ceil_pos]
    positivity
  have hd_pos : 0 < d := lt_of_lt_of_le hthreshold_pos hd
  have hd_one : (1 : ℝ) ≤ d := by
    exact_mod_cast (Nat.succ_le_iff.mpr hd_pos)
  have hceil : 32 / θ ≤ ((⌈32 / θ⌉₊ : ℕ) : ℝ) :=
    Nat.le_ceil (32 / θ)
  have hd_real : 32 / θ ≤ (d : ℝ) := by
    exact hceil.trans (by exact_mod_cast hd)
  have hlinear : 32 ≤ θ * (d : ℝ) := by
    have := (div_le_iff₀ hθ).mp hd_real
    nlinarith
  have hfactor :
      0 ≤ (d : ℝ) * ((d : ℝ) - 1) * ((d : ℝ) + 1) := by
    positivity
  have hcube : (d : ℝ) ≤ (d : ℝ) ^ 3 := by
    nlinarith [hfactor]
  have hscaled : 32 ≤ θ * (d : ℝ) ^ 3 :=
    hlinear.trans (mul_le_mul_of_nonneg_left hcube hθ.le)
  apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 16)).2
  norm_num
  exact hscaled

end RSListDecoding
end

section
namespace RSListDecoding

theorem agreementThreshold_le_iff (ε : ℝ) (n A : ℕ) :
    agreementThreshold ε n ≤ A ↔ ε * (n : ℝ) ≤ (A : ℝ) := by
  simp [agreementThreshold]

theorem le_agreementThreshold (ε : ℝ) (n : ℕ) :
    ε * (n : ℝ) ≤ agreementThreshold ε n := by
  simpa [agreementThreshold] using
    (Nat.le_ceil (ε * (n : ℝ)))

theorem agreementThreshold_pos {ε : ℝ} {n : ℕ} (hε : 0 < ε) (hn : 0 < n) :
    0 < agreementThreshold ε n := by
  rw [agreementThreshold, Nat.ceil_pos]
  positivity

theorem derivativeOrder_pos {ε : ℝ} (θ : ℝ) (hε : 0 < ε) :
    0 < derivativeOrder ε θ := by
  rw [derivativeOrder, Nat.ceil_pos]
  exact Real.rpow_pos_of_pos hε _

theorem multiplicity_pos {ε : ℝ} (θ : ℝ) (hε : 0 < ε) :
    0 < multiplicity ε θ := by
  exact pow_pos (derivativeOrder_pos θ hε) _

theorem ambientDimension_lt_blockLength {ε θ : ℝ} {n : ℕ}
    (hε : 0 < ε) (hε₁ : ε < 1) (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hn : 0 < n) :
    ambientDimension ε θ n < n := by
  have hθfactor_nonneg : 0 ≤ 1 - θ := by linarith
  have hfactor_lt : (1 - θ) * ε < 1 :=
    mul_lt_one_of_nonneg_of_lt_one_right (by linarith) hε.le hε₁
  have hnℝ : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [ambientDimension, Nat.floor_lt]
  · simpa using mul_lt_mul_of_pos_right hfactor_lt hnℝ
  · positivity

theorem le_ambientDimension_iff {ε θ : ℝ} {n k : ℕ}
    (hε : 0 ≤ ε) (hθ : θ ≤ 1) :
    k ≤ ambientDimension ε θ n ↔
      (k : ℝ) ≤ (1 - θ) * ε * (n : ℝ) := by
  rw [ambientDimension, Nat.le_floor_iff]
  positivity

theorem interpolationDenominator_pos {ε θ : ℝ} {n : ℕ}
    (hε : 0 < ε)
    (hdK : derivativeOrder ε θ < ambientDimension ε θ n) :
    0 < ambientDimension ε θ n - 1 := by
  have hK : 1 < ambientDimension ε θ n :=
    lt_of_le_of_lt (derivativeOrder_pos θ hε) hdK
  omega

theorem interpolationDegreeBudget_pos {ε θ : ℝ} {n : ℕ}
    (hε : 0 < ε) (hn : 0 < n)
    (hdK : derivativeOrder ε θ < ambientDimension ε θ n) :
    0 < interpolationDegreeBudget ε θ n := by
  rw [interpolationDegreeBudget, Nat.ceil_pos]
  apply div_pos
  · exact_mod_cast Nat.mul_pos (multiplicity_pos θ hε)
      (agreementThreshold_pos hε hn)
  · exact_mod_cast interpolationDenominator_pos hε hdK

theorem multiplicity_mul_agreementThreshold_le_budget_mul_denominator
    {ε θ : ℝ} {n : ℕ} (hε : 0 < ε)
    (hdK : derivativeOrder ε θ < ambientDimension ε θ n) :
    multiplicity ε θ * agreementThreshold ε n ≤
      interpolationDegreeBudget ε θ n * (ambientDimension ε θ n - 1) := by
  have hdenNat : 0 < ambientDimension ε θ n - 1 :=
    interpolationDenominator_pos hε hdK
  have hdenReal : 0 < ((ambientDimension ε θ n - 1 : ℕ) : ℝ) := by
    exact_mod_cast hdenNat
  have hceil :
      (((multiplicity ε θ * agreementThreshold ε n : ℕ) : ℝ) /
          ((ambientDimension ε θ n - 1 : ℕ) : ℝ)) ≤
        (interpolationDegreeBudget ε θ n : ℝ) := by
    simpa [interpolationDegreeBudget] using
      Nat.le_ceil
        (((multiplicity ε θ * agreementThreshold ε n : ℕ) : ℝ) /
          ((ambientDimension ε θ n - 1 : ℕ) : ℝ))
  have hreal :
      ((multiplicity ε θ * agreementThreshold ε n : ℕ) : ℝ) ≤
        (interpolationDegreeBudget ε θ n : ℝ) *
          ((ambientDimension ε θ n - 1 : ℕ) : ℝ) :=
    (div_le_iff₀ hdenReal).mp hceil
  exact_mod_cast hreal

theorem interpolationDegreeBudget_le_multiplicity_mul_agreementThreshold
    {ε θ : ℝ} {n : ℕ} (hε : 0 < ε)
    (hdK : derivativeOrder ε θ < ambientDimension ε θ n) :
    interpolationDegreeBudget ε θ n ≤
      multiplicity ε θ * agreementThreshold ε n := by
  rw [interpolationDegreeBudget, Nat.ceil_le]
  apply div_le_self
  · positivity
  · exact_mod_cast interpolationDenominator_pos hε hdK

theorem higherJetDegreeBudget_cast_le {ε θ : ℝ}
    (hθ : 0 ≤ θ) :
    (higherJetDegreeBudget ε θ : ℝ) ≤
      (1 + 3 * θ / 4) * (multiplicity ε θ : ℝ) := by
  rw [higherJetDegreeBudget]
  apply Nat.floor_le
  positivity

theorem interpolationBoxWidth_cast_le {ε θ : ℝ}
    (hθ : 0 ≤ θ) :
    (interpolationBoxWidth ε θ : ℝ) ≤
      θ * (multiplicity ε θ : ℝ) / 16 := by
  rw [interpolationBoxWidth]
  apply Nat.floor_le
  positivity

theorem higherJetDegreeBudget_add_three_boxWidth_cast_le
    {ε θ : ℝ} (hθ : 0 ≤ θ) :
    ((higherJetDegreeBudget ε θ + 3 * interpolationBoxWidth ε θ : ℕ) : ℝ) ≤
      (1 + 15 * θ / 16) * (multiplicity ε θ : ℝ) := by
  push_cast
  have hC := higherJetDegreeBudget_cast_le (ε := ε) hθ
  have hH := interpolationBoxWidth_cast_le (ε := ε) hθ
  nlinarith

theorem boxFamily_weightedBudget_lt
    {ε θ : ℝ} {n : ℕ}
    (hε : 0 < ε) (hθ : 0 < θ) (hθ₁ : θ < 1) (hn : 0 < n) :
    (ambientDimension ε θ n - 1) *
        (higherJetDegreeBudget ε θ + 3 * interpolationBoxWidth ε θ) <
      multiplicity ε θ * agreementThreshold ε n := by
  have hfactor : (1 - θ) * (1 + 15 * θ / 16) < 1 := by
    nlinarith [mul_pos hθ (sub_pos.mpr hθ₁)]
  have hm : 0 < (multiplicity ε θ : ℝ) := by
    exact_mod_cast multiplicity_pos θ hε
  have hn_real : 0 < (n : ℝ) := by exact_mod_cast hn
  have hxnonneg : 0 ≤ (1 - θ) * ε * (n : ℝ) := by positivity
  have hK : (ambientDimension ε θ n : ℝ) ≤
      (1 - θ) * ε * (n : ℝ) := by
    simpa [ambientDimension] using Nat.floor_le hxnonneg
  have hKsub : ((ambientDimension ε θ n - 1 : ℕ) : ℝ) ≤
      (1 - θ) * ε * (n : ℝ) := by
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hK
  have hcut :=
    higherJetDegreeBudget_add_three_boxWidth_cast_le (ε := ε) hθ.le
  norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcut
  have hcut_nonneg :
      0 ≤ (1 + 15 * θ / 16) * (multiplicity ε θ : ℝ) := by
    positivity
  have hmain :
      (((ambientDimension ε θ n - 1) *
        (higherJetDegreeBudget ε θ + 3 * interpolationBoxWidth ε θ) : ℕ) : ℝ) <
        (multiplicity ε θ : ℝ) * (ε * (n : ℝ)) := by
    push_cast
    calc
      ((ambientDimension ε θ n - 1 : ℕ) : ℝ) *
          ((higherJetDegreeBudget ε θ : ℝ) +
            3 * (interpolationBoxWidth ε θ : ℝ))
          ≤ ((ambientDimension ε θ n - 1 : ℕ) : ℝ) *
              ((1 + 15 * θ / 16) * (multiplicity ε θ : ℝ)) := by
                gcongr
      _ ≤ ((1 - θ) * ε * (n : ℝ)) *
              ((1 + 15 * θ / 16) * (multiplicity ε θ : ℝ)) := by
                gcongr
      _ = ((1 - θ) * (1 + 15 * θ / 16)) *
              ((multiplicity ε θ : ℝ) * (ε * (n : ℝ))) := by ring
      _ < 1 * ((multiplicity ε θ : ℝ) * (ε * (n : ℝ))) := by
            exact mul_lt_mul_of_pos_right hfactor (by positivity)
      _ = (multiplicity ε θ : ℝ) * (ε * (n : ℝ)) := by ring
  have hA : ε * (n : ℝ) ≤ (agreementThreshold ε n : ℝ) :=
    le_agreementThreshold ε n
  have hfinal :
      (((ambientDimension ε θ n - 1) *
        (higherJetDegreeBudget ε θ + 3 * interpolationBoxWidth ε θ) : ℕ) : ℝ) <
        ((multiplicity ε θ * agreementThreshold ε n : ℕ) : ℝ) := by
    norm_num only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at hmain ⊢
    exact hmain.trans_le (mul_le_mul_of_nonneg_left hA hm.le)
  exact_mod_cast hfinal

theorem le_interpolationDegreeBudget_of_mul_denominator_lt
    {ε θ : ℝ} {n t : ℕ} (hε : 0 < ε)
    (hdK : derivativeOrder ε θ < ambientDimension ε θ n)
    (ht : t * (ambientDimension ε θ n - 1) <
      multiplicity ε θ * agreementThreshold ε n) :
    t ≤ interpolationDegreeBudget ε θ n := by
  by_contra hnot
  have hBt : interpolationDegreeBudget ε θ n < t := Nat.lt_of_not_ge hnot
  have hden : 0 < ambientDimension ε θ n - 1 :=
    interpolationDenominator_pos hε hdK
  have hmul :
      interpolationDegreeBudget ε θ n * (ambientDimension ε θ n - 1) <
        t * (ambientDimension ε θ n - 1) :=
    Nat.mul_lt_mul_of_pos_right hBt hden
  have hbudget :=
    multiplicity_mul_agreementThreshold_le_budget_mul_denominator hε hdK
  exact (not_lt_of_ge hbudget) (hmul.trans ht)

theorem codeDimension_le_blockLength {ε θ : ℝ} {n k : ℕ}
    (hε : 0 < ε) (hε₁ : ε < 1) (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hn : 0 < n)
    (hkK : k ≤ ambientDimension ε θ n) :
    k ≤ n :=
  hkK.trans <| (ambientDimension_lt_blockLength hε hε₁ hθ hθ₁ hn).le

theorem sharpRootCount_le_publicBound {d K n q B : ℕ}
    (hdK : d < K) (hKn : K < n) (hnq : n ≤ q) (hBq : B < q) :
    B * (d + 1) * q ^ (4 * d + 4) ≤ q ^ (4 * d + 6) := by
  have hdq : d + 1 ≤ q := (Nat.succ_le_iff.mpr hdK).trans (hKn.le.trans hnq)
  calc
    B * (d + 1) * q ^ (4 * d + 4)
        ≤ (q * q) * q ^ (4 * d + 4) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul hBq.le hdq)
    _ = q ^ 2 * q ^ (4 * d + 4) := by rw [pow_two]
    _ = q ^ (2 + (4 * d + 4)) := (pow_add q 2 (4 * d + 4)).symm
    _ = q ^ (4 * d + 6) := by
      congr 1
      omega

end RSListDecoding
end

section
noncomputable section

namespace RSListDecoding

theorem multiplicityAt_pos {d : ℕ} (hd : 0 < d) :
    0 < multiplicityAt d := by
  simp [multiplicityAt, hd]

theorem blockLength_pos_of_order_lt_ambientDimension
    {ε θ : ℝ} {d n : ℕ}
    (hdK : d < ambientDimension ε θ n) :
    0 < n := by
  by_contra hn
  have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
  subst n
  simp [ambientDimension] at hdK

theorem interpolationDenominatorAt_pos
    {ε θ : ℝ} {d n : ℕ} (hd : 0 < d)
    (hdK : d < ambientDimension ε θ n) :
    0 < ambientDimension ε θ n - 1 := by
  have hK : 1 < ambientDimension ε θ n :=
    lt_of_le_of_lt hd hdK
  omega

theorem interpolationDegreeBudgetAt_pos
    {ε θ : ℝ} {d n : ℕ} (hε : 0 < ε) (hd : 0 < d) (hn : 0 < n)
    (hdK : d < ambientDimension ε θ n) :
    0 < interpolationDegreeBudgetAt d ε θ n := by
  rw [interpolationDegreeBudgetAt, Nat.ceil_pos]
  apply div_pos
  · exact_mod_cast Nat.mul_pos (multiplicityAt_pos hd)
      (agreementThreshold_pos hε hn)
  · exact_mod_cast interpolationDenominatorAt_pos hd hdK

theorem multiplicityAt_mul_agreementThreshold_le_budget_mul_denominator
    {ε θ : ℝ} {d n : ℕ} (hd : 0 < d)
    (hdK : d < ambientDimension ε θ n) :
    multiplicityAt d * agreementThreshold ε n ≤
      interpolationDegreeBudgetAt d ε θ n *
        (ambientDimension ε θ n - 1) := by
  have hdenNat : 0 < ambientDimension ε θ n - 1 :=
    interpolationDenominatorAt_pos hd hdK
  have hdenReal : 0 < ((ambientDimension ε θ n - 1 : ℕ) : ℝ) := by
    exact_mod_cast hdenNat
  have hceil :
      (((multiplicityAt d * agreementThreshold ε n : ℕ) : ℝ) /
          ((ambientDimension ε θ n - 1 : ℕ) : ℝ)) ≤
        (interpolationDegreeBudgetAt d ε θ n : ℝ) := by
    simpa [interpolationDegreeBudgetAt] using
      Nat.le_ceil
        (((multiplicityAt d * agreementThreshold ε n : ℕ) : ℝ) /
          ((ambientDimension ε θ n - 1 : ℕ) : ℝ))
  have hreal :
      ((multiplicityAt d * agreementThreshold ε n : ℕ) : ℝ) ≤
        (interpolationDegreeBudgetAt d ε θ n : ℝ) *
          ((ambientDimension ε θ n - 1 : ℕ) : ℝ) :=
    (div_le_iff₀ hdenReal).mp hceil
  exact_mod_cast hreal

theorem higherJetDegreeBudgetAt_cast_le {θ : ℝ} {d : ℕ}
    (hθ : 0 ≤ θ) :
    (higherJetDegreeBudgetAt θ d : ℝ) ≤
      (1 + 3 * θ / 4) * (multiplicityAt d : ℝ) := by
  rw [higherJetDegreeBudgetAt]
  apply Nat.floor_le
  positivity

theorem interpolationBoxWidthAt_cast_le {θ : ℝ} {d : ℕ}
    (hθ : 0 ≤ θ) :
    (interpolationBoxWidthAt θ d : ℝ) ≤
      θ * (multiplicityAt d : ℝ) / 16 := by
  rw [interpolationBoxWidthAt]
  apply Nat.floor_le
  positivity

theorem higherJetDegreeBudgetAt_add_three_boxWidthAt_cast_le
    {θ : ℝ} {d : ℕ} (hθ : 0 ≤ θ) :
    ((higherJetDegreeBudgetAt θ d +
        3 * interpolationBoxWidthAt θ d : ℕ) : ℝ) ≤
      (1 + 15 * θ / 16) * (multiplicityAt d : ℝ) := by
  push_cast
  have hC := higherJetDegreeBudgetAt_cast_le (d := d) hθ
  have hH := interpolationBoxWidthAt_cast_le (d := d) hθ
  nlinarith

theorem boxFamilyAt_weightedBudget_lt
    {ε θ : ℝ} {d n : ℕ}
    (hε : 0 < ε) (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hd : 0 < d) (hn : 0 < n) :
    (ambientDimension ε θ n - 1) *
        (higherJetDegreeBudgetAt θ d +
          3 * interpolationBoxWidthAt θ d) <
      multiplicityAt d * agreementThreshold ε n := by
  have hfactor : (1 - θ) * (1 + 15 * θ / 16) < 1 := by
    nlinarith [mul_pos hθ (sub_pos.mpr hθ₁)]
  have hm : 0 < (multiplicityAt d : ℝ) := by
    exact_mod_cast multiplicityAt_pos hd
  have hn_real : 0 < (n : ℝ) := by exact_mod_cast hn
  have hxnonneg : 0 ≤ (1 - θ) * ε * (n : ℝ) := by positivity
  have hK : (ambientDimension ε θ n : ℝ) ≤
      (1 - θ) * ε * (n : ℝ) := by
    simpa [ambientDimension] using Nat.floor_le hxnonneg
  have hKsub : ((ambientDimension ε θ n - 1 : ℕ) : ℝ) ≤
      (1 - θ) * ε * (n : ℝ) := by
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans hK
  have hcut :=
    higherJetDegreeBudgetAt_add_three_boxWidthAt_cast_le (d := d) hθ.le
  norm_num only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hcut
  have hmain :
      (((ambientDimension ε θ n - 1) *
        (higherJetDegreeBudgetAt θ d +
          3 * interpolationBoxWidthAt θ d) : ℕ) : ℝ) <
        (multiplicityAt d : ℝ) * (ε * (n : ℝ)) := by
    push_cast
    calc
      ((ambientDimension ε θ n - 1 : ℕ) : ℝ) *
          ((higherJetDegreeBudgetAt θ d : ℝ) +
            3 * (interpolationBoxWidthAt θ d : ℝ))
          ≤ ((ambientDimension ε θ n - 1 : ℕ) : ℝ) *
              ((1 + 15 * θ / 16) * (multiplicityAt d : ℝ)) := by
                gcongr
      _ ≤ ((1 - θ) * ε * (n : ℝ)) *
              ((1 + 15 * θ / 16) * (multiplicityAt d : ℝ)) := by
                gcongr
      _ = ((1 - θ) * (1 + 15 * θ / 16)) *
              ((multiplicityAt d : ℝ) * (ε * (n : ℝ))) := by ring
      _ < 1 * ((multiplicityAt d : ℝ) * (ε * (n : ℝ))) := by
            exact mul_lt_mul_of_pos_right hfactor (by positivity)
      _ = (multiplicityAt d : ℝ) * (ε * (n : ℝ)) := by ring
  have hA : ε * (n : ℝ) ≤ (agreementThreshold ε n : ℝ) :=
    le_agreementThreshold ε n
  have hfinal :
      (((ambientDimension ε θ n - 1) *
        (higherJetDegreeBudgetAt θ d +
          3 * interpolationBoxWidthAt θ d) : ℕ) : ℝ) <
        ((multiplicityAt d * agreementThreshold ε n : ℕ) : ℝ) := by
    norm_num only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at hmain ⊢
    exact hmain.trans_le (mul_le_mul_of_nonneg_left hA hm.le)
  exact_mod_cast hfinal

theorem le_interpolationDegreeBudgetAt_of_mul_denominator_lt
    {ε θ : ℝ} {d n t : ℕ} (hd : 0 < d)
    (hdK : d < ambientDimension ε θ n)
    (ht : t * (ambientDimension ε θ n - 1) <
      multiplicityAt d * agreementThreshold ε n) :
    t ≤ interpolationDegreeBudgetAt d ε θ n := by
  by_contra hnot
  have hBt : interpolationDegreeBudgetAt d ε θ n < t :=
    Nat.lt_of_not_ge hnot
  have hden : 0 < ambientDimension ε θ n - 1 :=
    interpolationDenominatorAt_pos hd hdK
  have hmul :
      interpolationDegreeBudgetAt d ε θ n *
          (ambientDimension ε θ n - 1) <
        t * (ambientDimension ε θ n - 1) :=
    Nat.mul_lt_mul_of_pos_right hBt hden
  have hbudget :=
    multiplicityAt_mul_agreementThreshold_le_budget_mul_denominator hd hdK
  exact (not_lt_of_ge hbudget) (hmul.trans ht)

theorem interpolationBoxWidthAt_le_multiplicityAt
    {θ : ℝ} {d : ℕ} (hθ : 0 < θ) (hθ₁ : θ < 1) :
    interpolationBoxWidthAt θ d ≤ multiplicityAt d := by
  have hH := interpolationBoxWidthAt_cast_le (d := d) hθ.le
  have hm : 0 ≤ (multiplicityAt d : ℝ) := by positivity
  have hθsixteen : θ / 16 ≤ 1 := by linarith
  have hreal :
      (interpolationBoxWidthAt θ d : ℝ) ≤
        (multiplicityAt d : ℝ) := by
    calc
      (interpolationBoxWidthAt θ d : ℝ) ≤
          θ * (multiplicityAt d : ℝ) / 16 := hH
      _ = (θ / 16) * (multiplicityAt d : ℝ) := by ring
      _ ≤ 1 * (multiplicityAt d : ℝ) :=
        mul_le_mul_of_nonneg_right hθsixteen hm
      _ = (multiplicityAt d : ℝ) := one_mul _
  exact_mod_cast hreal

theorem freeGlobalDimensionSlacks
    {ε θ : ℝ} {d n : ℕ}
    (hε : 0 < ε) (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hd : 0 < d) (hn : 0 < n)
    (hdK : d < ambientDimension ε θ n) :
    interpolationBoxWidthAt θ d ≤ multiplicityAt d ∧
      higherJetDegreeBudgetAt θ d + 2 * interpolationBoxWidthAt θ d ≤
        interpolationDegreeBudgetAt d ε θ n ∧
      (ambientDimension ε θ n - 1) *
          (higherJetDegreeBudgetAt θ d + 3 * interpolationBoxWidthAt θ d) ≤
        multiplicityAt d * agreementThreshold ε n := by
  have hweighted := boxFamilyAt_weightedBudget_lt hε hθ hθ₁ hd hn
  refine ⟨interpolationBoxWidthAt_le_multiplicityAt hθ hθ₁, ?_, hweighted.le⟩
  apply le_interpolationDegreeBudgetAt_of_mul_denominator_lt hd hdK
  calc
    (higherJetDegreeBudgetAt θ d + 2 * interpolationBoxWidthAt θ d) *
          (ambientDimension ε θ n - 1) =
        (ambientDimension ε θ n - 1) *
          (higherJetDegreeBudgetAt θ d + 2 * interpolationBoxWidthAt θ d) := by
            ac_rfl
    _ ≤ (ambientDimension ε θ n - 1) *
          (higherJetDegreeBudgetAt θ d + 3 * interpolationBoxWidthAt θ d) := by
            gcongr
            omega
    _ < multiplicityAt d * agreementThreshold ε n := hweighted

theorem half_interpolationBoxWidthAtTarget_le_cast
    {θ : ℝ} {d : ℕ}
    (hlarge : 2 ≤ θ * (multiplicityAt d : ℝ) / 16) :
    θ * (multiplicityAt d : ℝ) / 32 ≤
      (interpolationBoxWidthAt θ d : ℝ) := by
  have hfloor := Nat.div_two_lt_floor
    (a := θ * (multiplicityAt d : ℝ) / 16) (by linarith)
  rw [interpolationBoxWidthAt]
  calc
    θ * (multiplicityAt d : ℝ) / 32 =
        (θ * (multiplicityAt d : ℝ) / 16) / 2 := by ring
    _ ≤ (⌊θ * (multiplicityAt d : ℝ) / 16⌋₊ : ℝ) := hfloor.le

end RSListDecoding
end
end

section
namespace RSListDecoding

theorem two_le_derivativeOrder {ε θ : ℝ}
    (hε : 0 < ε) (hε₁ : ε < 1) (hθ : 0 < θ) :
    2 ≤ derivativeOrder ε θ := by
  have hexponent : -3 / θ < 0 :=
    div_neg_of_neg_of_pos (by norm_num) hθ
  have hpow : 1 < ε ^ (-3 / θ) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg hε hε₁ hexponent
  rw [derivativeOrder]
  have hpow' : ((1 : ℕ) : ℝ) < ε ^ (-3 / θ) := by
    simpa only [Nat.cast_one] using hpow
  exact Nat.succ_le_iff.mpr (Nat.lt_ceil.mpr hpow')

theorem blockLength_pos_of_derivativeOrder_lt_ambientDimension
    {ε θ : ℝ} {n : ℕ}
    (hdK : derivativeOrder ε θ < ambientDimension ε θ n) :
    0 < n := by
  by_contra hn
  have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
  subst n
  simp [ambientDimension] at hdK

theorem half_unroundedAmbient_le_ambientDimension_sub_one
    {ε θ : ℝ} {n : ℕ}
    (hε : 0 < ε) (hε₁ : ε < 1) (hθ : 0 < θ)
    (hdK : derivativeOrder ε θ < ambientDimension ε θ n) :
    ((1 - θ) * ε * (n : ℝ)) / 2 ≤
      ((ambientDimension ε θ n - 1 : ℕ) : ℝ) := by
  have hd2 : 2 ≤ derivativeOrder ε θ := two_le_derivativeOrder hε hε₁ hθ
  have hK3 : 3 ≤ ambientDimension ε θ n := by omega
  have hK1 : 1 ≤ ambientDimension ε θ n := hK3.trans' (by omega)
  have hround :
      (1 - θ) * ε * (n : ℝ) < (ambientDimension ε θ n : ℝ) + 1 := by
    simpa [ambientDimension] using
      (Nat.lt_floor_add_one ((1 - θ) * ε * (n : ℝ)))
  rw [Nat.cast_sub hK1]
  have hK3_real : (3 : ℝ) ≤ ambientDimension ε θ n := by exact_mod_cast hK3
  linarith

theorem half_rate_le_ambientDimension_sub_one_div
    {ε θ : ℝ} {n : ℕ}
    (hε : 0 < ε) (hε₁ : ε < 1) (hθ : 0 < θ)
    (hdK : derivativeOrder ε θ < ambientDimension ε θ n) :
    (1 - θ) * ε / 2 ≤
      ((ambientDimension ε θ n - 1 : ℕ) : ℝ) / (n : ℝ) := by
  have hn : 0 < n := blockLength_pos_of_derivativeOrder_lt_ambientDimension hdK
  have hn_real : 0 < (n : ℝ) := by exact_mod_cast hn
  rw [le_div_iff₀ hn_real]
  have hhalf :=
    half_unroundedAmbient_le_ambientDimension_sub_one hε hε₁ hθ hdK
  nlinarith

theorem epsilon_rpow_le_derivativeOrder_rpow
    {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) :
    ε ^ (-6 / (5 + θ)) ≤
      (derivativeOrder ε θ : ℝ) ^ (2 * θ / (5 + θ)) := by
  have hdenom : 0 < 5 + θ := by linarith
  have hexponent : 0 ≤ 2 * θ / (5 + θ) := by positivity
  have hceil : ε ^ (-3 / θ) ≤ (derivativeOrder ε θ : ℝ) := by
    simpa [derivativeOrder] using Nat.le_ceil (ε ^ (-3 / θ))
  have hmono := Real.rpow_le_rpow (Real.rpow_nonneg hε.le _) hceil hexponent
  calc
    ε ^ (-6 / (5 + θ)) =
        (ε ^ (-3 / θ)) ^ (2 * θ / (5 + θ)) := by
      rw [← Real.rpow_mul hε.le]
      congr 1
      field_simp
      ring
    _ ≤ (derivativeOrder ε θ : ℝ) ^ (2 * θ / (5 + θ)) := hmono

theorem one_lt_tradeoff_coefficient
    {ε θ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hsmall :
      ε < (θ ^ 3 * (1 - θ) / 768) ^ ((5 + θ) / (1 - θ))) :
    1 < (θ ^ 3 * (1 - θ) / 768) *
      ε ^ (-((1 - θ) / (5 + θ))) := by
  have hbase : 0 < θ ^ 3 * (1 - θ) / 768 := by positivity
  have hr : 0 < (1 - θ) / (5 + θ) := by positivity
  have hpowered := Real.rpow_lt_rpow hε.le hsmall hr
  have hcancel :
      ((5 + θ) / (1 - θ)) * ((1 - θ) / (5 + θ)) = (1 : ℝ) := by
    field_simp [ne_of_gt (sub_pos.mpr hθ₁), ne_of_gt (by linarith : 0 < 5 + θ)]
  rw [← Real.rpow_mul hbase.le, hcancel, Real.rpow_one] at hpowered
  have hinverse_pos : 0 < ε ^ (-((1 - θ) / (5 + θ))) :=
    Real.rpow_pos_of_pos hε _
  have hmul := mul_lt_mul_of_pos_right hpowered hinverse_pos
  calc
    1 = ε ^ ((1 - θ) / (5 + θ)) *
        ε ^ (-((1 - θ) / (5 + θ))) := by
      rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero]
    _ < (θ ^ 3 * (1 - θ) / 768) *
        ε ^ (-((1 - θ) / (5 + θ))) := hmul

theorem one_lt_interpolation_rank_coefficient
    {ε θ : ℝ} {n : ℕ}
    (hε : 0 < ε) (hε₁ : ε < 1) (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hsmall :
      ε < (θ ^ 3 * (1 - θ) / 768) ^ ((5 + θ) / (1 - θ)))
    (hdK : derivativeOrder ε θ < ambientDimension ε θ n) :
    1 < (θ ^ 3 / 384) *
      (((ambientDimension ε θ n - 1 : ℕ) : ℝ) / (n : ℝ)) *
      (derivativeOrder ε θ : ℝ) ^ (2 * θ / (5 + θ)) := by
  have hratio :=
    half_rate_le_ambientDimension_sub_one_div hε hε₁ hθ hdK
  have hpower := epsilon_rpow_le_derivativeOrder_rpow hε hθ
  have htrade := one_lt_tradeoff_coefficient hε hθ hθ₁ hsmall
  have hpowerProduct :
      ε ^ (-((1 - θ) / (5 + θ))) = ε * ε ^ (-6 / (5 + θ)) := by
    calc
      ε ^ (-((1 - θ) / (5 + θ))) =
          ε ^ ((1 : ℝ) + (-6 / (5 + θ))) := by
        congr 1
        field_simp [ne_of_gt (by linarith : 0 < 5 + θ)]
        ring
      _ = ε ^ (1 : ℝ) * ε ^ (-6 / (5 + θ)) :=
        Real.rpow_add hε _ _
      _ = ε * ε ^ (-6 / (5 + θ)) := by rw [Real.rpow_one]
  calc
    1 < (θ ^ 3 * (1 - θ) / 768) *
        ε ^ (-((1 - θ) / (5 + θ))) := htrade
    _ = (θ ^ 3 / 384) * ((1 - θ) * ε / 2) *
        ε ^ (-6 / (5 + θ)) := by
      rw [hpowerProduct]
      ring
    _ ≤ (θ ^ 3 / 384) *
        (((ambientDimension ε θ n - 1 : ℕ) : ℝ) / (n : ℝ)) *
        ε ^ (-6 / (5 + θ)) := by
      gcongr
    _ ≤ (θ ^ 3 / 384) *
        (((ambientDimension ε θ n - 1 : ℕ) : ℝ) / (n : ℝ)) *
        (derivativeOrder ε θ : ℝ) ^ (2 * θ / (5 + θ)) := by
      gcongr

theorem target_lt_interpolation_rank_coefficient
    {ε θ coefficient target : ℝ} {n : ℕ}
    (hε : 0 < ε) (hε₁ : ε < 1) (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hcoefficient : 0 < coefficient) (htarget : 0 < target)
    (hsmall :
      ε < (coefficient * (1 - θ) / (2 * target)) ^
        ((5 + θ) / (1 - θ)))
    (hdK : derivativeOrder ε θ < ambientDimension ε θ n) :
    target < coefficient *
      (((ambientDimension ε θ n - 1 : ℕ) : ℝ) / (n : ℝ)) *
      (derivativeOrder ε θ : ℝ) ^ (2 * θ / (5 + θ)) := by
  have hbase : 0 < coefficient * (1 - θ) / (2 * target) := by
    positivity
  have hr : 0 < (1 - θ) / (5 + θ) := by positivity
  have hpowered := Real.rpow_lt_rpow hε.le hsmall hr
  have hcancel :
      ((5 + θ) / (1 - θ)) * ((1 - θ) / (5 + θ)) = (1 : ℝ) := by
    field_simp [ne_of_gt (sub_pos.mpr hθ₁), ne_of_gt (by linarith : 0 < 5 + θ)]
  rw [← Real.rpow_mul hbase.le, hcancel, Real.rpow_one] at hpowered
  have hinverse_pos : 0 < ε ^ (-((1 - θ) / (5 + θ))) :=
    Real.rpow_pos_of_pos hε _
  have hscaled := mul_lt_mul_of_pos_right hpowered
    (mul_pos htarget hinverse_pos)
  have htrade :
      target < (coefficient * (1 - θ) / 2) *
        ε ^ (-((1 - θ) / (5 + θ))) := by
    calc
      target = target *
          (ε ^ ((1 - θ) / (5 + θ)) *
            ε ^ (-((1 - θ) / (5 + θ)))) := by
        rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero, mul_one]
      _ = ε ^ ((1 - θ) / (5 + θ)) *
          (target * ε ^ (-((1 - θ) / (5 + θ)))) := by ring
      _ < (coefficient * (1 - θ) / (2 * target)) *
          (target * ε ^ (-((1 - θ) / (5 + θ)))) := hscaled
      _ = target *
          ((coefficient * (1 - θ) / (2 * target)) *
            ε ^ (-((1 - θ) / (5 + θ)))) := by ring
      _ = (coefficient * (1 - θ) / 2) *
          ε ^ (-((1 - θ) / (5 + θ))) := by field_simp
  have hratio :=
    half_rate_le_ambientDimension_sub_one_div hε hε₁ hθ hdK
  have hpower := epsilon_rpow_le_derivativeOrder_rpow hε hθ
  have hpowerProduct :
      ε ^ (-((1 - θ) / (5 + θ))) = ε * ε ^ (-6 / (5 + θ)) := by
    calc
      ε ^ (-((1 - θ) / (5 + θ))) =
          ε ^ ((1 : ℝ) + (-6 / (5 + θ))) := by
        congr 1
        field_simp [ne_of_gt (by linarith : 0 < 5 + θ)]
        ring
      _ = ε ^ (1 : ℝ) * ε ^ (-6 / (5 + θ)) :=
        Real.rpow_add hε _ _
      _ = ε * ε ^ (-6 / (5 + θ)) := by rw [Real.rpow_one]
  calc
    target < (coefficient * (1 - θ) / 2) *
        ε ^ (-((1 - θ) / (5 + θ))) := htrade
    _ = coefficient * ((1 - θ) * ε / 2) *
        ε ^ (-6 / (5 + θ)) := by rw [hpowerProduct]; ring
    _ ≤ coefficient *
        (((ambientDimension ε θ n - 1 : ℕ) : ℝ) / (n : ℝ)) *
        ε ^ (-6 / (5 + θ)) := by gcongr
    _ ≤ coefficient *
        (((ambientDimension ε θ n - 1 : ℕ) : ℝ) / (n : ℝ)) *
        (derivativeOrder ε θ : ℝ) ^ (2 * θ / (5 + θ)) := by gcongr

end RSListDecoding
end

section
noncomputable section

namespace RSListDecoding

def shellExponent (θ : ℝ) : ℝ := (5 - θ) / (5 + θ)

def rankSavingExponent (θ : ℝ) : ℝ := 2 * θ / (5 + θ)

theorem shellExponent_add_rankSavingExponent {θ : ℝ}
    (hθ : 0 < θ) :
    shellExponent θ + rankSavingExponent θ = 1 := by
  unfold shellExponent rankSavingExponent
  field_simp [ne_of_gt (by linarith : 0 < 5 + θ)]
  ring

theorem contactEnvelope_scalar_lt_globalRectangle
    {θ : ℝ} {d K H R n : ℕ}
    (hθ : 0 < θ) (hd : 0 < d) (hn : 0 < n)
    (hH : θ * (d ^ 3 : ℕ) / 32 ≤ (H : ℝ))
    (hR : (R : ℝ) ≤ 2 * (d : ℝ) ^ shellExponent θ)
    (hcompare :
      1 < (θ ^ 3 / 262144) *
        (((K - 1 : ℕ) : ℝ) / (n : ℝ)) *
        (d : ℝ) ^ rankSavingExponent θ) :
    n * (4 * d ^ 8 * R) < (K - 1) * H ^ 3 := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hpowShell : 0 < (d : ℝ) ^ shellExponent θ :=
    Real.rpow_pos_of_pos hdR _
  have hmultPos :
      0 < 8 * (n : ℝ) * (d : ℝ) ^ 8 *
        (d : ℝ) ^ shellExponent θ := by positivity
  have hscaled := mul_lt_mul_of_pos_left hcompare hmultPos
  have hpowers :
      (d : ℝ) ^ shellExponent θ *
          (d : ℝ) ^ rankSavingExponent θ = (d : ℝ) := by
    rw [← Real.rpow_add hdR,
      shellExponent_add_rankSavingExponent hθ, Real.rpow_one]
  have hmiddle :
      8 * (n : ℝ) * (d : ℝ) ^ 8 *
          (d : ℝ) ^ shellExponent θ <
        ((K - 1 : ℕ) : ℝ) *
          (θ * ((d : ℝ) ^ 3) / 32) ^ 3 := by
    calc
      8 * (n : ℝ) * (d : ℝ) ^ 8 *
          (d : ℝ) ^ shellExponent θ =
          (8 * (n : ℝ) * (d : ℝ) ^ 8 *
            (d : ℝ) ^ shellExponent θ) * 1 := by ring
      _ < (8 * (n : ℝ) * (d : ℝ) ^ 8 *
            (d : ℝ) ^ shellExponent θ) *
          ((θ ^ 3 / 262144) *
            (((K - 1 : ℕ) : ℝ) / (n : ℝ)) *
            (d : ℝ) ^ rankSavingExponent θ) := hscaled
      _ = ((K - 1 : ℕ) : ℝ) *
          (θ * ((d : ℝ) ^ 3) / 32) ^ 3 := by
        calc
          8 * (n : ℝ) * (d : ℝ) ^ 8 *
                (d : ℝ) ^ shellExponent θ *
              ((θ ^ 3 / 262144) *
                (((K - 1 : ℕ) : ℝ) / (n : ℝ)) *
                (d : ℝ) ^ rankSavingExponent θ) =
              (8 * (n : ℝ) * (θ ^ 3 / 262144) *
                (((K - 1 : ℕ) : ℝ) / (n : ℝ)) * (d : ℝ) ^ 8) *
                ((d : ℝ) ^ shellExponent θ *
                  (d : ℝ) ^ rankSavingExponent θ) := by ring
          _ = (8 * (n : ℝ) * (θ ^ 3 / 262144) *
                (((K - 1 : ℕ) : ℝ) / (n : ℝ)) * (d : ℝ) ^ 8) *
                (d : ℝ) := by rw [hpowers]
          _ = ((K - 1 : ℕ) : ℝ) *
              (θ * ((d : ℝ) ^ 3) / 32) ^ 3 := by
            field_simp
            ring
  have hleft :
      ((n * (4 * d ^ 8 * R) : ℕ) : ℝ) ≤
        8 * (n : ℝ) * (d : ℝ) ^ 8 *
          (d : ℝ) ^ shellExponent θ := by
    push_cast
    calc
      (n : ℝ) * (4 * (d : ℝ) ^ 8 * (R : ℝ)) ≤
          (n : ℝ) *
            (4 * (d : ℝ) ^ 8 *
              (2 * (d : ℝ) ^ shellExponent θ)) := by gcongr
      _ = 8 * (n : ℝ) * (d : ℝ) ^ 8 *
          (d : ℝ) ^ shellExponent θ := by ring
  have hright :
      ((K - 1 : ℕ) : ℝ) *
          (θ * ((d : ℝ) ^ 3) / 32) ^ 3 ≤
        (((K - 1) * H ^ 3 : ℕ) : ℝ) := by
    push_cast
    gcongr
    simpa only [Nat.cast_pow] using hH
  have hfinal :
      ((n * (4 * d ^ 8 * R) : ℕ) : ℝ) <
        (((K - 1) * H ^ 3 : ℕ) : ℝ) :=
    hleft.trans_lt (hmiddle.trans_le hright)
  exact_mod_cast hfinal

def repairedRankEpsilonBound (θ : ℝ) : ℝ :=
  ((θ ^ 3 / 262144) * (1 - θ) / 2) ^ ((5 + θ) / (1 - θ))

theorem repairedRankEpsilonBound_pos {θ : ℝ}
    (hθ : 0 < θ) (hθ₁ : θ < 1) :
    0 < repairedRankEpsilonBound θ := by
  unfold repairedRankEpsilonBound
  exact Real.rpow_pos_of_pos (by positivity) _

theorem one_lt_repaired_rank_coefficient
    {ε θ : ℝ} {n : ℕ}
    (hε : 0 < ε) (hε₁ : ε < 1) (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hsmall : ε < repairedRankEpsilonBound θ)
    (hdK : derivativeOrder ε θ < ambientDimension ε θ n) :
    1 < (θ ^ 3 / 262144) *
      (((ambientDimension ε θ n - 1 : ℕ) : ℝ) / (n : ℝ)) *
      (derivativeOrder ε θ : ℝ) ^ rankSavingExponent θ := by
  apply target_lt_interpolation_rank_coefficient hε hε₁ hθ hθ₁
      (coefficient := θ ^ 3 / 262144) (target := 1)
      (by positivity) (by norm_num) _ hdK
  simpa [repairedRankEpsilonBound] using hsmall

end RSListDecoding
end
end

section
namespace RSListDecoding

open scoped BigOperators

abbrev ScaledExponent (d : ℕ) := Fin (d - 1) → ℕ

def OrdinarySimplex (r z : ℕ) :=
  {a : Fin r → ℕ // ∑ i, a i ≤ z}

abbrev ScaledResidue (d : ℕ) :=
  (i : Fin (d - 1)) → Fin (i.val + 1)

def scaledRemainderSlack (d : ℕ) : ℕ :=
  ∑ i : Fin (d - 1), i.val

def scaledOrdinaryDegree {d : ℕ} (c : ScaledExponent d) : ℕ :=
  ∑ i, c i

def scaledWeight {d : ℕ} (c : ScaledExponent d) : ℕ :=
  ∑ i, (i.val + 1) * c i

def scaledExponentBox (d z : ℕ) : Finset (ScaledExponent d) :=
  Fintype.piFinset fun _ : Fin (d - 1) ↦ Finset.range (z + 1)

def scaledExponentFinset (d z : ℕ) : Finset (ScaledExponent d) :=
  (scaledExponentBox d z).filter fun c ↦ scaledWeight c ≤ z

def goodScaledExponentFinset (d z S : ℕ) : Finset (ScaledExponent d) :=
  (scaledExponentFinset d z).filter fun c ↦ scaledOrdinaryDegree c ≤ S

abbrev BoundedScaledExponent (d z : ℕ) :=
  ↥(scaledExponentFinset d z)

abbrev GoodScaledExponent (d z S : ℕ) :=
  ↥(goodScaledExponentFinset d z S)

def scaledExponentCount (d z : ℕ) : ℕ :=
  (scaledExponentFinset d z).card

def goodScaledExponentCount (d z S : ℕ) : ℕ :=
  (goodScaledExponentFinset d z S).card

end RSListDecoding
end

section
noncomputable section

namespace RSListDecoding

abbrev hasseDerivative {R : Type*} [Semiring R] (ell : ℕ)
    (P : Polynomial R) : Polynomial R :=
  Polynomial.hasseDeriv ell P

def hasseDerivativeAt {R : Type*} [Semiring R] (ell : ℕ)
    (P : Polynomial R) (x : R) : R :=
  (hasseDerivative ell P).eval x

end RSListDecoding
end
end

section
open scoped BigOperators

namespace RSListDecoding

abbrev Message (q k : ℕ) := Fin k → ZMod q

def extendMessage {q k K : ℕ} (_hkK : k ≤ K) (p : Message q k) : Message q K :=
  fun i => if hi : (i : ℕ) < k then p ⟨i, hi⟩ else 0

def restrictMessage {q k K : ℕ} (hkK : k ≤ K)
    (p : Message q K) : Message q k :=
  fun i => p (Fin.castLE hkK i)

def evaluateMessage {q k : ℕ} (p : Message q k) (x : ZMod q) : ZMod q :=
  ∑ i : Fin k, p i * x ^ (i : ℕ)

def agreementCount {n k q : ℕ} (α : Fin n → ZMod q) (y : Fin n → ZMod q)
    (p : Message q k) : ℕ :=
  (Finset.univ.filter fun i => evaluateMessage p (α i) = y i).card

def decodingList {n k q : ℕ} (hq : q ≠ 0)
    (α : Fin n → ZMod q) (y : Fin n → ZMod q)
    (A : ℕ) : Finset (Message q k) := by
  letI : NeZero q := ⟨hq⟩
  exact Finset.univ.filter fun p => A ≤ agreementCount α y p

def IsListDecodableAtAgreement {n k q : ℕ} (hq : q ≠ 0)
    (α : Fin n → ZMod q) (A L : ℕ) : Prop :=
  ∀ y : Fin n → ZMod q,
    (decodingList (k := k) hq α y A).card ≤ L

end RSListDecoding
end

section
noncomputable section

namespace RSListDecoding

abbrev JetVariable (r : ℕ) := Option (Fin (r + 1))

abbrev DifferentialPolynomial (q r : ℕ) :=
  MvPolynomial (JetVariable r) (ZMod q)

def jetWeight {r : ℕ} (D : ℕ) : JetVariable r → ℕ
  | none => 1
  | some j => D - (j : ℕ)

def messagePolynomial {q D : ℕ} (p : Message q (D + 1)) : Polynomial (ZMod q) :=
  ↑((Polynomial.degreeLTEquiv (ZMod q) (D + 1)).symm p)

def differentialSpecialization {q r : ℕ} (Q : DifferentialPolynomial q r)
    (P : Polynomial (ZMod q)) : Polynomial (ZMod q) :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun v => match v with
      | none => Polynomial.X
      | some j => hasseDerivative (j : ℕ) P) Q

def differentialSolutions {q r : ℕ} (hq : q ≠ 0) (D : ℕ)
    (Q : DifferentialPolynomial q r) : Finset (Message q (D + 1)) := by
  letI : NeZero q := ⟨hq⟩
  exact Finset.univ.filter fun p =>
    differentialSpecialization Q (messagePolynomial p) = 0

end RSListDecoding
end
end

section
noncomputable section

namespace RSListDecoding

abbrev HigherJetExponent (d : ℕ) := Fin (d - 1) →₀ ℕ

def higherJetWeight {d : ℕ} (c : HigherJetExponent d) : ℕ :=
  Finsupp.weight (fun i : Fin (d - 1) => i.val + 1) c

def higherJetDegree {d : ℕ} (c : HigherJetExponent d) : ℕ :=
  Finsupp.degree c

def GoodHigherExponent (d W C : ℕ) (c : HigherJetExponent d) : Prop :=
  higherJetWeight c ≤ W ∧ higherJetDegree c ≤ C

def goodHigherExponentSet (d W C : ℕ) : Set (HigherJetExponent d) :=
  {c | GoodHigherExponent d W C c}

theorem goodHigherExponentSet_finite (d W C : ℕ) :
    (goodHigherExponentSet d W C).Finite := by
  apply (Finsupp.finite_of_nat_weight_le
    (fun i : Fin (d - 1) => i.val + 1) (by omega) W).subset
  intro c hc
  exact hc.1

def goodHigherExponents (d W C : ℕ) : Finset (HigherJetExponent d) :=
  (goodHigherExponentSet_finite d W C).toFinset

@[simp]
theorem mem_goodHigherExponents {d W C : ℕ} {c : HigherJetExponent d} :
    c ∈ goodHigherExponents d W C ↔ GoodHigherExponent d W C c := by
  simp [goodHigherExponents, goodHigherExponentSet]

def firstJetExponent {d : ℕ} (u : JetVariable d →₀ ℕ) : ℕ :=
  Finsupp.weight (fun j : Fin (d + 1) => if j.val = 1 then 1 else 0) u.some

def totalJetDegree {d : ℕ} (u : JetVariable d →₀ ℕ) : ℕ :=
  Finsupp.degree u.some

def fullHigherJetWeight {d : ℕ} (u : JetVariable d →₀ ℕ) : ℕ :=
  Finsupp.weight (fun j : Fin (d + 1) => j.val - 1) u.some

def fullHigherJetDegree {d : ℕ} (u : JetVariable d →₀ ℕ) : ℕ :=
  Finsupp.weight (fun j : Fin (d + 1) => if 2 ≤ j.val then 1 else 0) u.some

def GlobalEligibleExponent (d m A K B W C : ℕ)
    (u : JetVariable d →₀ ℕ) : Prop :=
  firstJetExponent u ≤ m ∧
    totalJetDegree u ≤ B ∧
    u none + (K - 1) * totalJetDegree u < m * A ∧
    fullHigherJetWeight u ≤ W ∧
    fullHigherJetDegree u ≤ C

def globalEligibleExponentSet (d m A K B W C : ℕ) :
    Set (JetVariable d →₀ ℕ) :=
  {u | GlobalEligibleExponent d m A K B W C u}

theorem exponentDegree_eq_x_add_totalJetDegree {d : ℕ}
    (u : JetVariable d →₀ ℕ) :
    Finsupp.degree u = u none + totalJetDegree u := by
  classical
  simp [Finsupp.degree_eq_sum, totalJetDegree, Fintype.sum_option]

theorem globalEligibleExponentSet_finite (d m A K B W C : ℕ) :
    (globalEligibleExponentSet d m A K B W C).Finite := by
  apply (Finsupp.finite_of_degree_le (m * A + B)).subset
  intro u hu
  have hxlt : u none < m * A :=
    lt_of_le_of_lt (Nat.le_add_right (u none) ((K - 1) * totalJetDegree u)) hu.2.2.1
  change Finsupp.degree u ≤ m * A + B
  rw [exponentDegree_eq_x_add_totalJetDegree]
  exact Nat.add_le_add (Nat.le_of_lt hxlt) hu.2.1

def globalEligibleExponents (d m A K B W C : ℕ) :
    Finset (JetVariable d →₀ ℕ) :=
  (globalEligibleExponentSet_finite d m A K B W C).toFinset

@[simp]
theorem mem_globalEligibleExponents {d m A K B W C : ℕ}
    {u : JetVariable d →₀ ℕ} :
    u ∈ globalEligibleExponents d m A K B W C ↔
      GlobalEligibleExponent d m A K B W C u := by
  simp [globalEligibleExponents, globalEligibleExponentSet]

def interpolationSpace (q d m A K B W C : ℕ) :
    Submodule (ZMod q) (DifferentialPolynomial q d) :=
  MvPolynomial.restrictSupport (ZMod q)
    (↑(globalEligibleExponents d m A K B W C) : Set (JetVariable d →₀ ℕ))

theorem mem_interpolationSpace_iff {q d m A K B W C : ℕ}
    {Q : DifferentialPolynomial q d} :
    Q ∈ interpolationSpace q d m A K B W C ↔
      ∀ u ∈ Q.support, GlobalEligibleExponent d m A K B W C u := by
  rw [interpolationSpace, MvPolynomial.mem_restrictSupport_iff]
  simp only [Set.subset_def, Finset.mem_coe, mem_globalEligibleExponents]

theorem mem_interpolationSpace_iff_support_subset {q d m A K B W C : ℕ}
    {Q : DifferentialPolynomial q d} :
    Q ∈ interpolationSpace q d m A K B W C ↔
      (↑Q.support : Set (JetVariable d →₀ ℕ)) ⊆
        ↑(globalEligibleExponents d m A K B W C) := by
  rfl

@[simp]
theorem monomial_mem_interpolationSpace {q d m A K B W C : ℕ}
    {u : JetVariable d →₀ ℕ} {a : ZMod q} :
    MvPolynomial.monomial u a ∈ interpolationSpace q d m A K B W C ↔
      GlobalEligibleExponent d m A K B W C u ∨ a = 0 := by
  simp [interpolationSpace]

def interpolationSpaceBasis (q d m A K B W C : ℕ) :=
  MvPolynomial.basisRestrictSupport (R := ZMod q)
    (↑(globalEligibleExponents d m A K B W C) : Set (JetVariable d →₀ ℕ))

end RSListDecoding
end
end


