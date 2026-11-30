-- Prove2me | Definitions.hex_dc.hex_53.Def_ALMC_006
-- name    : ALMC_006
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:11:04.261107+00:00
-- url     : https://prove2.me/theorems/dc53b0a9-6c97-5fc4-bf84-bb2f32c98195
-- title:
--   Almost-linear modular composition library, part 006
-- statement:
--   Part `ALMC_006` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.DF.Fourier.Parameters`, `Solutions.DF.Fourier.PrimePowerCost`, `Solutions.DF.Fourier.PrimePowerMultiplier`, `Solutions.DF.Fourier.PrimePowerResources`, `Solutions.DF.Fourier.BinaryCantorResources`, `Solutions.DF.Fourier.CantorCost`, `Solutions.DF.Fourier.CantorPadding`, `Solutions.M.FourierPrime`, `Solutions.PF.PolyFChain`, `Solutions.PF.PolyFPrime`, `Solutions.PF.PolyDFArith` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_009`, `Definitions.Def_ALMC_010`, `Definitions.Def_ALMC_015`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Mathlib.Tactic
import Mathlib.Data.Nat.Size
import Definitions.hex_2e.hex_c1.Def_ALMC_009
import Definitions.hex_8c.hex_48.Def_ALMC_010
import Definitions.hex_6f.hex_18.Def_ALMC_015

section
namespace DivisionFree.Fourier
def innerExponent (Q : ℕ) : ℕ := Q / 2 + 1
def outerExponent (Q : ℕ) : ℕ := Q - innerExponent Q
theorem innerExponent_lt (Q : ℕ) (hQ : 2 < Q) : innerExponent Q < Q := by
  unfold innerExponent
  omega
theorem two_le_innerExponent (Q : ℕ) (hQ : 2 < Q) : 2 ≤ innerExponent Q := by
  unfold innerExponent
  omega
theorem one_le_outerExponent (Q : ℕ) (hQ : 2 < Q) : 1 ≤ outerExponent Q := by
  unfold outerExponent innerExponent
  omega
theorem exponents_sum (Q : ℕ) (hQ : 2 < Q) : innerExponent Q + outerExponent Q = Q := by
  simp only [outerExponent, innerExponent]
  omega
theorem outer_succ_le_inner (Q : ℕ) : outerExponent Q + 1 ≤ innerExponent Q := by
  have hmod : Q % 2 < 2 := Nat.mod_lt Q (by omega)
  have hdecomp : Q % 2 + Q / 2 * 2 = Q := by simpa [Nat.mul_comm] using (Nat.mod_add_div Q 2)
  simp only [outerExponent, innerExponent]
  omega
theorem inner_sub_two (Q : ℕ) (hQ : 2 < Q) :
    innerExponent Q - 2 = (Q - 2) / 2 := by
  unfold innerExponent
  omega
theorem twice_pow_le_pow_succ {p r : ℕ} (hp : 2 ≤ p) :
    2 * p ^ r ≤ p ^ (r + 1) := by
  rw [pow_succ]
  have hpow : 1 ≤ p ^ r := Nat.one_le_pow r p (by omega)
  nlinarith
theorem pow_succ_dvd_pow {p Q : ℕ} ( _hQ : 2 < Q) :
    p ^ (outerExponent Q + 1) ∣ p ^ innerExponent Q := by
  apply Nat.pow_dvd_pow
  exact outer_succ_le_inner Q
theorem split_powers_mul (p Q : ℕ) (hQ : 2 < Q) :
    p ^ innerExponent Q * p ^ outerExponent Q = p ^ Q := by
  rw [← pow_add, exponents_sum Q hQ]
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
private theorem cubicSplit_step (t : ℕ) (ht : 1 ≤ t) :
    3 * (t / 2 + 1) ^ 3 + (t + 1) ≤ (t + 1) ^ 3 := by
  have hdiv : t = 2 * (t / 2) + t % 2 := by omega
  have hmod : t % 2 = 0 ∨ t % 2 = 1 := by omega
  rcases hmod with hmod | hmod
  · rw [hmod] at hdiv
    rw [hdiv]
    have hquot : (2 * (t / 2) + 0) / 2 = t / 2 := by omega
    rw [hquot]
    have hqpos : 1 ≤ t / 2 := by omega
    nlinarith [sq_nonneg (t / 2 : ℕ),
      mul_nonneg (show 0 ≤ (t / 2 : ℕ) - 1 by omega)
        (show 0 ≤ 5 * (t / 2 : ℕ) ^ 2 + 8 * (t / 2 : ℕ) + 3 by positivity)]
  · rw [hmod] at hdiv
    rw [hdiv]
    have hquot : (2 * (t / 2) + 1) / 2 = t / 2 := by omega
    rw [hquot]
    have hq : 0 ≤ (t / 2 : ℕ) := Nat.zero_le _
    nlinarith [sq_nonneg (t / 2 : ℕ),
      mul_nonneg hq (sq_nonneg (t / 2 : ℕ)),
      mul_nonneg hq (sq_nonneg ((t / 2 : ℕ) + 1))]
theorem primePowerCost_bound (p : ℕ) (hp : 2 ≤ p) (hp3 : p ≤ 3)
    (C : ℕ → ℕ)
    (hbase : ∀ Q, Q ≤ 2 → C Q ≤ 2 * (p ^ Q) ^ 2)
    (hstep : ∀ Q, 2 < Q →
      C Q ≤
        3 * p ^ innerExponent Q * p * (outerExponent Q + 1) *
            p ^ (outerExponent Q + 1) +
          p ^ (outerExponent Q + 1) * C (innerExponent Q) +
          p ^ (outerExponent Q + 1) * p ^ innerExponent Q) :
    ∀ Q, C Q ≤ 30 * p ^ Q * (max 1 (Q - 1)) ^ 3 := by
  intro Q
  induction Q using Nat.strong_induction_on with
  | h Q ih =>
      by_cases hsmall : Q ≤ 2
      · have hpQ : p ^ Q ≤ 9 := by
          have hpq : p ^ Q ≤ p ^ 2 := Nat.pow_le_pow_right (by omega : 0 < p) hsmall
          have hp2 : p ^ 2 ≤ 9 := by nlinarith
          omega
        have hmax : 1 ≤ max 1 (Q - 1) := Nat.le_max_left _ _
        have hbaseQ := hbase Q hsmall
        have hpow : (p ^ Q) ^ 2 ≤ 9 * p ^ Q := by
          simpa [pow_two, Nat.mul_comm] using Nat.mul_le_mul_left (p ^ Q) hpQ
        calc
          C Q ≤ 2 * (p ^ Q) ^ 2 := hbaseQ
          _ ≤ 18 * p ^ Q := by
            calc
              2 * (p ^ Q) ^ 2 ≤ 2 * (9 * p ^ Q) := Nat.mul_le_mul_left 2 hpow
              _ = 18 * p ^ Q := by ring
          _ ≤ 30 * p ^ Q * (max 1 (Q - 1)) ^ 3 := by
            have hpQpos : 1 ≤ p ^ Q := Nat.one_le_pow Q p (by omega)
            have hcube : 1 ≤ (max 1 (Q - 1)) ^ 3 := Nat.one_le_pow 3 _ hmax
            nlinarith
      · have hlarge : 2 < Q := by omega
        let q := innerExponent Q
        let r := outerExponent Q
        have hq : 2 ≤ q := two_le_innerExponent Q hlarge
        have hq_lt : q < Q := innerExponent_lt Q hlarge
        have hqr : q + r = Q := exponents_sum Q hlarge
        have hr1 : r + 1 ≤ q := outer_succ_le_inner Q
        have hrQ : r + 1 ≤ Q - 1 := by omega
        have hsub : q - 2 = (Q - 2) / 2 := by
          dsimp [q]
          exact inner_sub_two Q hlarge
        have hsub' : q - 1 = (Q - 2) / 2 + 1 := by omega
        have hIH := ih q hq_lt
        have hIHq : C q ≤ 30 * p ^ q * (q - 1) ^ 3 := by
          have hqmax : max 1 (q - 1) = q - 1 := by omega
          simpa [q, hqmax] using hIH
        have hpow : p ^ q * p ^ (r + 1) = p ^ (Q + 1) := by
          rw [← pow_add]
          congr 1
          omega
        have hpow' : p ^ q * p * p ^ (r + 1) = p ^ (Q + 2) := by
          rw [← pow_succ, ← pow_add]
          congr 1
          omega
        have hpowRec : p ^ (r + 1) * p ^ q = p ^ (Q + 1) := by
          rw [← pow_add]
          congr 1
          omega
        have hp2 : p ^ 2 ≤ 9 := by nlinarith
        have hcore :
            30 * p * (q - 1) ^ 3 + 3 * p ^ 2 * (r + 1) + p ≤
              30 * (Q - 1) ^ 3 := by
          have hsmallCube : (q - 1) ^ 3 ≤ ((Q - 2) / 2 + 1) ^ 3 := by
            rw [hsub']
          have hterm1 : p * (q - 1) ^ 3 ≤ 3 * ((Q - 2) / 2 + 1) ^ 3 :=
            Nat.mul_le_mul (by omega) hsmallCube
          have hterm2 : p ^ 2 * (r + 1) ≤ 9 * (Q - 1) :=
            Nat.mul_le_mul hp2 hrQ
          have hlin : 27 * (Q - 1) + 3 ≤ 30 * (Q - 1) := by omega
          have hsplit := cubicSplit_step (Q - 2) (by omega)
          have hsplit' :
              90 * ((Q - 2) / 2 + 1) ^ 3 + 30 * (Q - 1) ≤
                30 * (Q - 1) ^ 3 := by
            have hm := Nat.mul_le_mul_left 30 hsplit
            have hidx : Q - 2 + 1 = Q - 1 := by omega
            rw [hidx] at hm
            nlinarith [hm]
          nlinarith [hterm1, hterm2, hlin, hsplit']
        have hrec := hstep Q hlarge
        have hrec' : C Q ≤ p ^ Q *
            (30 * p * (q - 1) ^ 3 + 3 * p ^ 2 * (r + 1) + p) := by
          have hfirst :
              3 * p ^ q * p * (r + 1) * p ^ (r + 1) =
                3 * p ^ (Q + 2) * (r + 1) := by
            calc
              _ = 3 * (p ^ q * p * p ^ (r + 1)) * (r + 1) := by ring
              _ = 3 * p ^ (Q + 2) * (r + 1) := by rw [hpow']
          have hQpow1 : p ^ (Q + 1) = p ^ Q * p := by
            rw [pow_add]
            simp
          have hQpow2 : p ^ (Q + 2) = p ^ Q * p ^ 2 := by
            rw [pow_add]
          calc
            C Q ≤ 3 * p ^ q * p * (r + 1) * p ^ (r + 1) +
                p ^ (r + 1) * C q + p ^ (r + 1) * p ^ q := by
              simpa [q, r] using hrec
            _ ≤ 3 * p ^ (Q + 2) * (r + 1) +
                p ^ (r + 1) * (30 * p ^ q * (q - 1) ^ 3) +
                p ^ (r + 1) * p ^ q := by
              apply Nat.add_le_add
              · apply Nat.add_le_add
                · rw [hfirst]
                · exact Nat.mul_le_mul_left (p ^ (r + 1)) hIHq
              · exact le_rfl
            _ = p ^ Q *
                (30 * p * (q - 1) ^ 3 + 3 * p ^ 2 * (r + 1) + p) := by
              calc
                _ = 3 * (p ^ Q * p ^ 2) * (r + 1) +
                    30 * (p ^ q * p ^ (r + 1)) * (q - 1) ^ 3 +
                    p ^ (r + 1) * p ^ q := by rw [hQpow2]; ring
                _ = p ^ Q *
                    (30 * p * (q - 1) ^ 3 + 3 * p ^ 2 * (r + 1) + p) := by
                  rw [hpow, hpowRec]
                  ring
        have htarget :
            p ^ Q * (30 * p * (q - 1) ^ 3 + 3 * p ^ 2 * (r + 1) + p) ≤
              30 * p ^ Q * (max 1 (Q - 1)) ^ 3 := by
          have hmax : max 1 (Q - 1) = Q - 1 := by omega
          rw [hmax]
          simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
            Nat.mul_le_mul_left (p ^ Q) hcore
        exact hrec'.trans htarget
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
universe u
def primePowerScale (Q : ℕ) : ℕ :=
  if h : Q ≤ 2 then 0
  else primePowerScale (innerExponent Q) + outerExponent Q + 1
termination_by Q
decreasing_by exact innerExponent_lt Q (by omega)
noncomputable def primePowerCircuit (p : ℕ) [NeZero p] (Q : ℕ) :
    Circuit (Bool × ZMod (p ^ Q)) (ZMod (p ^ Q)) :=
  if h : Q ≤ 2 then cyclicSchoolbook (p ^ Q)
  else castCyclotomicCircuit (split_powers_mul p Q (by omega))
    (extensionProduct (p ^ innerExponent Q) (p ^ outerExponent Q)
      p (NeZero.pos p) (outerExponent Q + 1) (primePowerCircuit p (innerExponent Q)))
termination_by Q
decreasing_by exact innerExponent_lt Q (by omega)
theorem primePowerScale_le (Q : ℕ) : primePowerScale Q ≤ 2 * Q := by
  induction Q using Nat.strong_induction_on with
  | h Q ih =>
    rw [primePowerScale]
    split_ifs with hsmall
    · omega
    · have hlarge : 2 < Q := by omega
      have hrec := ih (innerExponent Q) (innerExponent_lt Q hlarge)
      have hsum := exponents_sum Q hlarge
      have houter := one_le_outerExponent Q hlarge
      omega
theorem primePowerCircuit_correct (p : ℕ) [NeZero p] (hp : p.Prime) (Q : ℕ) :
    CyclotomicCorrect.{u} (p ^ Q) (p ^ primePowerScale Q) (primePowerCircuit p Q) := by
  induction Q using Nat.strong_induction_on with
  | h Q ih =>
    by_cases hsmall : Q ≤ 2
    · rw [primePowerCircuit, dif_pos hsmall, primePowerScale, dif_pos hsmall, pow_zero]
      exact cyclicSchoolbook_cyclotomicCorrect (p ^ Q)
    · have hlarge : 2 < Q := by omega
      have hq := two_le_innerExponent Q hlarge
      have hrec := ih (innerExponent Q) (innerExponent_lt Q hlarge)
      rw [primePowerCircuit, dif_neg hsmall, primePowerScale, dif_neg hsmall]
      have hpow : p ^ (primePowerScale (innerExponent Q) + outerExponent Q + 1) =
          p ^ primePowerScale (innerExponent Q) * p ^ (outerExponent Q + 1) := by
        rw [Nat.add_assoc, pow_add]
      rw [hpow]
      apply castCyclotomicCircuit_correct
      exact extensionProduct_primePower_correct p (innerExponent Q) (outerExponent Q)
        hp (by omega) (outer_succ_le_inner Q) _ _ hrec
theorem primePowerCircuit_base_cost (p : ℕ) [NeZero p] (Q : ℕ) (hQ : Q ≤ 2) :
    (primePowerCircuit p Q).cost = 2 * (p ^ Q) ^ 2 := by
  rw [primePowerCircuit, dif_pos hQ, cyclicSchoolbook_cost]
theorem primePowerCircuit_step_cost (p : ℕ) [NeZero p] (Q : ℕ) (hQ : 2 < Q) :
    (primePowerCircuit p Q).cost =
      3 * p ^ innerExponent Q * p * (outerExponent Q + 1) *
        p ^ (outerExponent Q + 1) +
      p ^ (outerExponent Q + 1) * (primePowerCircuit p (innerExponent Q)).cost +
      p ^ (outerExponent Q + 1) * p ^ innerExponent Q := by
  rw [primePowerCircuit, dif_neg (by omega), castCyclotomicCircuit_cost,
    extensionProduct_cost]
theorem primePowerCircuit_cost_le (p : ℕ) [NeZero p]
    (hp : 2 ≤ p) (hp3 : p ≤ 3) (Q : ℕ) :
    (primePowerCircuit p Q).cost ≤ 30 * p ^ Q * (max 1 (Q - 1)) ^ 3 := by
  apply primePowerCost_bound p hp hp3 (fun Q => (primePowerCircuit p Q).cost)
  · intro Q hQ
    exact (primePowerCircuit_base_cost p Q hQ).le
  · intro Q hQ
    exact (primePowerCircuit_step_cost p Q hQ).le
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
@[simp] theorem castCyclotomicCircuit_constantBits {m n : ℕ} (h : m = n)
    (P : Circuit (Bool × ZMod m) (ZMod m)) :
    (castCyclotomicCircuit h P).constantBits = P.constantBits := by
  subst n
  rfl
theorem primePowerCircuit_constantBits (p : ℕ) [NeZero p] (Q : ℕ) :
    (primePowerCircuit p Q).constantBits = 0 := by
  induction Q using Nat.strong_induction_on with
  | h Q ih =>
    by_cases hsmall : Q ≤ 2
    · rw [primePowerCircuit, dif_pos hsmall]
      exact cyclicSchoolbook_constantBits (p ^ Q)
    · have hlarge : 2 < Q := by omega
      have hrec := ih (innerExponent Q) (innerExponent_lt Q hlarge)
      rw [primePowerCircuit, dif_neg hsmall, castCyclotomicCircuit_constantBits]
      rw [extensionProduct_constantBits]
      simp [hrec]
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
@[simp] theorem castCyclotomicCircuit_multiplications {m n : ℕ} (h : m = n)
    (P : Circuit (Bool × ZMod m) (ZMod m)) :
    (castCyclotomicCircuit h P).multiplications = P.multiplications := by
  subst n
  rfl
noncomputable abbrev binaryCantorCircuit (Q : ℕ) :
    Circuit (Bool × ZMod (2 ^ Q)) (ZMod (2 ^ Q)) :=
  primePowerCircuit 2 Q
theorem binaryCantorCircuit_base_cost (Q : ℕ) (hQ : Q ≤ 2) :
    (binaryCantorCircuit Q).cost ≤ 14 * 2 ^ Q := by
  rw [binaryCantorCircuit, primePowerCircuit_base_cost 2 Q hQ]
  have hpow : 2 ^ Q ≤ 4 := by
    calc
      2 ^ Q ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hQ
      _ = 4 := by norm_num
  nlinarith [Nat.one_le_pow Q 2 (by omega : 0 < 2)]
theorem binaryCantorCircuit_base_cost_tight (Q : ℕ) (hQ : Q ≤ 2) :
    (binaryCantorCircuit Q).cost ≤ 8 * 2 ^ Q := by
  rw [binaryCantorCircuit, primePowerCircuit_base_cost 2 Q hQ]
  have hpow : 2 ^ Q ≤ 4 := by
    calc
      2 ^ Q ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hQ
      _ = 4 := by norm_num
  nlinarith [Nat.one_le_pow Q 2 (by omega : 0 < 2)]
theorem binaryCantorCircuit_base_multiplications (Q : ℕ) (hQ : Q ≤ 2) :
    (binaryCantorCircuit Q).multiplications ≤ 9 * 2 ^ Q := by
  have hcost : (binaryCantorCircuit Q).cost = 2 * (2 ^ Q) ^ 2 := by
    rw [binaryCantorCircuit, primePowerCircuit_base_cost 2 Q hQ]
  have hpow : 2 ^ Q ≤ 4 := by
    calc
      2 ^ Q ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hQ
      _ = 4 := by norm_num
  have hsq : (2 ^ Q) ^ 2 ≤ 4 * 2 ^ Q := by
    simpa [pow_two, Nat.mul_comm] using Nat.mul_le_mul_right (2 ^ Q) hpow
  calc
    (binaryCantorCircuit Q).multiplications ≤ (binaryCantorCircuit Q).cost := by
      unfold Circuit.cost
      omega
    _ ≤ 9 * 2 ^ Q := by
      rw [hcost]
      calc
        2 * (2 ^ Q) ^ 2 ≤ 2 * (4 * 2 ^ Q) := Nat.mul_le_mul_left 2 hsq
        _ ≤ 9 * 2 ^ Q := by omega
theorem binaryCantorCircuit_base_multiplications_tight (Q : ℕ) (hQ : Q ≤ 2) :
    (binaryCantorCircuit Q).multiplications ≤ 4 * 2 ^ Q := by
  rw [binaryCantorCircuit, primePowerCircuit, dif_pos hQ, cyclicSchoolbook_multiplications_eq]
  have hpow : 2 ^ Q ≤ 4 := by
    calc
      2 ^ Q ≤ 2 ^ 2 := Nat.pow_le_pow_right (by omega) hQ
      _ = 4 := by norm_num
  simpa [pow_two, Nat.mul_comm] using Nat.mul_le_mul_right (2 ^ Q) hpow
theorem binaryCantorCircuit_step_multiplications (Q : ℕ) (hQ : 2 < Q) :
    (binaryCantorCircuit Q).multiplications =
      2 * 2 ^ outerExponent Q *
        (binaryCantorCircuit (innerExponent Q)).multiplications := by
  rw [binaryCantorCircuit, primePowerCircuit, dif_neg (by omega),
    castCyclotomicCircuit_multiplications]
  rw [extensionProduct_multiplications]
  · simp [binaryCantorCircuit, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm]
theorem binaryCantorCircuit_step_cost_le (Q : ℕ) (hQ : 2 < Q) :
    (binaryCantorCircuit Q).cost ≤
      2 * 2 ^ outerExponent Q *
          (binaryCantorCircuit (innerExponent Q)).cost +
        14 * 2 ^ Q * (Q - 1) := by
  rw [binaryCantorCircuit, primePowerCircuit_step_cost 2 Q hQ]
  have hsum := exponents_sum Q hQ
  have hr := outer_succ_le_inner Q
  have hrf : outerExponent Q + 1 ≤ Q - 1 := by omega
  have hpow : 2 ^ innerExponent Q * 2 ^ (outerExponent Q + 1) = 2 ^ (Q + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow' : 2 ^ (outerExponent Q + 1) * 2 ^ innerExponent Q = 2 ^ (Q + 1) := by
    rw [Nat.mul_comm, hpow]
  have hlarge : 2 ^ (Q + 1) ≤ 4 * 2 ^ Q := by
    rw [pow_succ]
    omega
  have hrec : 2 ^ (outerExponent Q + 1) *
      (primePowerCircuit 2 (innerExponent Q)).cost =
      2 * 2 ^ outerExponent Q *
        (binaryCantorCircuit (innerExponent Q)).cost := by
    simp [binaryCantorCircuit, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm]
  rw [hrec]
  have hfirst :
      3 * 2 ^ innerExponent Q * 2 * (outerExponent Q + 1) *
          2 ^ (outerExponent Q + 1) =
        12 * 2 ^ Q * (outerExponent Q + 1) := by
    calc
      _ = 6 * (2 ^ innerExponent Q * 2 ^ (outerExponent Q + 1)) *
          (outerExponent Q + 1) := by ring
      _ = 12 * 2 ^ Q * (outerExponent Q + 1) := by rw [hpow]; ring
  have hthird : 2 ^ (outerExponent Q + 1) * 2 ^ innerExponent Q =
      2 * 2 ^ Q := by
    rw [hpow']
    rw [pow_succ]
    ring
  rw [hfirst, hthird]
  have h_overhead :
      12 * 2 ^ Q * (outerExponent Q + 1) + 2 * 2 ^ Q ≤
        14 * 2 ^ Q * (Q - 1) := by
    have houter : 1 ≤ outerExponent Q := one_le_outerExponent Q hQ
    have hlin : 12 * (outerExponent Q + 1) + 2 ≤ 14 * (Q - 1) := by omega
    nlinarith
  nlinarith
theorem binaryCantorCircuit_step_cost_tight (Q : ℕ) (hQ : 2 < Q) :
    (binaryCantorCircuit Q).cost ≤
      2 * 2 ^ outerExponent Q *
          (binaryCantorCircuit (innerExponent Q)).cost +
        13 * 2 ^ Q * (Q - 1) := by
  rw [binaryCantorCircuit, primePowerCircuit_step_cost 2 Q hQ]
  have hsum := exponents_sum Q hQ
  have hr := outer_succ_le_inner Q
  have hrf : outerExponent Q + 1 ≤ Q - 1 := by omega
  have hpow : 2 ^ innerExponent Q * 2 ^ (outerExponent Q + 1) = 2 ^ (Q + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow' : 2 ^ (outerExponent Q + 1) * 2 ^ innerExponent Q = 2 ^ (Q + 1) := by
    rw [Nat.mul_comm, hpow]
  have hlarge : 2 ^ (Q + 1) ≤ 4 * 2 ^ Q := by
    rw [pow_succ]
    omega
  have hrec : 2 ^ (outerExponent Q + 1) *
      (primePowerCircuit 2 (innerExponent Q)).cost =
      2 * 2 ^ outerExponent Q *
        (binaryCantorCircuit (innerExponent Q)).cost := by
    simp [binaryCantorCircuit, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm]
  rw [hrec]
  have hfirst :
      3 * 2 ^ innerExponent Q * 2 * (outerExponent Q + 1) *
          2 ^ (outerExponent Q + 1) =
        12 * 2 ^ Q * (outerExponent Q + 1) := by
    calc
      _ = 6 * (2 ^ innerExponent Q * 2 ^ (outerExponent Q + 1)) *
          (outerExponent Q + 1) := by ring
      _ = 12 * 2 ^ Q * (outerExponent Q + 1) := by rw [hpow]; ring
  have hthird : 2 ^ (outerExponent Q + 1) * 2 ^ innerExponent Q =
      2 * 2 ^ Q := by
    rw [hpow']
    rw [pow_succ]
    ring
  rw [hfirst, hthird]
  have h_overhead :
      12 * 2 ^ Q * (outerExponent Q + 1) + 2 * 2 ^ Q ≤
        13 * 2 ^ Q * (Q - 1) := by
    have houter : 1 ≤ outerExponent Q := one_le_outerExponent Q hQ
    have hlin : 12 * (outerExponent Q + 1) + 2 ≤ 13 * (Q - 1) := by omega
    nlinarith
  nlinarith
theorem binaryCantorCircuit_step_cost_large (Q : ℕ) (hQ : 3 < Q) :
    (binaryCantorCircuit Q).cost ≤
      2 * 2 ^ outerExponent Q *
          (binaryCantorCircuit (innerExponent Q)).cost +
        12 * 2 ^ Q * (Q - 1) := by
  have hlargeQ : 2 < Q := by omega
  rw [binaryCantorCircuit, primePowerCircuit_step_cost 2 Q hlargeQ]
  have hsum := exponents_sum Q hlargeQ
  have hr := outer_succ_le_inner Q
  have hrf : outerExponent Q + 1 ≤ Q - 1 := by omega
  have hpow : 2 ^ innerExponent Q * 2 ^ (outerExponent Q + 1) = 2 ^ (Q + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow' : 2 ^ (outerExponent Q + 1) * 2 ^ innerExponent Q = 2 ^ (Q + 1) := by
    rw [Nat.mul_comm, hpow]
  have hlarge : 2 ^ (Q + 1) ≤ 4 * 2 ^ Q := by
    rw [pow_succ]
    omega
  have hrec : 2 ^ (outerExponent Q + 1) *
      (primePowerCircuit 2 (innerExponent Q)).cost =
      2 * 2 ^ outerExponent Q *
        (binaryCantorCircuit (innerExponent Q)).cost := by
    simp [binaryCantorCircuit, Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm]
  rw [hrec]
  have hfirst :
      3 * 2 ^ innerExponent Q * 2 * (outerExponent Q + 1) *
          2 ^ (outerExponent Q + 1) =
        12 * 2 ^ Q * (outerExponent Q + 1) := by
    calc
      _ = 6 * (2 ^ innerExponent Q * 2 ^ (outerExponent Q + 1)) *
          (outerExponent Q + 1) := by ring
      _ = 12 * 2 ^ Q * (outerExponent Q + 1) := by rw [hpow]; ring
  have hthird : 2 ^ (outerExponent Q + 1) * 2 ^ innerExponent Q =
      2 * 2 ^ Q := by
    rw [hpow']
    rw [pow_succ]
    ring
  rw [hfirst, hthird]
  have h_overhead :
      12 * 2 ^ Q * (outerExponent Q + 1) + 2 * 2 ^ Q ≤
        12 * 2 ^ Q * (Q - 1) := by
    have houter : 1 ≤ outerExponent Q := one_le_outerExponent Q hlargeQ
    have hinner : 3 ≤ innerExponent Q := by
      simp only [innerExponent]
      omega
    have hlin : 12 * (outerExponent Q + 1) + 2 ≤ 12 * (Q - 1) := by omega
    nlinarith
  nlinarith
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
def depth (Q : ℕ) : ℕ := Nat.size (Q - 2)
theorem size_half_succ {t : ℕ} (ht : t ≠ 0) :
    Nat.size (t / 2) + 1 = Nat.size t := by
  rw [← Nat.div2_val, ← Nat.size_eq_bits_len, Nat.div2_bits_eq_tail,
    ← Nat.size_eq_bits_len, List.length_tail]
  have hs : 0 < t.bits.length := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_pos.mpr (Nat.pos_of_ne_zero ht)
  omega
theorem depth_inner_succ (Q : ℕ) (hQ : 2 < Q) :
    depth (innerExponent Q) + 1 = depth Q := by
  rw [depth, inner_sub_two Q hQ, depth]
  exact size_half_succ (by omega)
private theorem depth_zero_of_le_two {Q : ℕ} (hQ : Q ≤ 2) : depth Q = 0 := by
  simp [depth, Nat.sub_eq_zero_of_le hQ]
theorem depth_pow_two_le (Q : ℕ) :
    2 ^ depth Q ≤ 2 * max 1 (Q - 1) := by
  by_cases hQ : Q ≤ 2
  · rw [depth_zero_of_le_two hQ]
    have hmax : 1 ≤ max 1 (Q - 1) := Nat.le_max_left _ _
    simp
    omega
  · have hQ' : 2 < Q := by omega
    let t := Q - 2
    have ht : t ≠ 0 := by dsimp [t]; omega
    have hs : 0 < Nat.size (Q - 2) := Nat.size_pos.mpr (by omega)
    have hsize : depth Q - 1 < Nat.size t := by
      simpa [depth, t] using Nat.sub_lt hs (by decide : 0 < 1)
    have hpow : 2 ^ (depth Q - 1) ≤ t := Nat.lt_size.mp hsize
    have hdepth : depth Q = (depth Q - 1) + 1 := by
      change Nat.size (Q - 2) = (Nat.size (Q - 2) - 1) + 1
      omega
    rw [hdepth, pow_succ]
    have htbound : t ≤ max 1 (Q - 1) := by dsimp [t]; omega
    calc
      2 ^ (depth Q - 1) * 2 ≤ t * 2 := Nat.mul_le_mul_right 2 hpow
      _ ≤ max 1 (Q - 1) * 2 := Nat.mul_le_mul_right 2 htbound
      _ = 2 * max 1 (Q - 1) := by ring
theorem depth_le_size_max (Q : ℕ) :
    depth Q ≤ Nat.size (max 1 (Q - 1)) := by
  apply Nat.size_le_size
  omega
theorem cantorCost_bound (p : ℕ) (_hp : 2 ≤ p) (_hp3 : p ≤ 3)
    (A : ℕ) (C : ℕ → ℕ)
    (hbase : ∀ Q, Q ≤ 2 → C Q ≤ A * p ^ Q)
    (hstep : ∀ Q, 2 < Q →
      C Q ≤ 2 * p ^ (outerExponent Q) * C (innerExponent Q) +
        A * p ^ Q * (Q - 1)) :
    ∀ Q, C Q ≤ A * p ^ Q * 2 ^ depth Q * (depth Q + 1) := by
  intro Q
  induction Q using Nat.strong_induction_on with
  | h Q ih =>
      by_cases hsmall : Q ≤ 2
      · have hbaseQ := hbase Q hsmall
        have hd : depth Q = 0 := depth_zero_of_le_two hsmall
        rw [hd]
        calc
          C Q ≤ A * p ^ Q := hbaseQ
          _ = A * p ^ Q * 2 ^ 0 * (0 + 1) := by simp
      · have hlarge : 2 < Q := by omega
        let q := innerExponent Q
        let r := outerExponent Q
        have hq_lt : q < Q := innerExponent_lt Q hlarge
        have hqr : q + r = Q := exponents_sum Q hlarge
        have hdepth : depth q + 1 = depth Q := depth_inner_succ Q hlarge
        have hIH := ih q hq_lt
        have hIHq : C q ≤ A * p ^ q * 2 ^ depth q * (depth q + 1) := by
          simpa [q] using hIH
        have hrec := hstep Q hlarge
        have hpowp : p ^ r * p ^ q = p ^ Q := by
          rw [← pow_add, Nat.add_comm r q, hqr]
        have hpow2 : 2 ^ depth q * 2 = 2 ^ depth Q := by
          rw [← hdepth, pow_succ]
        have hrecursive :
            2 * p ^ r * C q ≤ A * p ^ Q * 2 ^ depth Q * depth Q := by
          calc
            2 * p ^ r * C q ≤
                2 * p ^ r * (A * p ^ q * 2 ^ depth q * (depth q + 1)) :=
              Nat.mul_le_mul_left (2 * p ^ r) hIHq
            _ = A * p ^ Q * 2 ^ depth Q * depth Q := by
              calc
                _ = A * (p ^ r * p ^ q) * (2 ^ depth q * 2) * (depth q + 1) := by ring
                _ = A * p ^ Q * 2 ^ depth Q * depth Q := by
                  rw [hpowp, hpow2, hdepth]
        have htollbase : Q - 1 ≤ 2 ^ depth Q := by
          have ht := Nat.lt_size_self (Q - 2)
          dsimp [depth]
          omega
        have htoll : A * p ^ Q * (Q - 1) ≤
            A * p ^ Q * 2 ^ depth Q := Nat.mul_le_mul_left (A * p ^ Q) htollbase
        have htarget :
            A * p ^ Q * 2 ^ depth Q * depth Q +
                A * p ^ Q * 2 ^ depth Q ≤
              A * p ^ Q * 2 ^ depth Q * (depth Q + 1) := by
          exact (show A * p ^ Q * 2 ^ depth Q * depth Q +
              A * p ^ Q * 2 ^ depth Q =
                A * p ^ Q * 2 ^ depth Q * (depth Q + 1) by ring).le
        calc
          C Q ≤ 2 * p ^ r * C q + A * p ^ Q * (Q - 1) := by
            simpa [q, r] using hrec
          _ ≤ A * p ^ Q * 2 ^ depth Q * depth Q +
                A * p ^ Q * 2 ^ depth Q := Nat.add_le_add hrecursive htoll
          _ ≤ A * p ^ Q * 2 ^ depth Q * (depth Q + 1) := by
            calc
              _ = A * p ^ Q * 2 ^ depth Q * depth Q +
                  A * p ^ Q * 2 ^ depth Q := by ring
              _ ≤ A * p ^ Q * 2 ^ depth Q * (depth Q + 1) := htarget
theorem cantorMultiplications_bound_general (K p : ℕ) (_hp : 2 ≤ p) (_hp3 : p ≤ 3)
    (B : ℕ → ℕ)
    (hbase : ∀ Q, Q ≤ 2 → B Q ≤ K * p ^ Q)
    (hstep : ∀ Q, 2 < Q →
      B Q ≤ 2 * p ^ (outerExponent Q) * B (innerExponent Q)) :
    ∀ Q, B Q ≤ K * p ^ Q * 2 ^ depth Q := by
  intro Q
  induction Q using Nat.strong_induction_on with
  | h Q ih =>
      by_cases hsmall : Q ≤ 2
      · have hbaseQ := hbase Q hsmall
        have hd : depth Q = 0 := depth_zero_of_le_two hsmall
        rw [hd]
        calc
          B Q ≤ K * p ^ Q := hbaseQ
          _ = K * p ^ Q * 2 ^ 0 := by simp
      · have hlarge : 2 < Q := by omega
        let q := innerExponent Q
        let r := outerExponent Q
        have hq_lt : q < Q := innerExponent_lt Q hlarge
        have hqr : q + r = Q := exponents_sum Q hlarge
        have hdepth : depth q + 1 = depth Q := depth_inner_succ Q hlarge
        have hIH := ih q hq_lt
        have hIHq : B q ≤ K * p ^ q * 2 ^ depth q := by simpa [q] using hIH
        have hrec := hstep Q hlarge
        have hpowp : p ^ r * p ^ q = p ^ Q := by
          rw [← pow_add, Nat.add_comm r q, hqr]
        have hpow2 : 2 ^ depth q * 2 = 2 ^ depth Q := by
          rw [← hdepth, pow_succ]
        calc
          B Q ≤ 2 * p ^ r * B q := by simpa [q, r] using hrec
          _ ≤ 2 * p ^ r * (K * p ^ q * 2 ^ depth q) :=
            Nat.mul_le_mul_left (2 * p ^ r) hIHq
          _ = K * p ^ Q * 2 ^ depth Q := by
            calc
              _ = K * (p ^ r * p ^ q) * (2 ^ depth q * 2) := by ring
              _ = K * p ^ Q * 2 ^ depth Q := by rw [hpowp, hpow2]
theorem cantorMultiplications_bound (p : ℕ) (_hp : 2 ≤ p) (_hp3 : p ≤ 3)
    (B : ℕ → ℕ)
    (hbase : ∀ Q, Q ≤ 2 → B Q ≤ 9 * p ^ Q)
    (hstep : ∀ Q, 2 < Q →
      B Q ≤ 2 * p ^ (outerExponent Q) * B (innerExponent Q)) :
    ∀ Q, B Q ≤ 9 * p ^ Q * 2 ^ depth Q := by
  intro Q
  induction Q using Nat.strong_induction_on with
  | h Q ih =>
      by_cases hsmall : Q ≤ 2
      · have hbaseQ := hbase Q hsmall
        have hd : depth Q = 0 := depth_zero_of_le_two hsmall
        rw [hd]
        calc
          B Q ≤ 9 * p ^ Q := hbaseQ
          _ = 9 * p ^ Q * 2 ^ 0 := by simp
      · have hlarge : 2 < Q := by omega
        let q := innerExponent Q
        let r := outerExponent Q
        have hq_lt : q < Q := innerExponent_lt Q hlarge
        have hqr : q + r = Q := exponents_sum Q hlarge
        have hdepth : depth q + 1 = depth Q := depth_inner_succ Q hlarge
        have hIH := ih q hq_lt
        have hIHq : B q ≤ 9 * p ^ q * 2 ^ depth q := by simpa [q] using hIH
        have hrec := hstep Q hlarge
        have hpowp : p ^ r * p ^ q = p ^ Q := by
          rw [← pow_add, Nat.add_comm r q, hqr]
        have hpow2 : 2 ^ depth q * 2 = 2 ^ depth Q := by
          rw [← hdepth, pow_succ]
        calc
          B Q ≤ 2 * p ^ r * B q := by simpa [q, r] using hrec
          _ ≤ 2 * p ^ r * (9 * p ^ q * 2 ^ depth q) :=
            Nat.mul_le_mul_left (2 * p ^ r) hIHq
          _ = 9 * p ^ Q * 2 ^ depth Q := by
            calc
              _ = 9 * (p ^ r * p ^ q) * (2 ^ depth q * 2) := by ring
              _ = 9 * p ^ Q * 2 ^ depth Q := by rw [hpowp, hpow2]
end DivisionFree.Fourier
end
section
namespace DivisionFree.Fourier
theorem cantorPaddedCost_le (p n A C : ℕ) (hp₂ : 2 ≤ p) (_hp₃ : p ≤ 3)
    (hn : 1 ≤ n)
    (hC : C ≤ A * p ^ paddedExponent p n * 2 ^ depth (paddedExponent p n) *
      (depth (paddedExponent p n) + 1)) :
    C + 2 * (p - 1) * p ^ (Nat.log p (2 * n) + 1) ≤
      (4 * A + 4) * p ^ 2 * n * (Nat.log 2 (2 * n) + 1) *
        (Nat.size (Nat.log 2 (2 * n) + 1) + 1) := by
  let Q := paddedExponent p n
  let L := Nat.log 2 (2 * n) + 1
  have hcap : p ^ Q ≤ 2 * p ^ 2 * n := paddedExponent_total_length hp₂ hn
  have hlog : max 1 (Q - 1) ≤ L := by
    simpa [Q, L] using paddedExponent_logBound hp₂ hn
  have hdepth : depth Q ≤ Nat.size L := by
    exact (depth_le_size_max Q).trans (Nat.size_le_size hlog)
  have hpow₂ : 2 ^ depth Q ≤ 2 * L := by
    calc
      2 ^ depth Q ≤ 2 * max 1 (Q - 1) := depth_pow_two_le Q
      _ ≤ 2 * L := Nat.mul_le_mul_left 2 hlog
  have hdepthSucc : depth Q + 1 ≤ Nat.size L + 1 := Nat.add_le_add_right hdepth 1
  have hbase : A * p ^ Q * 2 ^ depth Q * (depth Q + 1) ≤
      4 * A * p ^ 2 * n * L * (Nat.size L + 1) := by
    calc
      A * p ^ Q * 2 ^ depth Q * (depth Q + 1) ≤
          A * (2 * p ^ 2 * n) * (2 * L) * (Nat.size L + 1) := by
            gcongr
      _ = 4 * A * p ^ 2 * n * L * (Nat.size L + 1) := by ring
  have hnorm : 2 * (p - 1) * p ^ (Nat.log p (2 * n) + 1) ≤ 4 * p ^ 2 * n := by
    have hpminus : p - 1 ≤ p := Nat.sub_le p 1
    have hexp : p * p ^ (Nat.log p (2 * n) + 1) = p ^ Q := by
      dsimp [Q, paddedExponent]
      calc
        p * p ^ (Nat.log p (2 * n) + 1) =
            p ^ (Nat.log p (2 * n) + 1) * p := Nat.mul_comm _ _
        _ = p ^ ((Nat.log p (2 * n) + 1) + 1) := (pow_succ p _).symm
        _ = p ^ (Nat.log p (2 * n) + 2) := by congr 1
    calc
      2 * (p - 1) * p ^ (Nat.log p (2 * n) + 1) ≤
          2 * p * p ^ (Nat.log p (2 * n) + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hpminus)
      _ = 2 * (p * p ^ (Nat.log p (2 * n) + 1)) := by ring
      _ = 2 * p ^ Q := by rw [hexp]
      _ ≤ 2 * (2 * p ^ 2 * n) := Nat.mul_le_mul_left 2 hcap
      _ = 4 * p ^ 2 * n := by ring
  have hL : 1 ≤ L := by dsimp [L]; omega
  have hfactor : 1 ≤ L * (Nat.size L + 1) := by
    have hs : 1 ≤ Nat.size L + 1 := Nat.le_add_left 1 (Nat.size L)
    simpa using Nat.mul_le_mul hL hs
  have hnorm' : 4 * p ^ 2 * n ≤ 4 * p ^ 2 * n * L * (Nat.size L + 1) := by
    calc
      4 * p ^ 2 * n = 4 * p ^ 2 * n * 1 := by simp
      _ ≤ 4 * p ^ 2 * n * (L * (Nat.size L + 1)) :=
        Nat.mul_le_mul_left (4 * p ^ 2 * n) hfactor
      _ = 4 * p ^ 2 * n * L * (Nat.size L + 1) := by ring
  calc
    C + 2 * (p - 1) * p ^ (Nat.log p (2 * n) + 1) ≤
        4 * A * p ^ 2 * n * L * (Nat.size L + 1) + 4 * p ^ 2 * n :=
      Nat.add_le_add (hC.trans hbase) hnorm
    _ ≤ 4 * A * p ^ 2 * n * L * (Nat.size L + 1) +
        4 * p ^ 2 * n * L * (Nat.size L + 1) := Nat.add_le_add_left hnorm' _
    _ = (4 * A + 4) * p ^ 2 * n * L * (Nat.size L + 1) := by ring
theorem cantorPaddedMultiplications_general (p n K B : ℕ) (hp₂ : 2 ≤ p)
    (hn : 1 ≤ n)
    (hB : B ≤ K * p ^ paddedExponent p n *
      2 ^ depth (paddedExponent p n)) :
    B ≤ (4 * K * p ^ 2) * n * (Nat.log 2 (2 * n) + 1) := by
  let Q := paddedExponent p n
  let L := Nat.log 2 (2 * n) + 1
  have hcap : p ^ Q ≤ 2 * p ^ 2 * n := paddedExponent_total_length hp₂ hn
  have hlog : max 1 (Q - 1) ≤ L := by
    simpa [Q, L] using paddedExponent_logBound hp₂ hn
  have hpow₂ : 2 ^ depth Q ≤ 2 * L := by
    calc
      2 ^ depth Q ≤ 2 * max 1 (Q - 1) := depth_pow_two_le Q
      _ ≤ 2 * L := Nat.mul_le_mul_left 2 hlog
  calc
    B ≤ K * p ^ Q * 2 ^ depth Q := hB
    _ ≤ K * (2 * p ^ 2 * n) * (2 * L) := by gcongr
    _ = (4 * K * p ^ 2) * n * L := by ring
theorem cantorPaddedMultiplications_le (p n B : ℕ) (hp₂ : 2 ≤ p) (hp₃ : p ≤ 3)
    (hn : 1 ≤ n)
    (hB : B ≤ 9 * p ^ paddedExponent p n *
      2 ^ depth (paddedExponent p n)) :
    B ≤ 324 * n * (Nat.log 2 (2 * n) + 1) := by
  let Q := paddedExponent p n
  let L := Nat.log 2 (2 * n) + 1
  have hcap : p ^ Q ≤ 18 * n := paddedExponent_total_length_small hp₂ hp₃ hn
  have hlog : max 1 (Q - 1) ≤ L := by
    simpa [Q, L] using paddedExponent_logBound hp₂ hn
  have hpow₂ : 2 ^ depth Q ≤ 2 * L := by
    calc
      2 ^ depth Q ≤ 2 * max 1 (Q - 1) := depth_pow_two_le Q
      _ ≤ 2 * L := Nat.mul_le_mul_left 2 hlog
  calc
    B ≤ 9 * p ^ Q * 2 ^ depth Q := hB
    _ ≤ 9 * (18 * n) * (2 * L) := by gcongr
    _ = 324 * n * L := by ring
end DivisionFree.Fourier
end
section
namespace AlmostLinearModComp.Composition.M
open AlmostLinearModComp.Composition PF DivisionFree DivisionFree.Fourier
attribute [-simp] card_fin card_sum card_prod card_bool card_punit card_zmod
def mExtensionProduct (m n s r : ℕ) (P : List Instr) : List Instr :=
  mSplitInput m n (s ^ r) ++
    (mCyclicProduct m s r ((m / s ^ r : ℕ) : ZMod m) P ++ mCoefficientRecombine m n (s ^ r) ++
      [Instr.comp]) ++ [Instr.comp]
theorem mExtensionProduct_rep (m n : ℕ) [NeZero m] [NeZero n] (s : ℕ) (hs : 0 < s) (r : ℕ)
    [NeZero (s ^ r)] {pP : List Instr} {P : DivisionFree.Circuit (Bool × ZMod m) (ZMod m)}
    (hP : PRep pP P (en (Bool × ZMod m)) (en (ZMod m))) :
    PRep (mExtensionProduct m n s r pP) (extensionProduct m n s hs r P)
      (en (Bool × ZMod (m * n))) (en (ZMod (m * n))) := by
  unfold mExtensionProduct extensionProduct
  exact prep_comp (J := Bool × (Fin (s ^ r) × ZMod m)) (mSplitInput_rep m n (s ^ r))
    (prep_comp (J := Fin (s ^ r) × ZMod m) (mCyclicProduct_rep m s hs r _ hP)
      (mCoefficientRecombine_rep m n (s ^ r)))
def mPrimePowerCircuit (p Q : ℕ) : List Instr :=
  if h : Q ≤ 2 then mCyclicSchoolbook (p ^ Q)
  else mExtensionProduct (p ^ innerExponent Q) (p ^ outerExponent Q) p (outerExponent Q + 1)
    (mPrimePowerCircuit p (innerExponent Q))
termination_by Q
decreasing_by exact innerExponent_lt Q (by omega)
theorem mPrimePowerCircuit_rep (p : ℕ) [NeZero p] (Q : ℕ) :
    PRep (mPrimePowerCircuit p Q) (primePowerCircuit p Q)
      (en (Bool × ZMod (p ^ Q))) (en (ZMod (p ^ Q))) := by
  induction Q using Nat.strong_induction_on with
  | _ Q ih =>
    rw [mPrimePowerCircuit, primePowerCircuit]
    split_ifs with h
    · exact mCyclicSchoolbook_rep _
    · exact castCyclotomicCircuit_rep _
        (mExtensionProduct_rep _ _ _ (NeZero.pos p) _ (ih _ (innerExponent_lt Q (by omega))))
theorem en_finpair (a b : ℕ) (x : Fin a × Fin b) :
    (en (Fin a × Fin b) x).val = (finProdFinEquiv x).val := by
  obtain ⟨i, j⟩ := x
  rw [en_pair, en_fin, en_fin]
  simp [finProdFinEquiv, card_fin]; ring
def mBlockReduction (p m : ℕ) : List Instr :=
  ((List.range (p * m)).map fun q =>
      fSum [Instr.wire [q / m * m + q % m]] (fNeg [Instr.wire [p * m + q % m]])).flatten ++
    [Instr.bundle (p * m)] ++ [Instr.wire ((List.range (p * m)).map fun q => q * 1 + 0)] ++
    [Instr.comp]
theorem mBlockReduction_rep (p m : ℕ) :
    PRep (mBlockReduction p m) (blockReduction p m)
      (en (Fin (p + 1) × Fin m)) (en (Fin p × Fin m)) := by
  unfold mBlockReduction blockReduction
  refine prep_comp (J := (Fin p × Fin m) × PUnit)
    (prep_bundle (J := Fin p × Fin m) _ fun ij => ?_)
    (prep_wire (I := (Fin p × Fin m) × PUnit) (O := Fin p × Fin m) _ _ fun o => by (((try simp) <;>
  (try simp [card_fin, card_sum, card_prod, card_bool, card_punit, card_zmod]) <;> (try omega))))
  obtain ⟨i, j⟩ := ij
  rw [en_pair_div _ _ (card_fin m), en_pair_mod _ _ (card_fin m), en_fin, en_fin]
  refine fSum_rep (prep_wire1 _ _ ?_) (fNeg_rep (prep_wire1 _ _ ?_))
  · rw [en_pair, en_fin, en_fin]; rfl
  · rw [en_pair, en_fin, en_fin]; rfl
def mBlockPadding (p m : ℕ) : List Instr :=
  ((List.range ((p + 1) * m)).map fun q =>
      if q / m = p then [Instr.const 0 1] else [Instr.wire [q / m * m + q % m]]).flatten ++
    [Instr.bundle ((p + 1) * m)] ++
    [Instr.wire ((List.range ((p + 1) * m)).map fun q => q * 1 + 0)] ++ [Instr.comp]
theorem mBlockPadding_rep (p m : ℕ) :
    PRep (mBlockPadding p m) (blockPadding p m)
      (en (Fin p × Fin m)) (en (Fin (p + 1) × Fin m)) := by
  unfold mBlockPadding blockPadding
  refine prep_comp (J := (Fin (p + 1) × Fin m) × PUnit)
    (prep_bundle (J := Fin (p + 1) × Fin m) _ fun ij => ?_)
    (prep_wire (I := (Fin (p + 1) × Fin m) × PUnit) (O := Fin (p + 1) × Fin m) _ _
      fun o => by (((try simp) <;>
  (try simp [card_fin, card_sum, card_prod, card_bool, card_punit, card_zmod]) <;> (try omega))))
  obtain ⟨i, j⟩ := ij
  rw [en_pair_div _ _ (card_fin m), en_pair_mod _ _ (card_fin m), en_fin, en_fin]
  induction i using Fin.lastCases with
  | last =>
    simp only [Fin.val_last, if_true, Fin.lastCases_last]
    exact PRep.zero _ _
  | cast i =>
    simp only [Fin.val_castSucc, Fin.lastCases_castSucc, i.isLt.ne, if_false]
    refine prep_wire1 _ _ ?_
    rw [en_pair, en_fin, en_fin]; rfl
def mBlockNormalize (p m : ℕ) : List Instr := mBlockReduction p m ++ mBlockPadding p m ++ [Instr.comp]
theorem mBlockNormalize_rep (p m : ℕ) :
    PRep (mBlockNormalize p m) (blockNormalize p m)
      (en (Fin (p + 1) × Fin m)) (en (Fin (p + 1) × Fin m)) :=
  prep_comp (J := Fin p × Fin m) (mBlockReduction_rep p m) (mBlockPadding_rep p m)
def mCyclicNormalize (p m : ℕ) : List Instr :=
  [Instr.wire ((List.range ((p + 1) * m)).map fun q => q)] ++ mBlockNormalize p m ++ [Instr.comp] ++
    [Instr.wire ((List.range ((p + 1) * m)).map fun q => q)] ++ [Instr.comp]
theorem mCyclicNormalize_rep (p m : ℕ) [NeZero m] :
    haveI : NeZero ((p + 1) * m) := ⟨Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos p) (NeZero.pos m))⟩
    PRep (mCyclicNormalize p m) (cyclicNormalize p m)
      (en (ZMod ((p + 1) * m))) (en (ZMod ((p + 1) * m))) := by
  haveI : NeZero ((p + 1) * m) := ⟨Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos p) (NeZero.pos m))⟩
  unfold mCyclicNormalize cyclicNormalize
  refine prep_comp (J := Fin (p + 1) × Fin m)
    (prep_comp (J := Fin (p + 1) × Fin m) ?_ (mBlockNormalize_rep p m)) ?_
  · refine prep_wire (I := ZMod ((p + 1) * m)) (O := Fin (p + 1) × Fin m) _ _ fun o => ?_
    rw [en_zmod, en_finpair, show cyclicBlocksEquiv p m o =
      (((finProdFinEquiv o).val : ℕ) : ZMod ((p + 1) * m)) from rfl, ZMod.val_natCast,
      Nat.mod_eq_of_lt (finProdFinEquiv o).isLt]
  · refine prep_wire (I := Fin (p + 1) × Fin m) (O := ZMod ((p + 1) * m)) _ _ fun o => ?_
    rw [en_zmod, en_finpair]
    simp [cyclicBlocksEquiv, cyclicIndexEquiv]
    exact (Nat.mod_add_div _ _).symm
def mPrimeNormalize (p q : ℕ) : List Instr := mCyclicNormalize (p - 1) (p ^ q)
theorem prep_cast_zmod {a b : ℕ} [NeZero a] [NeZero b] (h : a = b) {prog : List Instr}
    {C : DivisionFree.Circuit (ZMod a) (ZMod a)}
    (hC : PRep prog C (en (ZMod a)) (en (ZMod a))) :
    PRep prog (h ▸ C : DivisionFree.Circuit (ZMod b) (ZMod b)) (en (ZMod b)) (en (ZMod b)) := by
  subst h; exact hC
theorem mPrimeNormalize_rep (p q : ℕ) (hp : p.Prime) :
    haveI : NeZero p := ⟨hp.ne_zero⟩
    PRep (mPrimeNormalize p q) (primeNormalize p q hp)
      (en (ZMod (p ^ (q + 1)))) (en (ZMod (p ^ (q + 1)))) := by
  haveI : NeZero p := ⟨hp.ne_zero⟩
  unfold mPrimeNormalize primeNormalize
  exact prep_cast_zmod _ (mCyclicNormalize_rep (p - 1) (p ^ q))
attribute [simp] card_fin card_sum card_prod card_bool card_punit card_zmod
end AlmostLinearModComp.Composition.M
end
section
set_option autoImplicit false
open Turing.MultiTapeTM
namespace AlmostLinearModComp.Composition.PF
open AlmostLinearModComp.Composition FC DivisionFree.Fourier
theorem chain_list (g : ℕ → ℕ) (i Q : ℕ) :
    ((List.range (i + 2)).reverse.map fun j => g^[j] Q) =
      ((List.range (i + 1)).reverse.map fun j => g^[j] (g Q)) ++ [Q] := by
  rw [List.range_succ_eq_map, List.reverse_cons, List.map_append, List.map_reverse, List.map_reverse,
    List.map_map]
  simp only [List.map_cons, List.map_nil, Function.iterate_zero, id_eq]
  congr 2
theorem chain_fold {T : ℕ → List Instr → List Instr} {m : ℕ → List Instr} {g : ℕ → ℕ}
    (S : ℕ → Prop) (hlow : ∀ Q X, S Q → Q ≤ 2 → T Q X = m Q)
    (hhigh : ∀ Q, S Q → 2 < Q → S (g Q) ∧ T Q (m (g Q)) = m Q) :
    ∀ (i Q : ℕ) (init : List Instr), S Q → g^[i] Q ≤ 2 →
      ((List.range (i + 1)).reverse.map fun j => g^[j] Q).foldl (fun P a => T a P) init = m Q
  | 0, Q, init, hS, h2 => by
    have := hlow Q init hS h2
    simpa using this
  | i + 1, Q, init, hS, h2 => by
    rw [chain_list, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hQ : Q ≤ 2
    · exact hlow Q _ hS hQ
    · obtain ⟨hS', hT⟩ := hhigh Q hS (by omega)
      rw [chain_fold S hlow hhigh i (g Q) init hS' (by rwa [← Function.iterate_succ_apply])]
      exact hT
theorem chain_prod {k : ℕ → ℕ} {g : ℕ → ℕ} {B : ℕ → ℕ}
    (hstep : ∀ Q, k Q * B (g Q) ≤ B Q) (hbase : ∀ Q, k Q ≤ B Q) :
    ∀ (i Q : ℕ), (((List.range (i + 1)).reverse.map fun j => g^[j] Q).map k).prod ≤ B Q
  | 0, Q => by simpa using hbase Q
  | i + 1, Q => by
    rw [chain_list, List.map_append, List.prod_append]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, Nat.mul_one]
    calc _ ≤ B (g Q) * k Q := Nat.mul_le_mul_right _ (chain_prod hstep hbase i (g Q))
      _ = k Q * B (g Q) := Nat.mul_comm _ _
      _ ≤ B Q := hstep Q
theorem innerExponent_iter_le : ∀ (i Q : ℕ), innerExponent^[i] Q ≤ max 2 (Q - i)
  | 0, Q => by simp
  | i + 1, Q => by
    rw [Function.iterate_succ_apply]
    have h := innerExponent_iter_le i (innerExponent Q)
    have : innerExponent Q ≤ max 2 (Q - 1) := by unfold innerExponent; omega
    omega
theorem innerExponent_pt : ComputableTidilyInPolyTime innerExponent encUnary encUnary := by
  show ComputableTidilyInPolyTime (fun Q => Q / 2 + 1) encUnary encUnary
  fun_prop
theorem innerIter_pt : ComputableTidilyInPolyTime (fun x : ℕ × ℕ => innerExponent^[x.1] x.2)
    (encPair encUnary encUnary) encUnary :=
  ComputableTidilyInPolyTime.iterate_of_bounded_growth (by fun_prop) (by fun_prop) innerExponent_pt
    (growth := 1) (fun Q => by simp only [encUnary_apply, List.length_replicate]; unfold innerExponent; omega)
def chainL (p c N : ℕ) : List (ℕ × ℕ × ℕ) :=
  (List.range (ulogN p N + 1)).reverse.map fun j => (c, (innerExponent^[j] (ulogN p N), N))
theorem chainL_eq (p c N : ℕ) : chainL p c N =
    ((List.range (ulogN p N + 1)).reverse.map fun j => innerExponent^[j] (ulogN p N)).map
      fun Q => (c, (Q, N)) := by
  rw [chainL, List.map_map]; rfl
theorem chainL_pt (p c : ℕ) : ComputableTidilyInPolyTime (chainL p c) encUnary
    (encList (encPair encUnary (encPair encUnary encUnary))) := by
  show ComputableTidilyInPolyTime (fun N => (List.range (ulogN p N + 1)).reverse.map
    fun j => (c, (innerExponent^[j] (ulogN p N), N))) encUnary _
  have hl : ComputableTidilyInPolyTime (fun N => (List.range (ulogN p N + 1)).reverse) encUnary
      (encList encUnary) :=
    (ComputableTidilyInPolyTime.listReverse encUnary).comp
      (ComputableTidilyInPolyTime.range.comp (by fun_prop))
  have hi : ComputableTidilyInPolyTime (fun q : ℕ × ℕ => innerExponent^[q.2] (ulogN p q.1))
      (encPair encUnary encUnary) encUnary := by
    have h := innerIter_pt.comp (ComputableTidilyInPolyTime.prod (encIn := encPair encUnary encUnary)
      (f := fun q : ℕ × ℕ => q.2) (g := fun q : ℕ × ℕ => ulogN p q.1) (by fun_prop) (by fun_prop))
    exact h
  exact ComputableTidilyInPolyTime.mapWithInput hl
    (ComputableTidilyInPolyTime.prod (ComputableTidilyInPolyTime.const c)
      (ComputableTidilyInPolyTime.prod hi (by fun_prop)))
theorem pow_ulog_le_succ {p : ℕ} (hp : 2 ≤ p) (N : ℕ) : p ^ ulogN p N ≤ N + 1 := by
  rw [ulogN_eq hp]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact (Nat.pow_log_le_self p (by omega)).trans (by omega)
end AlmostLinearModComp.Composition.PF
end
section
set_option autoImplicit false
open Turing.MultiTapeTM
namespace AlmostLinearModComp.Composition.PF
open AlmostLinearModComp.Composition FC M DivisionFree.Fourier
def nExt (m n s r R ev : ℕ) (P : List Instr) : List Instr :=
  nSplitInput m n R ++ (nCyclicProduct m s r R ev P ++ nRecombine m n R ++ [Instr.comp]) ++
    [Instr.comp]
theorem mExtensionProduct_eq (m n s r : ℕ) [NeZero m] (hs : 2 ≤ s) (P : List Instr) :
    mExtensionProduct m n s r P = nExt m n s r (s ^ r) (m / s ^ r % m) P := by
  simp only [mExtensionProduct, nExt, mSplitInput_eq, mCoefficientRecombine_eq,
    mCyclicProduct_eq m s r hs, ZMod.val_natCast]
theorem sz_nExt (m n s r R ev : ℕ) (P : List Instr) :
    sz (nExt m n s r R ev P) = sz (nExt m n s r R ev []) + R * sz P := by
  simp only [nExt, sz_append]
  rw [sz_nCyclicProduct _ _ _ _ _ P]
  ring
theorem nExt_pt {γ : Type} {encIn : γ ↪ List Bool} {m n s r R ev : γ → ℕ} {P : γ → List Instr}
    (hm : ComputableTidilyInPolyTime m encIn encUnary) (hn : ComputableTidilyInPolyTime n encIn encUnary)
    (hs : ComputableTidilyInPolyTime s encIn encUnary) (hr : ComputableTidilyInPolyTime r encIn encUnary)
    (hR : ComputableTidilyInPolyTime R encIn encUnary) (hev : ComputableTidilyInPolyTime ev encIn encUnary)
    (hP : ComputableTidilyInPolyTime P encIn encProg) :
    ComputableTidilyInPolyTime (fun x => nExt (m x) (n x) (s x) (r x) (R x) (ev x) (P x)) encIn encProg :=
  app (app (nSplitInput_pt hm hn hR) (app (app (nCyclicProduct_pt hm hs hr hR hev hP)
    (nRecombine_pt hm hn hR)) (cP _))) (cP _)
abbrev cp (p j N : ℕ) : ℕ := cpowN p j (N + 1)
def pStep (a : ℕ × ℕ × ℕ) (P : List Instr) : List Instr :=
  if a.2.1 ≤ 2 then nSchoolbook (cp a.1 a.2.1 a.2.2)
  else nExt (cp a.1 (innerExponent a.2.1) a.2.2) (cp a.1 (outerExponent a.2.1) a.2.2) a.1
    (outerExponent a.2.1 + 1) (cp a.1 (outerExponent a.2.1 + 1) a.2.2)
    (cp a.1 (innerExponent a.2.1) a.2.2 / cp a.1 (outerExponent a.2.1 + 1) a.2.2 %
      cp a.1 (innerExponent a.2.1) a.2.2) P
def pK (a : ℕ × ℕ × ℕ) : ℕ := if a.2.1 ≤ 2 then 1 else max (cp a.1 (outerExponent a.2.1 + 1) a.2.2) 1
theorem pStep_pt : ComputableTidilyInPolyTime (fun q : List Instr × (ℕ × ℕ × ℕ) => pStep q.2 q.1)
    (encPair encProg (encPair encUnary (encPair encUnary encUnary))) encProg := by
  have hin : ComputableTidilyInPolyTime (fun q : List Instr × (ℕ × ℕ × ℕ) => innerExponent q.2.2.1)
      (encPair encProg (encPair encUnary (encPair encUnary encUnary))) encUnary :=
    innerExponent_pt.comp (by fun_prop)
  have hout : ComputableTidilyInPolyTime (fun q : List Instr × (ℕ × ℕ × ℕ) => outerExponent q.2.2.1)
      (encPair encProg (encPair encUnary (encPair encUnary encUnary))) encUnary := by
    show ComputableTidilyInPolyTime (fun q : List Instr × (ℕ × ℕ × ℕ) => q.2.2.1 - innerExponent q.2.2.1)
      _ _
    fun_prop
  unfold pStep
  refine ComputableTidilyInPolyTime.ite_decide (ComputableTidilyInPolyTime.unary_le' (by fun_prop)
    (by fun_prop)) (nSchoolbook_pt (by fun_prop)) ?_
  exact nExt_pt (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (by fun_prop)
theorem sz_pStep (a : ℕ × ℕ × ℕ) (P : List Instr) : sz (pStep a P) ≤ sz (pStep a []) + pK a * sz P := by
  unfold pStep pK
  split_ifs
  · omega
  · rw [sz_nExt _ _ _ _ _ _ P]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_max_left _ _)) _
def pGen (p N : ℕ) : List Instr := (chainL p p N).foldl (fun P a => pStep a P) []
theorem cp_eq {p j N : ℕ} (h : p ^ j ≤ N + 1) : cp p j N = p ^ j := cpowN_eq h
theorem pGen_eq {p : ℕ} (hp : 2 ≤ p) (N : ℕ) : pGen p N = mPrimePowerCircuit p (Nat.log p N) := by
  have hpos : ∀ j, 0 < p ^ j := fun j => Nat.pow_pos (by omega)
  rw [pGen, chainL_eq, List.foldl_map, ← ulogN_eq hp]
  refine chain_fold (T := fun Q P => pStep (p, (Q, N)) P) (m := mPrimePowerCircuit p)
    (fun Q => p ^ Q ≤ N + 1) ?_ ?_ _ _ _ (pow_ulog_le_succ hp N) ?_
  · intro Q X hS hQ
    have : NeZero (p ^ Q) := ⟨(hpos Q).ne'⟩
    simp only [pStep, if_pos hQ, cp_eq hS]
    rw [mPrimePowerCircuit, dif_pos hQ, mCyclicSchoolbook_eq]
  · intro Q hS hQ
    have hi : innerExponent Q ≤ Q := by unfold innerExponent; omega
    have ho : outerExponent Q + 1 ≤ Q := by unfold outerExponent innerExponent; omega
    have ho' : outerExponent Q ≤ Q := by omega
    have le : ∀ j, j ≤ Q → p ^ j ≤ N + 1 := fun j hj => (Nat.pow_le_pow_right (by omega) hj).trans hS
    refine ⟨le _ hi, ?_⟩
    have : NeZero (p ^ innerExponent Q) := ⟨(hpos _).ne'⟩
    simp only [pStep, if_neg (show ¬ Q ≤ 2 by omega), cp_eq (le _ hi), cp_eq (le _ ho),
      cp_eq (le _ ho')]
    rw [mPrimePowerCircuit.eq_def p Q, dif_neg (show ¬ Q ≤ 2 by omega), mExtensionProduct_eq _ _ _ _ hp]
  · have := innerExponent_iter_le (ulogN p N) (ulogN p N)
    simp at this; omega
theorem pK_prod {p : ℕ} (hp : 2 ≤ p) (N : ℕ) : ((chainL p p N).map pK).prod ≤ p ^ 4 * (N + 1) ^ 2 := by
  have hp1 : 1 ≤ p := by omega
  have key : (((List.range (ulogN p N + 1)).reverse.map fun j => innerExponent^[j] (ulogN p N)).map
      (fun Q => pK (p, (Q, N)))).prod ≤ p ^ (2 * max (ulogN p N) 2) := by
    refine chain_prod (k := fun Q => pK (p, (Q, N))) (B := fun Q => p ^ (2 * max Q 2)) ?_ ?_ _ _
    · intro Q
      simp only [pK]
      split_ifs with hQ
      · rw [Nat.one_mul]
        exact Nat.pow_le_pow_right hp1 (by unfold innerExponent; omega)
      · have hk : max (cp p (outerExponent Q + 1) N) 1 ≤ p ^ (outerExponent Q + 1) :=
          max_le (min_le_left _ _) (Nat.one_le_pow _ _ (by omega))
        calc _ ≤ p ^ (outerExponent Q + 1) * p ^ (2 * max (innerExponent Q) 2) :=
              Nat.mul_le_mul_right _ hk
          _ = p ^ (outerExponent Q + 1 + 2 * max (innerExponent Q) 2) := (pow_add _ _ _).symm
          _ ≤ p ^ (2 * max Q 2) := Nat.pow_le_pow_right hp1 (by
              unfold outerExponent innerExponent; omega)
    · intro Q
      simp only [pK]
      split_ifs with hQ
      · exact Nat.one_le_pow _ _ (by omega)
      · exact (max_le (min_le_left _ _) (Nat.one_le_pow _ _ (by omega))).trans
          (Nat.pow_le_pow_right hp1 (by unfold outerExponent innerExponent; omega))
  rw [chainL_eq, List.map_map]
  refine key.trans ?_
  calc p ^ (2 * max (ulogN p N) 2) ≤ p ^ (4 + 2 * ulogN p N) :=
        Nat.pow_le_pow_right hp1 (by omega)
    _ = p ^ 4 * (p ^ ulogN p N) ^ 2 := by rw [pow_add, ← pow_mul, Nat.mul_comm (ulogN p N) 2]
    _ ≤ p ^ 4 * (N + 1) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (pow_ulog_le_succ hp N) 2)
theorem pGen_pt {p : ℕ} (hp : 2 ≤ p) : ComputableTidilyInPolyTime (pGen p) encUnary encProg :=
  linFold_pt (chainL_pt p p) (ComputableTidilyInPolyTime.const []) pStep_pt sz_pStep
    (fun a => by unfold pK; split_ifs <;> simp)
    ((PolyBounded.const (p ^ 4)).mul (((PolyBounded.self).add (PolyBounded.const 1)).pow 2 |>.mono
      (fun N => by simp)))
    (pK_prod hp)
theorem mPrimePowerCircuit_pt (p : ℕ) (hp : 2 ≤ p) :
    ComputableTidilyInPolyTime (fun N => mPrimePowerCircuit p (Nat.log p N)) encUnary encProg := by
  have e : (fun N => mPrimePowerCircuit p (Nat.log p N)) = pGen p := funext fun N => (pGen_eq hp N).symm
  rw [e]
  exact pGen_pt hp
section
variable {γ : Type} {encIn : γ ↪ List Bool}
variable {p m : γ → ℕ} (hp : ComputableTidilyInPolyTime p encIn encUnary)
  (hm : ComputableTidilyInPolyTime m encIn encUnary)
include hp hm
theorem mBlockReduction_pt :
    ComputableTidilyInPolyTime (fun x => mBlockReduction (p x) (m x)) encIn encProg := by
  show ComputableTidilyInPolyTime (fun x => ((List.range (p x * m x)).map fun q =>
      fSum [Instr.wire [q / m x * m x + q % m x]] (fNeg [Instr.wire [p x * m x + q % m x]])).flatten ++
    [Instr.bundle (p x * m x)] ++ [Instr.wire ((List.range (p x * m x)).map fun q => q * 1 + 0)] ++
    [Instr.comp]) encIn encProg
  refine app (app (app (flatR_pt (by fun_prop) ?_) (bundle1 (by fun_prop)))
    (wireTab_pt (by fun_prop) (by fun_prop))) (cP _)
  exact fSum_pt (wire1_pt (by fun_prop)) (fNeg_pt (wire1_pt (by fun_prop)))
theorem mBlockPadding_pt :
    ComputableTidilyInPolyTime (fun x => mBlockPadding (p x) (m x)) encIn encProg := by
  show ComputableTidilyInPolyTime (fun x => ((List.range ((p x + 1) * m x)).map fun q =>
      if q / m x = p x then [Instr.const 0 1] else [Instr.wire [q / m x * m x + q % m x]]).flatten ++
    [Instr.bundle ((p x + 1) * m x)] ++
    [Instr.wire ((List.range ((p x + 1) * m x)).map fun q => q * 1 + 0)] ++ [Instr.comp]) encIn encProg
  refine app (app (app (flatR_pt (by fun_prop) ?_) (bundle1 (by fun_prop)))
    (wireTab_pt (by fun_prop) (by fun_prop))) (cP _)
  exact ComputableTidilyInPolyTime.ite_decide (decEq_pt (by fun_prop) (by fun_prop)) (cP _)
    (wire1_pt (by fun_prop))
theorem mCyclicNormalize_pt :
    ComputableTidilyInPolyTime (fun x => mCyclicNormalize (p x) (m x)) encIn encProg := by
  show ComputableTidilyInPolyTime (fun x =>
    [Instr.wire ((List.range ((p x + 1) * m x)).map fun q => q)] ++
      (mBlockReduction (p x) (m x) ++ mBlockPadding (p x) (m x) ++ [Instr.comp]) ++ [Instr.comp] ++
    [Instr.wire ((List.range ((p x + 1) * m x)).map fun q => q)] ++ [Instr.comp]) encIn encProg
  exact app (app (app (app (wireTab_pt (by fun_prop) (by fun_prop))
    (app (app (mBlockReduction_pt hp hm) (mBlockPadding_pt hp hm)) (cP _))) (cP _))
    (wireTab_pt (by fun_prop) (by fun_prop))) (cP _)
end
theorem mPrimeNormalize_pt (p : ℕ) (hp : 2 ≤ p) :
    ComputableTidilyInPolyTime (fun N => mPrimeNormalize p (Nat.log p N)) encUnary encProg := by
  have e : (fun N => mPrimeNormalize p (Nat.log p N)) =
      fun N => mCyclicNormalize (p - 1) (cpowN p (ulogN p N) (N + 1)) := by
    funext N
    rw [mPrimeNormalize, cpowN_eq (pow_ulog_le_succ hp N), ulogN_eq hp]
  rw [e]
  exact mCyclicNormalize_pt (by fun_prop) (by fun_prop)
end AlmostLinearModComp.Composition.PF
end
section
set_option autoImplicit false
open Turing.MultiTapeTM
namespace AlmostLinearModComp.Composition.PF
open AlmostLinearModComp.Composition FC M DivisionFree DivisionFree.Fourier
def ppsStep (s : ℕ × ℕ) : ℕ × ℕ :=
  if s.1 ≤ 2 then s else (s.1 / 2 + 1, s.2 + (s.1 - (s.1 / 2 + 1)) + 1)
theorem primePowerScale_unfold (Q : ℕ) :
    primePowerScale Q = if Q ≤ 2 then 0 else primePowerScale (Q / 2 + 1) + (Q - (Q / 2 + 1)) + 1 := by
  rw [primePowerScale]
  by_cases h : Q ≤ 2
  · simp [h]
  · simp [h, innerExponent, outerExponent]
theorem ppsStep_inv (s : ℕ × ℕ) :
    (ppsStep s).2 + primePowerScale (ppsStep s).1 = s.2 + primePowerScale s.1 := by
  unfold ppsStep
  by_cases h : s.1 ≤ 2
  · simp [h]
  · rw [if_neg h, primePowerScale_unfold s.1, if_neg h]
    simp only
    omega
theorem ppsStep_fst (t : ℕ × ℕ) : (ppsStep t).1 ≤ max 2 (t.1 - 1) := by
  unfold ppsStep
  by_cases h : t.1 ≤ 2
  · rw [if_pos h]; omega
  · rw [if_neg h]; simp only; omega
theorem ppsIter_fst (i : ℕ) (s : ℕ × ℕ) : (ppsStep^[i] s).1 ≤ max 2 (s.1 - i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := ppsStep_fst (ppsStep^[i] s)
    omega
theorem ppsIter_inv (i : ℕ) (s : ℕ × ℕ) :
    (ppsStep^[i] s).2 + primePowerScale (ppsStep^[i] s).1 = s.2 + primePowerScale s.1 := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply', ppsStep_inv, ih]
theorem primePowerScale_eq_iter (Q : ℕ) : primePowerScale Q = (ppsStep^[Q] (Q, 0)).2 := by
  have h1 := ppsIter_inv Q (Q, 0)
  have h2 := ppsIter_fst Q (Q, 0)
  have h3 : primePowerScale (ppsStep^[Q] (Q, 0)).1 = 0 := by
    rw [primePowerScale_unfold, if_pos (by simp at h2; omega)]
  rw [h3] at h1
  simp at h1
  omega
theorem primePowerScale_le (Q : ℕ) : primePowerScale Q ≤ 2 * Q := by
  induction Q using Nat.strong_induction_on with
  | _ Q ih =>
    rw [primePowerScale_unfold]
    by_cases h : Q ≤ 2
    · simp [h]
    · rw [if_neg h]
      have := ih (Q / 2 + 1) (by omega)
      omega
theorem ppsStep_pt : ComputableTidilyInPolyTime ppsStep (encPair encUnary encUnary)
    (encPair encUnary encUnary) := by
  have e : ppsStep = fun s : ℕ × ℕ =>
      if s.1 ≤ 2 then s else (s.1 / 2 + 1, s.2 + (s.1 - (s.1 / 2 + 1)) + 1) := rfl
  rw [e]
  have hc : ComputableTidilyInPolyTime (fun s : ℕ × ℕ => decide (s.1 ≤ 2))
      (encPair encUnary encUnary) encBool :=
    ComputableTidilyInPolyTime.unary_le' (by fun_prop) (by fun_prop)
  exact ComputableTidilyInPolyTime.ite_decide hc (by fun_prop) (by fun_prop)
theorem len_encPair_unary (s : ℕ × ℕ) : (encPair encUnary encUnary s).length = 2 * s.1 + 1 + s.2 := by
  simp [encPair, encUnary_apply]
theorem primePowerScale_pt : ComputableTidilyInPolyTime primePowerScale encUnary encUnary := by
  have e : primePowerScale = fun Q => ((fun (_ : ℕ) (s : ℕ × ℕ) => ppsStep s) Q)^[Q] (Q, 0) |>.2 := by
    funext Q; exact primePowerScale_eq_iter Q
  rw [e]
  have h := ComputableTidilyInPolyTime.iterateWith_of_bounded_growth
    (encIn := encUnary) (encState := encPair encUnary encUnary)
    (par := fun Q : ℕ => Q) (count := fun Q => Q) (init := fun Q => (Q, 0))
    (step := fun (_ : ℕ) (s : ℕ × ℕ) => ppsStep s)
    (encPar := encUnary) (by fun_prop) (by fun_prop) (by fun_prop)
    (ppsStep_pt.comp (ComputableTidilyInPolyTime.snd encUnary (encPair encUnary encUnary)))
    (growth := fun _ => 0) (PolyBounded.const 0)
    (fun x s => by
      rw [len_encPair_unary, len_encPair_unary]
      unfold ppsStep
      by_cases h : s.1 ≤ 2
      · rw [if_pos h]; omega
      · rw [if_neg h]; simp only; omega)
  have h2 := (ComputableTidilyInPolyTime.snd encUnary encUnary).comp h
  exact h2
theorem pow_log_add_le (p n k : ℕ) (_hp : 2 ≤ p) :
    p ^ (Nat.log p (2 * n) + k) ≤ p ^ k * (2 * n) + p ^ k := by
  rw [pow_add]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h1 := Nat.pow_log_le_self p (show 2 * n ≠ 0 by omega)
    have h2 := Nat.mul_le_mul_right (p ^ k) h1
    rw [Nat.mul_comm (2 * n)] at h2
    omega
theorem scale_pow_le (p n : ℕ) (hp : 2 ≤ p) :
    p ^ primePowerScale (paddedExponent p n) ≤
      (p ^ 2 * (2 * n) + p ^ 2) * (p ^ 2 * (2 * n) + p ^ 2) := by
  calc p ^ primePowerScale (paddedExponent p n) ≤ p ^ (2 * paddedExponent p n) :=
        Nat.pow_le_pow_right (by omega) (primePowerScale_le _)
    _ = p ^ paddedExponent p n * p ^ paddedExponent p n := by rw [Nat.two_mul, pow_add]
    _ ≤ _ := Nat.mul_le_mul (pow_log_add_le p n 2 hp) (pow_log_add_le p n 2 hp)
section
variable {γ : Type} {encIn : γ ↪ List Bool}
theorem natLog_pt' (p : ℕ) (hp : 2 ≤ p) {N : γ → ℕ} (hN : ComputableTidilyInPolyTime N encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => Nat.log p (N x)) encIn encUnary := by
  have e : (fun x => Nat.log p (N x)) = fun x => ulogN p (N x) := by
    funext x; exact (ulogN_eq hp _).symm
  rw [e]; fun_prop
theorem powLog_pt' (p k : ℕ) (hp : 2 ≤ p) {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => p ^ (Nat.log p (2 * n x) + k)) encIn encUnary := by
  have e : (fun x => p ^ (Nat.log p (2 * n x) + k)) = fun x =>
      cpowN p (Nat.log p (2 * n x) + k) (p ^ k * (2 * n x) + p ^ k) := by
    funext x; exact (cpowN_eq (pow_log_add_le p (n x) k hp)).symm
  rw [e]
  have h := natLog_pt' p hp (N := fun x => 2 * n x) (by fun_prop)
  fun_prop
theorem paddedExponent_pt' (p : ℕ) (hp : 2 ≤ p) {n : γ → ℕ}
    (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => paddedExponent p (n x)) encIn encUnary := by
  have e : (fun x => paddedExponent p (n x)) = fun x => Nat.log p (2 * n x) + 2 := rfl
  rw [e]
  have h := natLog_pt' p hp (N := fun x => 2 * n x) (by fun_prop)
  fun_prop
theorem scaleExp_pt' (p : ℕ) (hp : 2 ≤ p) {n : γ → ℕ}
    (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => primePowerScale (paddedExponent p (n x))) encIn encUnary :=
  primePowerScale_pt.comp (paddedExponent_pt' p hp hn)
theorem scalePow_pt' (p : ℕ) (hp : 2 ≤ p) {n : γ → ℕ}
    (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => p ^ primePowerScale (paddedExponent p (n x))) encIn encUnary := by
  have e : (fun x => p ^ primePowerScale (paddedExponent p (n x))) = fun x =>
      cpowN p (primePowerScale (paddedExponent p (n x)))
        ((p ^ 2 * (2 * n x) + p ^ 2) * (p ^ 2 * (2 * n x) + p ^ 2)) := by
    funext x; exact (cpowN_eq (scale_pow_le p (n x) hp)).symm
  rw [e]
  have h := scaleExp_pt' p hp hn
  fun_prop
theorem intNegCast_pt' {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => -((n x : ℕ) : ℤ)) encIn encIntBin := by
  have hw : ComputableTidilyInPolyTime (fun x => decide (0 < n x) :: (n x).bits) encIn encBits :=
    ComputableTidilyInPolyTime.bitsCons
      (ComputableTidilyInPolyTime.unary_lt' (ComputableTidilyInPolyTime.const 0) hn)
      (ComputableTidilyInPolyTime.natBits.comp (ComputableTidilyInPolyTime.unary_to_binary.comp hn))
  exact ComputableTidilyInPolyTime.of_enc_eq hw (fun x => by simp)
end
def bzU (a b : ℕ) : ℕ := 2 ^ (a * (3 ^ b - 3 ^ b / 3 - 1)) % 3 ^ b
theorem totient_three_pow (b : ℕ) : Nat.totient (3 ^ b) = 3 ^ b - 3 ^ b / 3 := by
  cases b with
  | zero => simp
  | succ c =>
    rw [Nat.totient_prime_pow_succ Nat.prime_three, pow_succ, Nat.mul_div_cancel _ (by norm_num)]
    omega
theorem bz_modeq (a b : ℕ) : bzU a b * 2 ^ a ≡ 1 [MOD 3 ^ b] := by
  have hφ : 1 ≤ Nat.totient (3 ^ b) := Nat.totient_pos.2 (by positivity)
  have hcop : Nat.Coprime 2 (3 ^ b) := Nat.Coprime.pow_right b (by norm_num)
  have h1 : bzU a b * 2 ^ a ≡ 2 ^ (a * (Nat.totient (3 ^ b) - 1)) * 2 ^ a [MOD 3 ^ b] := by
    unfold bzU; rw [totient_three_pow]
    exact Nat.ModEq.mul_right _ (Nat.mod_modEq _ _)
  have h2 : 2 ^ (a * (Nat.totient (3 ^ b) - 1)) * 2 ^ a = (2 ^ Nat.totient (3 ^ b)) ^ a := by
    rw [← pow_add, ← pow_mul]
    congr 1
    have : a * (Nat.totient (3 ^ b) - 1) + a = a * Nat.totient (3 ^ b) := by
      rw [Nat.mul_sub, Nat.mul_one]
      have : a ≤ a * Nat.totient (3 ^ b) := Nat.le_mul_of_pos_right a hφ
      omega
    rw [this, Nat.mul_comm]
  rw [h2] at h1
  refine h1.trans ?_
  have h3 := (Nat.ModEq.pow_totient hcop).pow a
  simpa using h3
theorem twoThreeBoundedU_eq (a b : ℕ) : twoThreeBoundedU a b = ((bzU a b : ℕ) : ℤ) := by
  have hB : (0 : ℤ) < 3 ^ b := by positivity
  have hid := boundedTwoThree_identity a b
  have hU0 : 0 ≤ boundedTwoThreeU a b := Int.emod_nonneg _ hB.ne'
  have hU1 : boundedTwoThreeU a b < 3 ^ b := Int.emod_lt_of_pos _ hB
  have hu : bzU a b < 3 ^ b := Nat.mod_lt _ (by positivity)
  have hd : ((3 ^ b : ℕ) : ℤ) ∣ ((bzU a b * 2 ^ a : ℕ) : ℤ) - ((1 : ℕ) : ℤ) :=
    Nat.modEq_iff_dvd.mp (bz_modeq a b).symm
  push_cast at hd
  have hdiff : ((bzU a b : ℕ) : ℤ) - boundedTwoThreeU a b =
      boundedTwoThreeU a b * (((bzU a b : ℕ) : ℤ) * 2 ^ a - 1) +
        ((bzU a b : ℕ) : ℤ) * boundedTwoThreeV a b * 3 ^ b := by
    linear_combination (-((bzU a b : ℕ) : ℤ)) * hid
  have hdvd : (3 : ℤ) ^ b ∣ ((bzU a b : ℕ) : ℤ) - boundedTwoThreeU a b := by
    rw [hdiff]; exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_left _ _)
  have hu' : ((bzU a b : ℕ) : ℤ) < 3 ^ b := by exact_mod_cast hu
  have hu0 : (0 : ℤ) ≤ ((bzU a b : ℕ) : ℤ) := by positivity
  have h0 := Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.mpr ⟨by omega, by omega⟩)
  show boundedTwoThreeU a b = _
  omega
def bzV (a b : ℕ) : ℤ :=
  if bzU a b = 0 then 1 else -(((bzU a b * 2 ^ a - 1) / 3 ^ b : ℕ) : ℤ)
theorem twoThreeBoundedV_eq (a b : ℕ) : twoThreeBoundedV a b = bzV a b := by
  have hid := boundedTwoThree_identity a b
  rw [show boundedTwoThreeU a b = _ from twoThreeBoundedU_eq a b] at hid
  have hB : (0 : ℤ) < 3 ^ b := by positivity
  unfold bzV
  split_ifs with h0
  · rw [h0] at hid
    simp only [Nat.cast_zero, zero_mul, zero_add] at hid
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hid with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h1
    · exfalso; linarith
  · have hmod := bz_modeq a b
    have h1 : 1 ≤ bzU a b * 2 ^ a := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero h0 (by positivity))
    have hdvd : 3 ^ b ∣ bzU a b * 2 ^ a - 1 := (Nat.modEq_iff_dvd' h1).mp hmod.symm
    have hW : (bzU a b * 2 ^ a - 1) / 3 ^ b * 3 ^ b = bzU a b * 2 ^ a - 1 := Nat.div_mul_cancel hdvd
    have hWz : (((bzU a b * 2 ^ a - 1) / 3 ^ b : ℕ) : ℤ) * 3 ^ b = ((bzU a b : ℕ) : ℤ) * 2 ^ a - 1 := by
      generalize (bzU a b * 2 ^ a - 1) / 3 ^ b = W at hW ⊢
      have := congrArg (fun t : ℕ => (t : ℤ)) hW
      push_cast [Nat.cast_sub h1] at this
      exact this
    have hz : (twoThreeBoundedV a b + (((bzU a b * 2 ^ a - 1) / 3 ^ b : ℕ) : ℤ)) * 3 ^ b = 0 := by
      linear_combination hid + hWz
    rcases mul_eq_zero.mp hz with h | h
    · linarith
    · exact absurd h hB.ne'
section
variable {γ : Type} {encIn : γ ↪ List Bool}
theorem bzU_eq_modpow (a b : ℕ) : bzU a b = modpowN 2 (a * (3 ^ b - 3 ^ b / 3 - 1)) (3 ^ b) 1 := by
  rw [modpowN_eq (by positivity), Nat.mul_one]; rfl
theorem bzU_pt' {a b B : γ → ℕ} (ha : ComputableTidilyInPolyTime a encIn encUnary)
    (hB : ComputableTidilyInPolyTime B encIn encUnary) (hBb : ∀ x, B x = 3 ^ b x) :
    ComputableTidilyInPolyTime (fun x => bzU (a x) (b x)) encIn encUnary := by
  have e : (fun x => bzU (a x) (b x)) = fun x => modpowN 2 (a x * (B x - B x / 3 - 1)) (B x) 1 := by
    funext x; rw [bzU_eq_modpow, hBb]
  rw [e]; fun_prop
theorem bzV_pt' {a b A B : γ → ℕ} (ha : ComputableTidilyInPolyTime a encIn encUnary)
    (hA : ComputableTidilyInPolyTime A encIn encUnary) (hAa : ∀ x, A x = 2 ^ a x)
    (hB : ComputableTidilyInPolyTime B encIn encUnary) (hBb : ∀ x, B x = 3 ^ b x) :
    ComputableTidilyInPolyTime (fun x => bzV (a x) (b x)) encIn encIntBin := by
  have hu := bzU_pt' ha hB hBb
  have e : (fun x => bzV (a x) (b x)) = fun x => if bzU (a x) (b x) = 0 then (1 : ℤ)
      else -(((bzU (a x) (b x) * A x - 1) / B x : ℕ) : ℤ) := by
    funext x; rw [bzV, hAa, hBb]
  rw [e]
  have hw : ComputableTidilyInPolyTime (fun x => (bzU (a x) (b x) * A x - 1) / B x) encIn encUnary := by
    fun_prop
  exact ComputableTidilyInPolyTime.ite_decide (mdDecEq_pt hu (by fun_prop))
    (ComputableTidilyInPolyTime.const _) (intNegCast_pt' hw)
theorem fastU_pt' {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => twoThreeBoundedU (primePowerScale (paddedExponent 2 (n x)))
      (primePowerScale (paddedExponent 3 (n x)))) encIn encIntBin := by
  have e : (fun x => twoThreeBoundedU (primePowerScale (paddedExponent 2 (n x)))
      (primePowerScale (paddedExponent 3 (n x)))) = fun x =>
      ((bzU (primePowerScale (paddedExponent 2 (n x))) (primePowerScale (paddedExponent 3 (n x))) : ℕ) : ℤ) := by
    funext x; exact twoThreeBoundedU_eq _ _
  rw [e]
  exact intCast_unary_pt' (bzU_pt' (scaleExp_pt' 2 le_rfl hn) (scalePow_pt' 3 (by norm_num) hn)
    (fun _ => rfl))
theorem fastV_pt' {n : γ → ℕ} (hn : ComputableTidilyInPolyTime n encIn encUnary) :
    ComputableTidilyInPolyTime (fun x => twoThreeBoundedV (primePowerScale (paddedExponent 2 (n x)))
      (primePowerScale (paddedExponent 3 (n x)))) encIn encIntBin := by
  have e : (fun x => twoThreeBoundedV (primePowerScale (paddedExponent 2 (n x)))
      (primePowerScale (paddedExponent 3 (n x)))) = fun x =>
      bzV (primePowerScale (paddedExponent 2 (n x))) (primePowerScale (paddedExponent 3 (n x))) := by
    funext x; exact twoThreeBoundedV_eq _ _
  rw [e]
  exact bzV_pt' (scaleExp_pt' 2 le_rfl hn) (scalePow_pt' 2 le_rfl hn) (fun _ => rfl)
    (scalePow_pt' 3 (by norm_num) hn) (fun _ => rfl)
end
end AlmostLinearModComp.Composition.PF
end


