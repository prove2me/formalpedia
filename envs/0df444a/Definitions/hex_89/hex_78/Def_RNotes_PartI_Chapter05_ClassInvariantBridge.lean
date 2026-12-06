-- Prove2me | Definitions.hex_89.hex_78.Def_RNotes_PartI_Chapter05_ClassInvariantBridge
-- name    : RNotes_PartI_Chapter05_ClassInvariantBridge
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T22:08:05.985055+00:00
-- url     : https://prove2.me/theorems/89786f96-e920-5b98-802c-f62cb7132f11
-- title:
--   Lost Notebook formalization support module PartI.Chapter05.ClassInvariantBridge
-- statement:
--   Support module `RNotes.PartI.Chapter05.ClassInvariantBridge` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 13 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter05.ClassInvariantBridge of the rnote repository at 163a232e.

import Definitions.hex_fa.hex_be.Def_RNotes_PartI_Chapter05_ThetaConstants
import Definitions.hex_b7.hex_34.Def_RNotes_PartI_Chapter05_EllipticAGM

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Class-invariant bridge: theta uniformization of the singular modulus

Part of the statement split of Entries 5.4.1-5.4.4 (Andrews--Berndt, Lost Notebook I,
Section 5.4; Berndt, Notebooks V, Chapter 34). The nome convention is q = exp(pi i tau).
Real powers have real exponents.

Proof roadmap (statements checked numerically at 40-50 digits, 2026-12-01): ChatGPT answer Q18505,
section 2, in chatgpt-answers/Q18505-1dd3eb22.md. The nonvanishing of convergent products is
`RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one` (Foundation/AnalyticQBinomial.lean).
-/

namespace RNotes.PartI.Chapter05.ClassInvariantBridge

open RNotes
open RNotes.PartI.Chapter05.ClassInvariantDefs
open RNotes.PartI.Chapter05.ThetaConstants
open RNotes.PartI.Chapter05.EllipticAGM
open Filter Topology
open scoped NNReal

/-- Nome of the elliptic integral associated with k. -/
noncomputable def ellipticNome (k : ℝ) : ℝ :=
  ratioNome (completeEllipticK (compl k) / completeEllipticK k)

private lemma bridge_ratioNome_pos (r : ℝ) : 0 < ratioNome r := by
  unfold ratioNome
  exact Real.exp_pos _

private lemma bridge_ratioNome_lt_one (r : ℝ) (hr : 0 < r) :
    ratioNome r < 1 := by
  unfold ratioNome
  apply Real.exp_lt_one_iff.mpr
  have h := mul_pos Real.pi_pos hr
  linarith only [h]

private lemma bridge_compl_range (k : ℝ) (hk0 : 0 < k) (hk1 : k < 1) :
    0 < compl k ∧ compl k < 1 := by
  have hrad : 0 < 1 - k ^ 2 := by
    have h := mul_pos (sub_pos.mpr hk1) (show 0 < 1 + k by linarith)
    nlinarith only [h]
  unfold ClassInvariantDefs.compl
  refine ⟨Real.sqrt_pos.mpr hrad, (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 1)).2 ?_⟩
  nlinarith only [pow_pos hk0 2]

private lemma bridge_ellipticK_pos (k : ℝ) (hk0 : 0 < k) (hk1 : k < 1) :
    0 < completeEllipticK k := by
  rw [ellipticK_eq_agm k hk0.le hk1]
  have h := NNReal.agm_pos (show 0 < (1 : ℝ≥0) by norm_num)
    (Real.toNNReal_pos.mpr (bridge_compl_range k hk0 hk1).1)
  have h' : 0 < (NNReal.agm 1 (Real.toNNReal (compl k)) : ℝ) := by
    exact_mod_cast h
  exact div_pos Real.pi_pos (mul_pos (by norm_num) h')

private noncomputable def bridge_thetaPair (q : ℝ) : ℝ≥0 × ℝ≥0 :=
  (Real.toNNReal (thetaFour q ^ 2), Real.toNNReal (thetaThree q ^ 2))

private lemma bridge_thetaPair_step (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (NNReal.sqrt ((bridge_thetaPair q).1 * (bridge_thetaPair q).2),
      ((bridge_thetaPair q).1 + (bridge_thetaPair q).2) / 2) =
        bridge_thetaPair (q ^ 2) := by
  have hq20 : 0 < q ^ 2 := pow_pos hq0 _
  have hq21 : q ^ 2 < 1 := pow_lt_one₀ hq0.le hq1 (by decide)
  have hd := theta_duplication q hq0 hq1
  have hquart := theta_quartic (q ^ 2) hq20 hq21
  have hg : thetaFour q ^ 2 * thetaThree q ^ 2 =
      (thetaFour (q ^ 2) ^ 2) ^ 2 := by
    rw [hd.1, hd.2.1]
    linear_combination hquart
  apply Prod.ext
  · apply NNReal.eq
    simp only [bridge_thetaPair, Real.coe_sqrt, NNReal.coe_mul,
      Real.coe_toNNReal _ (sq_nonneg _)]
    rw [hg, Real.sqrt_sq (sq_nonneg (thetaFour (q ^ 2)))]
  · apply NNReal.eq
    simp only [bridge_thetaPair, NNReal.coe_div, NNReal.coe_add, NNReal.coe_two,
      Real.coe_toNNReal _ (sq_nonneg _)]
    rw [hd.1, hd.2.1]
    ring

/-- Duplication identifies the AGM iteration of theta_4^2 and theta_3^2
with the corresponding pair at the squared nome; their common limit is 1.
Source context: Andrews--Berndt, Lost Notebook I, Sec. 5.4;
Berndt, Notebooks V, Ch. 34. -/
theorem theta_agm_one (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    NNReal.agm (Real.toNNReal (thetaFour q ^ 2))
      (Real.toNNReal (thetaThree q ^ 2)) = 1 := by
  change NNReal.agm (bridge_thetaPair q).1 (bridge_thetaPair q).2 = 1
  have hseq (m : ℕ) :
      NNReal.agmSequences (bridge_thetaPair q).1 (bridge_thetaPair q).2 m =
        bridge_thetaPair (q ^ (2 ^ (m + 1) : ℕ)) := by
    induction m with
    | zero =>
        simpa only [NNReal.agmSequences_zero, Nat.zero_add, pow_one] using
          bridge_thetaPair_step q hq0 hq1
    | succ m ih =>
        calc
          _ = bridge_thetaPair ((q ^ (2 ^ (m + 1) : ℕ)) ^ (2 : ℕ)) := by
            rw [NNReal.agmSequences_succ', ih]
            exact bridge_thetaPair_step _ (pow_pos hq0 _)
              (pow_lt_one₀ hq0.le hq1 (by positivity))
          _ = _ := by
            rw [← pow_mul, show (2 : ℕ) ^ (m + 1) * 2 =
              2 ^ (m.succ + 1) from (pow_succ (2 : ℕ) (m + 1)).symm]
  have ht := (theta_dyadic_limits q hq0 hq1).1
  rw [← tendsto_add_atTop_iff_nat 1] at ht
  have hlim :
      Tendsto (fun m : ℕ => (bridge_thetaPair (q ^ (2 ^ (m + 1) : ℕ))).2)
        atTop (𝓝 (1 : ℝ≥0)) := by
    simpa only [bridge_thetaPair, one_pow, Real.toNNReal_one] using
      (tendsto_real_toNNReal (ht.pow 2))
  have hlim' :
      Tendsto (fun m : ℕ =>
        (NNReal.agmSequences (bridge_thetaPair q).1 (bridge_thetaPair q).2 m).2)
        atTop (𝓝 (1 : ℝ≥0)) :=
    hlim.congr (fun m => congrArg Prod.snd (hseq m).symm)
  exact tendsto_nhds_unique NNReal.tendsto_agmSequences_snd_agm hlim'

/-- The elliptic integral evaluated at the theta-constructed modulus.
Source: classical theta parametrization used in Andrews--Berndt,
Lost Notebook I, Sec. 5.4; Berndt, Notebooks V, Ch. 34. -/
theorem ellipticK_thetaModulus (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    completeEllipticK (thetaModulus q) = Real.pi / 2 * thetaThree q ^ 2 := by
  obtain ⟨hk0, hk1, hc⟩ := theta_modulus_properties q hq0 hq1
  have ht := (theta_constants_pos q hq0 hq1).2.1
  let a := Real.toNNReal (thetaThree q ^ 2)
  let b := Real.toNNReal (thetaFour q ^ 2)
  let g := NNReal.agm 1 (Real.toNNReal (compl (thetaModulus q)))
  have hscale : a * Real.toNNReal (compl (thetaModulus q)) = b := by
    apply NNReal.eq
    have hc0 : 0 ≤ compl (thetaModulus q) := Real.sqrt_nonneg _
    simp only [NNReal.coe_mul, a, b, Real.coe_toNNReal _ (sq_nonneg _),
      Real.coe_toNNReal _ hc0]
    rw [hc]
    unfold thetaComplement
    field_simp [ht.ne'] <;> ring
  have hscaled : a * g = 1 := by
    dsimp only [g]
    rw [← NNReal.agm_mul_distrib, mul_one, hscale, NNReal.agm_comm]
    exact theta_agm_one q hq0 hq1
  have hr : thetaThree q ^ 2 * (g : ℝ) = 1 := by
    simpa only [NNReal.coe_mul, NNReal.coe_one, a,
      Real.coe_toNNReal _ (sq_nonneg _)] using
        congrArg (fun x : ℝ≥0 => (x : ℝ)) hscaled
  have hg0 : (g : ℝ) ≠ 0 := by
    intro h
    rw [h, mul_zero] at hr
    norm_num at hr
  rw [ellipticK_eq_agm _ hk0.le hk1]
  change Real.pi / (2 * (g : ℝ)) = Real.pi / 2 * thetaThree q ^ 2
  apply (div_eq_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hg0)).2
  calc
    Real.pi = Real.pi * (thetaThree q ^ 2 * (g : ℝ)) := by rw [hr, mul_one]
    _ = _ := by ring

/-- Imaginary transformation and the previous integral identity identify
the elliptic period ratio of the theta-constructed modulus.
Source: Andrews--Berndt, Lost Notebook I, Sec. 5.4;
Berndt, Notebooks V, Ch. 34. -/
theorem thetaModulus_period_ratio (r : ℝ) (hr : 0 < r) :
    completeEllipticK (compl (thetaModulus (ratioNome r))) /
      completeEllipticK (thetaModulus (ratioNome r)) = r := by
  have hq0 := bridge_ratioNome_pos r
  have hq1 := bridge_ratioNome_lt_one r hr
  have hi0 := bridge_ratioNome_pos (1 / r)
  have hi1 := bridge_ratioNome_lt_one (1 / r) (one_div_pos.mpr hr)
  have ht := theta_imaginary_transform r hr
  have hthree := (theta_constants_pos (ratioNome r) hq0 hq1).2.1
  have hsqrt := Real.sqrt_pos.mpr hr
  have hcompl :
      compl (thetaModulus (ratioNome r)) = thetaModulus (ratioNome (1 / r)) := by
    rw [(theta_modulus_properties (ratioNome r) hq0 hq1).2.2]
    unfold thetaComplement thetaModulus
    rw [ht.2.1, ht.1]
    field_simp [hthree.ne', hsqrt.ne'] <;> ring
  rw [hcompl, ellipticK_thetaModulus _ hi0 hi1,
    ellipticK_thetaModulus _ hq0 hq1, ht.1, mul_pow, Real.sq_sqrt hr.le]
  field_simp [Real.pi_pos.ne', hthree.ne'] <;> ring

/-- Full theta uniformization at the elliptic nome, including the scale K.
Source: Andrews--Berndt, Lost Notebook I, Sec. 5.4;
Berndt, Notebooks V, Ch. 34. -/
theorem elliptic_nome_uniformization (k : ℝ) (hk0 : 0 < k) (hk1 : k < 1) :
    let q := ellipticNome k
    0 < q ∧ q < 1 ∧
      k = thetaModulus q ∧
      compl k = thetaComplement q ∧
      completeEllipticK k = Real.pi / 2 * thetaThree q ^ 2 := by
  let r := completeEllipticK (compl k) / completeEllipticK k
  change 0 < ratioNome r ∧ ratioNome r < 1 ∧
    k = thetaModulus (ratioNome r) ∧
    compl k = thetaComplement (ratioNome r) ∧
    completeEllipticK k = Real.pi / 2 * thetaThree (ratioNome r) ^ 2
  have hc := bridge_compl_range k hk0 hk1
  have hr : 0 < r :=
    div_pos (bridge_ellipticK_pos (compl k) hc.1 hc.2)
      (bridge_ellipticK_pos k hk0 hk1)
  have hq0 := bridge_ratioNome_pos r
  have hq1 := bridge_ratioNome_lt_one r hr
  have hm := theta_modulus_properties (ratioNome r) hq0 hq1
  have hratio := thetaModulus_period_ratio r hr
  have hkq : k = thetaModulus (ratioNome r) :=
    period_ratio_injective k (thetaModulus (ratioNome r)) hk0 hk1
      hm.1 hm.2.1 hratio.symm
  refine ⟨hq0, hq1, hkq, (congrArg compl hkq).trans hm.2.2, ?_⟩
  calc
    completeEllipticK k = completeEllipticK (thetaModulus (ratioNome r)) :=
      congrArg completeEllipticK hkq
    _ = _ := ellipticK_thetaModulus (ratioNome r) hq0 hq1

/-- (A), real form: the positive twelfth root of k*k' is the
normalized alternating product at the singular nome.
Source: Andrews--Berndt, Lost Notebook I, Sec. 5.4, (5.4.5);
Berndt, Notebooks V, Ch. 34, class-invariant product formula. -/
theorem singular_modulus_product_real (n k : ℝ) (hn : 0 < n)
    (hk : IsSingularModulus n k) :
    (k * compl k) ^ ((1 : ℝ) / 12) =
      (2 : ℝ) ^ ((1 : ℝ) / 6) * Real.exp (-Real.pi * Real.sqrt n / 24) *
        realQPoch (ratioNome (Real.sqrt n)) (-(ratioNome (Real.sqrt n))) := by
  obtain ⟨hk0, hk1, hr⟩ := hk
  have hu := elliptic_nome_uniformization k hk0 hk1
  dsimp only [ellipticNome] at hu
  rw [hr] at hu
  let q := ratioNome (Real.sqrt n)
  change 0 < q ∧ q < 1 ∧ k = thetaModulus q ∧
    compl k = thetaComplement q ∧
    completeEllipticK k = Real.pi / 2 * thetaThree q ^ 2 at hu
  obtain ⟨hq0, hq1, hkq, hcq, _⟩ := hu
  have hP : 0 < realQPoch q (-q) :=
    realQPoch_pos q (-q) (by simpa only [abs_of_pos hq0] using hq1)
      (by simpa only [abs_neg, abs_of_pos hq0] using hq1)
  have hprod : k * compl k =
      4 * q ^ ((1 : ℝ) / 2) * realQPoch q (-q) ^ 12 := by
    calc
      k * compl k = thetaModulus q * thetaComplement q := by rw [hcq, hkq]
      _ = _ := theta_moduli_product q hq0 hq1
  have hfour : (4 : ℝ) ^ ((1 : ℝ) / 12) =
      (2 : ℝ) ^ ((1 : ℝ) / 6) := by
    calc
      _ = ((2 : ℝ) ^ (2 : ℕ)) ^ ((1 : ℝ) / 12) := by
        rw [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num]
      _ = (2 : ℝ) ^ ((2 : ℝ) * (1 / 12)) :=
        (Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2) 2 ((1 : ℝ) / 12)).symm
      _ = _ := by rw [show (2 : ℝ) * (1 / 12) = 1 / 6 by norm_num]
  have hqpow : (q ^ ((1 : ℝ) / 2)) ^ ((1 : ℝ) / 12) =
      Real.exp (-Real.pi * Real.sqrt n / 24) := by
    rw [← Real.rpow_mul hq0.le]
    change Real.exp (-Real.pi * Real.sqrt n) ^ ((1 : ℝ) / 2 * (1 / 12)) = _
    rw [← Real.exp_mul]
    congr 1
    ring
  have hroot : (realQPoch q (-q) ^ (12 : ℕ)) ^ ((1 : ℝ) / 12) =
      realQPoch q (-q) := by
    calc
      _ = realQPoch q (-q) ^ ((12 : ℝ) * (1 / 12)) :=
        (Real.rpow_natCast_mul hP.le 12 ((1 : ℝ) / 12)).symm
      _ = _ := by rw [show (12 : ℝ) * (1 / 12) = 1 by norm_num, Real.rpow_one]
  have hqr : 0 ≤ q ^ ((1 : ℝ) / 2) := Real.rpow_nonneg hq0.le _
  change (k * compl k) ^ ((1 : ℝ) / 12) =
    (2 : ℝ) ^ ((1 : ℝ) / 6) * Real.exp (-Real.pi * Real.sqrt n / 24) *
      realQPoch q (-q)
  rw [hprod, Real.mul_rpow (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hqr)
      (pow_nonneg hP.le 12),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) hqr, hfour, hqpow, hroot]

/-- (A), complex-cast form, matching the original entry product statements
without any complex fractional powers.
Source: Andrews--Berndt, Lost Notebook I, Sec. 5.4, (5.4.5);
Berndt, Notebooks V, Ch. 34. -/
theorem singular_modulus_product (n k : ℝ) (hn : 0 < n)
    (hk : IsSingularModulus n k) :
    Complex.ofReal ((k * compl k) ^ ((1 : ℝ) / 12)) =
      Complex.ofReal ((2 : ℝ) ^ ((1 : ℝ) / 6)) *
        Complex.ofReal (Real.exp (-Real.pi * Real.sqrt n / 24)) *
        qPochhammerInfinity (Real.exp (-Real.pi * Real.sqrt n) : ℂ)
          (-(Real.exp (-Real.pi * Real.sqrt n) : ℂ)) := by
  have hq0 := bridge_ratioNome_pos (Real.sqrt n)
  have hq1 := bridge_ratioNome_lt_one (Real.sqrt n) (Real.sqrt_pos.mpr hn)
  have habs : |-(ratioNome (Real.sqrt n))| < 1 := by
    simpa only [abs_neg, abs_of_pos hq0] using hq1
  rw [singular_modulus_product_real n k hn hk, Complex.ofReal_mul,
    Complex.ofReal_mul, ofReal_realQPoch (ratioNome (Real.sqrt n))
      (-(ratioNome (Real.sqrt n))) habs] <;>
    simp only [ratioNome, Complex.ofReal_neg]

end RNotes.PartI.Chapter05.ClassInvariantBridge


