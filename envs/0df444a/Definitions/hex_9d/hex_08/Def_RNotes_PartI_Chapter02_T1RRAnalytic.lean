-- Prove2me | Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
-- name    : RNotes_PartI_Chapter02_T1RRAnalytic
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T03:07:17.455138+00:00
-- url     : https://prove2.me/theorems/9d086bc3-18ad-5255-b763-cc1902c7a769
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.T1RRAnalytic
-- statement:
--   Support module `RNotes.PartI.Chapter02.T1RRAnalytic` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 21 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.T1RRAnalytic of the rnote repository at 10f18208.

import Definitions.hex_a0.hex_91.Def_RNotes_PartI_Chapter02_T1RRAlgebra
import Definitions.hex_91.hex_03.Def_RNotes_PartI_Chapter02_T1RRRadicals
import Definitions.hex_cb.hex_ff.Def_RNotes_PartI_Chapter02_QPochRLemmas
import Definitions.hex_d0.hex_74.Def_RNotes_PartI_Chapter02_RRQuinticProduct
import Definitions.hex_22.hex_82.Def_RNotes_PartI_Chapter03_RRConvergentBridge
import Definitions.hex_4c.hex_df.Def_RNotes_PartI_Chapter03_Entry_3_2_10

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartI.Chapter02.T1RRAnalytic
open Filter
open scoped BigOperators Topology
open RNotes.PartI.Chapter02
open RNotes.PartI.Chapter02.T1RRAlgebra
open RNotes.PartI.Chapter02.T1RRRadicals
open RNotes.PartI.Chapter03.RRConvergentBridge

noncomputable abbrev E (r : ℝ) : ℝ := qPochR r r
noncomputable def poch (r : ℝ) (a b : ℕ) : ℝ :=
  qPochR (r^a) (r^b)

lemma pow_lt (r : ℝ) (h0 : 0<r) (h1 : r<1)
    (n : ℕ) (hn : n≠0) : r^n<1 :=
  pow_lt_one₀ h0.le h1 hn

lemma abs_pow_lt (r : ℝ) (h0 : 0<r) (h1 : r<1)
    (n : ℕ) (hn : n≠0) : |r^n|<1 := by
  rw [abs_of_pos (pow_pos h0 _)]
  exact pow_lt r h0 h1 n hn

lemma poch_pos (r : ℝ) (h0 : 0<r) (h1 : r<1)
    (a b : ℕ) (ha : a≠0) (hb : b≠0) : 0<poch r a b :=
  qPochR_pos _ _ (abs_pow_lt r h0 h1 a ha)
    (abs_pow_lt r h0 h1 b hb)

lemma E_pos (r : ℝ) (h0 : 0<r) (h1 : r<1) : 0<E r :=
  qPochR_pos _ _ (by simpa [abs_of_pos h0] using h1)
    (by simpa [abs_of_pos h0] using h1)

lemma fifth_root (q : ℝ) (hq : 0<q) :
    (q^((1:ℝ)/5))^5=q := by
  rw [← Real.rpow_natCast,← Real.rpow_mul hq.le]
  norm_num

/-! ## Product transport and the first-power identity -/

lemma poch_cast (a b : ℝ) (hb : |b|<1) :
    (qPochR a b : ℂ)=RNotes.qPochhammerInfinity (a:ℂ) (b:ℂ) := by
  have h : HasProd (fun n : ℕ => 1-a*b^n) (qPochR a b) :=
    (qPochR_multipliable a b hb).hasProd
  have hc := h.map Complex.ofRealHom Complex.continuous_ofReal
  have hc' : HasProd (RNotes.qPochhammerFactor (a:ℂ) (b:ℂ))
      (qPochR a b:ℂ) := by
    first | (have hsimpa_aux := hc; simp [Function.comp_def, RNotes.qPochhammerFactor] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := hc; simp [Function.comp_def, RNotes.qPochhammerFactor] at hsimpa_aux ⊢; exact hsimpa_aux)
          | exact hc
          | (delta Function.comp_def; simpa [Function.comp_def, RNotes.qPochhammerFactor] using hc)
          | (delta RNotes.qPochhammerFactor; simpa [Function.comp_def, RNotes.qPochhammerFactor] using hc)
          | (convert hc using 2 <;> first | rfl | (funext n; simp [Function.comp_def, RNotes.qPochhammerFactor]) | simp [Function.comp_def, RNotes.qPochhammerFactor])
          | simpa [Function.comp_def, RNotes.qPochhammerFactor] using hc
  exact hc'.tprod_eq.symm

lemma E_cast (r : ℝ) (h0 : 0<r) (h1 : r<1) :
    (E r:ℂ)=RNotes.eulerFunction (r:ℂ) :=
  poch_cast _ _ (by simpa [abs_of_pos h0] using h1)

noncomputable def unit (q : ℝ) : ℝ :=
  qPochR q (q^5)*qPochR (q^4) (q^5) /
    (qPochR (q^2) (q^5)*qPochR (q^3) (q^5))

lemma unit_pos (q : ℝ) (h0 : 0<q) (h1 : q<1) : 0<unit q := by
  have h5 := abs_pow_lt q h0 h1 5 (by decide)
  unfold unit
  exact div_pos
    (mul_pos (qPochR_pos _ _ (by simpa [abs_of_pos h0] using h1) h5)
      (qPochR_pos _ _ (abs_pow_lt q h0 h1 4 (by decide)) h5))
    (mul_pos (qPochR_pos _ _ (abs_pow_lt q h0 h1 2 (by decide)) h5)
      (qPochR_pos _ _ (abs_pow_lt q h0 h1 3 (by decide)) h5))

lemma unit_cast (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    (unit q:ℂ)=RNotes.PartI.Chapter01.Entry_1_3_1_Products.U (q:ℂ) := by
  have h5 := abs_pow_lt q h0 h1 5 (by decide)
  unfold unit RNotes.PartI.Chapter01.Entry_1_3_1_Products.U
    RNotes.PartI.Chapter01.Entry_1_3_1_Products.residueProduct
  simp only [Complex.ofReal_div,Complex.ofReal_mul,pow_one]
  rw [poch_cast _ _ h5,poch_cast _ _ h5,poch_cast _ _ h5,
    poch_cast _ _ h5]
  push_cast <;> rfl

theorem R_product (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    R q=q^((1:ℝ)/5)*unit q := by
  have hn : ‖(q:ℂ)‖<1 := by
    simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos h0] using h1
  have hratio : RNotes.PartI.Chapter03.H (q:ℂ) /
      RNotes.PartI.Chapter03.G (q:ℂ)=RNotes.PartI.Chapter01.Entry_1_3_1_Products.U (q:ℂ) := by
    rw [RNotes.PartI.Chapter03.Entry_3_2_2.entry_3_2_2_H _ hn,
      RNotes.PartI.Chapter03.Entry_3_2_2.entry_3_2_2_G _ hn]
    have hA := RNotes.PartI.Chapter01.Entry_1_3_1_Products.residueProduct_ne_zero (q:ℂ) hn 1 (by decide)
    have hB := RNotes.PartI.Chapter01.Entry_1_3_1_Products.residueProduct_ne_zero (q:ℂ) hn 2 (by decide)
    have hC := RNotes.PartI.Chapter01.Entry_1_3_1_Products.residueProduct_ne_zero (q:ℂ) hn 3 (by decide)
    have hD := RNotes.PartI.Chapter01.Entry_1_3_1_Products.residueProduct_ne_zero (q:ℂ) hn 4 (by decide)
    simp only [RNotes.PartI.Chapter01.Entry_1_3_1_Products.residueProduct,pow_one] at hA hB hC hD
    unfold RNotes.PartI.Chapter01.Entry_1_3_1_Products.U
      RNotes.PartI.Chapter01.Entry_1_3_1_Products.residueProduct
    simp only [pow_one]
    field_simp [hA,hB,hC,hD] <;> ring
  have ht := rrApprox_tendsto_real_H_div_G q h0 h1
  rw [hratio,← unit_cast q h0 h1,Complex.ofReal_re] at ht
  exact R_eq_of_tendsto ht

theorem R_pos (q : ℝ) (h0 : 0<q) (h1 : q<1) : 0<R q := by
  rw [R_product q h0 h1]
  exact mul_pos (Real.rpow_pos_of_pos h0 _) (unit_pos q h0 h1)

/-! ## The k parameter and its parameterization -/

noncomputable def k (q : ℝ) : ℝ := R q * R (q^2)^2

theorem k_pos (q : ℝ) (h0 : 0<q) (h1 : q<1) : 0<k q := by
  unfold k
  exact mul_pos (R_pos q h0 h1) (pow_pos (R_pos _ (pow_pos h0 _) (pow_lt_one₀ h0.le h1 (by norm_num))) 2)

theorem k_lt_one (q : ℝ) (h0 : 0<q) (h1 : q<1) : k q < 1 := by
  have hu : 0 < R q := R_pos q h0 h1
  have hv : 0 < R (q^2) := R_pos _ (pow_pos h0 _) (pow_lt_one₀ h0.le h1 (by norm_num))
  have hden : 0 < R (q^2) + R q^2 := add_pos hv (pow_pos hu 2)
  have hc : (R (q^2) - R q^2) / (R (q^2) + R q^2) = R q * R (q^2)^2 :=
    RNotes.PartI.Chapter03.Entry_3_2_10.entry_3_2_10_a q h0 h1
  unfold k
  rw [← hc]
  exact (div_lt_iff₀ hden).2 (by linarith only [pow_pos hu 2])

/-- The degree-two relation gives the parameterization for k. -/
theorem k_parameterization (q : ℝ) (h0 : 0<q) (h1 : q<1) :
    let u := R q
    let v := R (q^2)
    let k := u * v^2
    0 < k ∧ k < 1 ∧
      u^5 = k * ((1 - k) / (1 + k)) ^ 2 ∧
      v^5 = k^2 / ((1 - k) / (1 + k)) := by
  dsimp only
  have hv : 0 < R (q^2) := R_pos _ (pow_pos h0 _) (pow_lt_one₀ h0.le h1 (by norm_num))
  have hu : 0 < R q := R_pos q h0 h1
  have hc := RNotes.PartI.Chapter03.Entry_3_2_10.entry_3_2_10_a q h0 h1
  have hcross : (R (q^2) - R q^2) / (R (q^2) + R q^2) = R q * R (q^2)^2 := hc
  have hden : R (q^2) + R q^2 ≠ 0 := by positivity
  have hcross' : R (q^2) - R q^2 = R q * R (q^2)^2 * (R (q^2) + R q^2) := by
    field_simp [hden] at hcross ⊢
    <;> linarith
  have hparam := parameters (R q) (R (q^2)) (R q * R (q^2)^2) hu hv
    rfl (by linarith)
  exact hparam

/-- Entry 2.6.2, (2.6.16), first equation. -/
theorem part01 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    R q = k q ^ ((1 : ℝ) / 5) * ((1 - k q) / (1 + k q)) ^ ((2 : ℝ) / 5) := by
  obtain ⟨hk0, hk1, hU, hV⟩ := k_parameterization q hq0 hq1
  have hU' : R q ^ 5 = k q * ((1 - k q) / (1 + k q)) ^ 2 := by
    simpa [k] using hU
  have hR : 0 < R q := R_pos q hq0 hq1
  have hk : 0 < k q := hk0
  have hk1' : k q < 1 := hk1
  have hpos : 0 < (1 - k q) / (1 + k q) := by
    apply div_pos
    · linarith
    · positivity
  have hroot : R q = (k q * ((1 - k q) / (1 + k q)) ^ 2) ^ ((1 : ℝ) / 5) := by
    rw [← hU', ← Real.rpow_natCast, ← Real.rpow_mul hR.le] <;> norm_num
  rw [hroot]
  have hsplit : (k q * ((1 - k q) / (1 + k q)) ^ 2) ^ ((1 : ℝ) / 5) =
      k q ^ ((1 : ℝ) / 5) * ((1 - k q) / (1 + k q)) ^ ((2 : ℝ) / 5) := by
    rw [Real.mul_rpow hk.le (pow_nonneg hpos.le 2)]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le] <;> norm_num
  rw [hsplit]

/-- Entry 2.6.2, (2.6.16), second equation. -/
theorem part02 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    R (q ^ 2) = k q ^ ((2 : ℝ) / 5) * ((1 + k q) / (1 - k q)) ^ ((1 : ℝ) / 5) := by
  obtain ⟨hk0, hk1, hU, hV⟩ := k_parameterization q hq0 hq1
  have hV' : R (q^2) ^ 5 = k q ^ 2 / ((1 - k q) / (1 + k q)) := by
    simpa [k] using hV
  have hR : 0 < R (q^2) := R_pos _ (pow_pos hq0 _) (pow_lt_one₀ hq0.le hq1 (by norm_num))
  have hk : 0 < k q := hk0
  have hk1' : k q < 1 := hk1
  have hpos : 0 < (1 + k q) / (1 - k q) := by
    apply div_pos
    · positivity
    · linarith
  have hroot : R (q^2) = (k q ^ 2 / ((1 - k q) / (1 + k q))) ^ ((1 : ℝ) / 5) := by
    calc
      R (q^2) = R (q^2) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ = R (q^2) ^ (((5 : ℕ) : ℝ) * ((1 : ℝ) / 5)) :=
        congrArg (fun z : ℝ => R (q^2) ^ z) (by norm_num)
      _ = (R (q^2) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) :=
        Real.rpow_natCast_mul hR.le 5 _
      _ = _ := congrArg (fun z : ℝ => z ^ ((1 : ℝ) / 5)) hV'
  have hsplit : (k q ^ 2 / ((1 - k q) / (1 + k q))) ^ ((1 : ℝ) / 5) =
      k q ^ ((2 : ℝ) / 5) * ((1 + k q) / (1 - k q)) ^ ((1 : ℝ) / 5) := by
    have hbase : k q ^ 2 / ((1 - k q) / (1 + k q)) =
        k q ^ 2 * ((1 + k q) / (1 - k q)) := by
      rw [div_eq_mul_inv, inv_div]
    rw [hbase, Real.mul_rpow (pow_nonneg hk.le 2) hpos.le]
    have hkpow : (k q ^ (2 : ℕ)) ^ ((1 : ℝ) / 5) =
        k q ^ ((2 : ℝ) / 5) := by
      calc
        _ = k q ^ (((2 : ℕ) : ℝ) * ((1 : ℝ) / 5)) :=
          (Real.rpow_natCast_mul hk.le 2 _).symm
        _ = _ := congrArg (fun z : ℝ => k q ^ z) (by norm_num)
    rw [hkpow]
  exact hroot.trans hsplit

/-! ## Fifth-power RR identity -/

/-- Fifth-power RR identity for the actual real continued-fraction limit.
    Derived from the Chapter 1 product theorem, with no degree-two input. -/
theorem rr_fifth_real (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    1 / (R q)^5 - (R q)^5 - 11 =
      E q ^ 6 / (q * E (q^5)^6) := by
  let r : ℝ := q ^ ((1 : ℝ) / 5)
  have hr0 : 0 < r := Real.rpow_pos_of_pos h0 _
  have hr1 : r < 1 := Real.rpow_lt_one h0.le h1 (by norm_num)
  have hr5 : r^5 = q := fifth_root q h0
  have hr25 : r^25 = q^5 := by
    rw [← hr5]
    ring
  have hn : ‖(r : ℂ)‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] using hr1
  have hnr : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hc :=
    RRQuinticProduct.rr_quintic_product (r : ℂ) hn hnr
  have h5 : (r : ℂ)^5 = (q : ℂ) := by exact_mod_cast hr5
  have h25 : (r : ℂ)^25 = ((q^5 : ℝ) : ℂ) := by
    exact_mod_cast hr25
  have hq50 : 0 < q^5 := pow_pos h0 5
  have hq51 : q^5 < 1 := pow_lt q h0 h1 5 (by decide)
  rw [h5, h25, ← unit_cast q h0 h1,
    ← E_cast q h0 h1, ← E_cast (q^5) hq50 hq51] at hc
  have he : 1 / (q * unit q ^ 5) - q * unit q ^ 5 =
      11 + E q ^ 6 / (q * E (q^5)^6) := by
    exact_mod_cast hc
  have hR5 : (R q)^5 = q * unit q ^ 5 := by
    rw [R_product q h0 h1, mul_pow, fifth_root q h0]
  rw [hR5]
  linarith only [he]

end RNotes.PartI.Chapter02.T1RRAnalytic


