-- Prove2me | solution 1 for SFTvsICL.proposition_f_2
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T05:43:32.553468+00:00
-- url     : https://prove2.me/submissions/3e273076-fbf7-4659-848d-13a018f70b29

import Mathlib
import Theorems.hex_df.hex_fe.Thm_SFTvsICL_proposition_d_3

open SFTvsICL Set
open scoped NNReal

private lemma rescale (a R H : ℝ) (hR : 0 < R) (hH : 0 < H) :
    R * Real.sqrt (a / (R * H)) = Real.sqrt (a * R / H) := by
  rw [← Real.sqrt_sq hR.le, ← Real.sqrt_mul (sq_nonneg R)]
  congr 1
  rw [Real.sqrt_sq hR.le]
  field_simp

private lemma squareRoot (x a : ℝ) (hx : 0 ≤ x) (ha : 0 ≤ a) :
    x = Real.sqrt a ↔ x ^ 2 = a := by
  exact ⟨fun h => by rw [h, Real.sq_sqrt ha], fun h => by rw [← h, Real.sqrt_sq hx]⟩

private lemma fixedS (a p H : ℝ) (ha : 0 < a) (hp : 0 < p) :
    (p ≤ H ∧ H = a / H + p) ↔ H = (p + Real.sqrt (p ^ 2 + 4 * a)) / 2 := by
  have h0 : p ≤ Real.sqrt (p ^ 2 + 4 * a) := by
    rw [Real.le_sqrt hp.le (by positivity)]
    linarith
  have h1 : p ≤ H → (H = a / H + p ↔ H = (p + Real.sqrt (p ^ 2 + 4 * a)) / 2) := by
    intro h
    have hH := hp.trans_le h
    rw [← sub_eq_iff_eq_add, eq_div_iff hH.ne']
    have he := squareRoot (2 * H - p) (p ^ 2 + 4 * a) (by linarith) (by positivity)
    rw [show H = (p + Real.sqrt (p ^ 2 + 4 * a)) / 2 ↔
        2 * H - p = Real.sqrt (p ^ 2 + 4 * a) by constructor <;> intro h' <;> linarith, he]
    constructor <;> intro h' <;> nlinarith
  exact ⟨fun h => (h1 h.1).mp h.2, fun h =>
    have h' : p ≤ H := by linarith
    ⟨h', (h1 h').mpr h⟩⟩

private lemma positiveQuadratic (b c a x : ℝ) (hb : 0 ≤ b) (hc : 0 < c) (ha : 0 ≤ a) (hx : 0 < x) :
    b * x + c * x ^ 2 = a ↔ x ^ 2 = ((-b + Real.sqrt (b^2 + 4*c*a)) / (2*c)) ^ 2 := by
  have hr : b ≤ Real.sqrt (b^2 + 4*c*a) := by
    rw [Real.le_sqrt hb (by positivity)]
    exact le_add_of_nonneg_right (by positivity)
  have hn : 0 ≤ (-b + Real.sqrt (b^2 + 4*c*a)) / (2*c) :=
    div_nonneg (by linarith) (by positivity)
  rw [sq_eq_sq₀ hx.le hn, eq_div_iff (by positivity : 2*c ≠ 0), ← sub_eq_iff_eq_add', sub_neg_eq_add,
    squareRoot _ _ (by positivity) (by positivity)]
  constructor
  · intro h
    linear_combination 4*c*h
  · intro h
    apply mul_left_cancel₀ hc.ne'
    linear_combination h/4

private lemma separate (A S I c k x : ℝ) (ha : 0 ≤ A) (hs : 0 < S) (hi : I ≤ S)
    (hc : 0 < c) (hk : 0 ≤ k) (hx : 0 < x) (hI : I = 2*c*k) :
    (S*x = A + (if k ≤ x then c*k^2 else I*x - c*x^2)) ↔
    x^2 = if S*k ≤ A+c*k^2 then (A+c*k^2)^2 / S^2
          else ((-(S-I) + Real.sqrt ((S-I)^2 + 4*c*A)) / (2*c)) ^ 2 := by
  have he : x ^ 2 = (A+c*k^2)^2 / S^2 ↔ S*x = A+c*k^2 := by
    rw [eq_div_iff (by positivity : S^2 ≠ 0), mul_comm (x^2), ← mul_pow,
      sq_eq_sq₀ (by positivity) (by positivity)]
  have hq := positiveQuadratic (S-I) c A x (sub_nonneg.mpr hi) hc ha hx
  have hlim : (S-I)*k+c*k^2 = S*k-c*k^2 := by rw [hI]; ring
  have mono : StrictMonoOn (fun z => (S-I)*z+c*z^2) (Set.Ici 0) := by
    intro u hu v _ huv
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left huv.le (sub_nonneg.mpr hi))
      (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ huv hu (by decide)) hc)
  split_ifs with h g g
  · exact he.symm
  · rw [← hq]
    have h1 := mono.monotoneOn (show k ∈ Set.Ici (0:ℝ) from hk) hx.le h
    constructor <;> intro h' <;> linarith [mul_le_mul_of_nonneg_left h hs.le]
  · rw [he]
    have h1 := mono (show x ∈ Set.Ici (0:ℝ) from hx.le) hk (lt_of_not_ge h)
    dsimp at h1
    constructor <;> intro h' <;> linarith [mul_lt_mul_of_pos_left (lt_of_not_ge h) hs]
  · rw [← hq]
    constructor <;> intro h' <;> linarith

private lemma sepCost (a d r s z i j H : ℝ) (ha : 0 ≤ a) (hd : 0 < d) (hr : 0 ≤ r)
    (hrd : r ≤ d) (hs : 0 < s) (hz : 0 < z) (hi : 0 < i) (hj : i < j) (hH : 0 < H) :
    (2 * Real.sqrt (2*s^2*d*j*H) = a + (if r*z^2/(2*s^2) ≤ i*H then r*z
      else 2 * Real.sqrt (2*r*s^2*i*H) - i*(2*s^2/z)*H)) ↔
    H = if 4*d*r*z^2*j ≤ (a+r*z)^2*i then (a+r*z)^2/(8*s^2*d*j) else
      ((-(2 * Real.sqrt 2 * s * (Real.sqrt (d*j) - Real.sqrt (r*i))) +
        Real.sqrt ((2 * Real.sqrt 2 * s * (Real.sqrt (d*j) - Real.sqrt (r*i)))^2 +
          4*(2*s^2*i/z)*a))/(2*(2*s^2*i/z)))^2 := by
  have hj' := hi.trans hj
  let S := 2 * Real.sqrt 2 * s * Real.sqrt (d*j)
  let I := 2 * Real.sqrt 2 * s * Real.sqrt (r*i)
  let c := 2*s^2*i/z
  let k := Real.sqrt (r*z^2/(2*i*s^2))
  have hS : 0 < S := by unfold S; positivity
  have hI : 0 ≤ I := by unfold I; positivity
  have hc : 0 < c := by unfold c; positivity
  have hk : 0 ≤ k := by unfold k; positivity
  have hSI : I ≤ S := mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul hrd hj.le hi.le hd.le)) (by positivity)
  have hS2 : S^2 = 8*s^2*d*j := by
    unfold S
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sq_sqrt (by positivity)]
    ring
  have hI2 : I^2 = 8*r*s^2*i := by
    unfold I
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sq_sqrt (by positivity)]
    ring
  have hk2 : k^2 = r*z^2/(2*i*s^2) := Real.sq_sqrt (by positivity)
  have hIk : I = 2*c*k := by
    rw [← sq_eq_sq₀ hI (by positivity), hI2, mul_pow, hk2]
    unfold c
    field_simp
    ring
  have hrz : c*k^2 = r*z := by rw [hk2]; unfold c; field_simp
  have hcond : S*k ≤ a+c*k^2 ↔ 4*d*r*z^2*j ≤ (a+r*z)^2*i := by
    rw [hrz, ← sq_le_sq₀ (by positivity) (by positivity), mul_pow, hS2, hk2,
      show 8*s^2*d*j*(r*z^2/(2*i*s^2)) = 4*d*r*z^2*j/i by field_simp; ring, div_le_iff₀ hi]
  have hcut : k ≤ Real.sqrt H ↔ r*z^2/(2*s^2) ≤ i*H := by
    rw [← sq_le_sq₀ hk (by positivity), hk2, Real.sq_sqrt hH.le,
      div_le_iff₀ (by positivity : 0 < 2*i*s^2), div_le_iff₀ (by positivity : 0 < 2*s^2)]
    ring_nf
  have hsc : S*Real.sqrt H = 2*Real.sqrt (2*s^2*d*j*H) := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, hS2, Real.sq_sqrt hH.le,
      mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have hic : I*Real.sqrt H = 2*Real.sqrt (2*r*s^2*i*H) := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity), mul_pow, hI2, Real.sq_sqrt hH.le,
      mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have h := separate a S I c k (Real.sqrt H) ha hS hSI hc hk (by positivity) hIk
  simp only [hcut, hcond] at h
  rw [hsc, hic, hrz, Real.sq_sqrt hH.le, hS2,
    show S-I = 2 * Real.sqrt 2 * s * (Real.sqrt (d*j) - Real.sqrt (r*i)) from (mul_sub _ _ _).symm,
    show c*H = i*(2*s^2/z)*H by unfold c; ring] at h
  exact h

theorem solution (t : UserType) (ht : IsFeasibleType t) (RI RS p : ℝ) (hRI : 0 < RI)
    (hRS : RI < RS) (hp : 0 < p) :
    (∀ H : ℝ, IsWithinFixedPt t RI RS p .SFT H ↔
        H = (p + Real.sqrt (p ^ 2 + 8 * t.sigt ^ 2 * t.d * RS)) / 2) ∧
    (∀ H : ℝ, IsWithinFixedPt t RI RS p .ICL H ↔
        (p ≤ H ∧ max 0 (Real.sqrt (2 * t.sigt ^ 2 * t.r * RI / H) - 2 * t.sigt ^ 2 * RI / t.zeta) =
          Real.sqrt (H - p))) ∧
    (t.r * t.zeta ^ 2 / (2 * RI * t.sigt ^ 2) ≤ p → IsWithinFixedPt t RI RS p .ICL p) ∧
    (∀ H : ℝ, 0 < H → (IsSepRoot t RI RS H ↔
      H = if 4 * t.d * t.r * t.zeta ^ 2 * RS ≤ ((t.d - t.r) * t.tau + t.r * t.zeta) ^ 2 * RI then
          ((t.d - t.r) * t.tau + t.r * t.zeta) ^ 2 / (8 * t.sigt ^ 2 * t.d * RS)
        else
          ((-(2 * Real.sqrt 2 * t.sigt * (Real.sqrt (t.d * RS) - Real.sqrt (t.r * RI))) +
              Real.sqrt ((2 * Real.sqrt 2 * t.sigt * (Real.sqrt (t.d * RS) - Real.sqrt (t.r * RI))) ^ 2 +
                4 * (2 * t.sigt ^ 2 * RI / t.zeta) * ((t.d - t.r) * t.tau))) /
            (2 * (2 * t.sigt ^ 2 * RI / t.zeta))) ^ 2)) := by
  have hRS' := hRI.trans hRS
  obtain ⟨hd, hr, hrd, _, hs, _, hpi, htau⟩ := ht
  have hz : 0 < t.zeta := by unfold UserType.zeta; positivity
  have hD := fun H hH => proposition_d_3 t ⟨hd, hr, hrd, by assumption, hs, by assumption, hpi, htau⟩
    RI RS hRI hRS' H hH
  have hI : ∀ H, IsWithinFixedPt t RI RS p .ICL H ↔ (p ≤ H ∧
      max 0 (Real.sqrt (2 * t.sigt ^ 2 * t.r * RI / H) - 2 * t.sigt ^ 2 * RI / t.zeta) =
        Real.sqrt (H - p)) := by
    intro H
    have hres (hH : 0 < H) : RI * max 0 (Real.sqrt (2 * t.sigt ^ 2 * t.r / (RI * H)) - 2 * t.sigt ^ 2 / t.zeta) =
        max 0 (Real.sqrt (2 * t.sigt ^ 2 * t.r * RI / H) - 2 * t.sigt ^ 2 * RI / t.zeta) := by
      rw [mul_max_of_nonneg _ _ hRI.le, mul_zero, mul_sub, rescale _ _ _ hRI hH,
        mul_div_assoc', mul_comm RI]
    constructor
    · rintro ⟨n, hn, he⟩
      change H = (RI * (n : ℝ))^2 + p at he
      have hpH : p ≤ H := by nlinarith [sq_nonneg (RI * (n : ℝ))]
      have hH := hp.trans_le hpH
      refine ⟨hpH, ?_⟩
      rw [← hres hH, ← ((hD H hH).2.1 n).mp hn, squareRoot _ _ (by positivity) (by linarith)]
      linarith
    · rintro ⟨hpH, he⟩
      have hH := hp.trans_le hpH
      refine ⟨⟨_, le_max_left _ _⟩, ((hD H hH).2.1 _).mpr rfl, ?_⟩
      change H = (RI * max 0 (Real.sqrt (2 * t.sigt ^ 2 * t.r / (RI * H)) - 2 * t.sigt ^ 2 / t.zeta))^2 + p
      rw [hres hH, he, Real.sq_sqrt (sub_nonneg.mpr hpH), sub_add_cancel]
  refine ⟨?_, hI, ?_, ?_⟩
  · intro H
    rw [show 8 * t.sigt ^ 2 * t.d * RS = 4*(2 * t.sigt ^ 2 * t.d * RS) by ring,
      ← fixedS _ p H (by positivity) hp]
    constructor
    · rintro ⟨n, hn, he⟩
      change H = (RS * (n : ℝ))^2 + p at he
      have hpH : p ≤ H := by nlinarith [sq_nonneg (RS * (n : ℝ))]
      have hH := hp.trans_le hpH
      rw [((hD H hH).1 n).mp hn, rescale _ _ _ hRS' hH,
        Real.sq_sqrt (by positivity)] at he
      exact ⟨hpH, he⟩
    · rintro ⟨hpH, he⟩
      have hH := hp.trans_le hpH
      refine ⟨⟨Real.sqrt _, Real.sqrt_nonneg _⟩, ((hD H hH).1 _).mpr rfl, ?_⟩
      change H = (RS * Real.sqrt (2 * t.sigt ^ 2 * t.d / (RS * H)))^2 + p
      rw [rescale _ _ _ hRS' hH, Real.sq_sqrt (by positivity)]
      exact he
  · intro hb
    rw [hI, sub_self, Real.sqrt_zero, max_eq_left_iff, sub_nonpos, Real.sqrt_le_iff]
    refine ⟨le_rfl, by positivity, ?_⟩
    field_simp at hb ⊢
    linarith
  · intro H hH
    obtain ⟨_, _, hS, hI'⟩ := hD H hH
    rw [IsSepRoot, and_iff_right hH, psi, hS, hI', ← EReal.coe_sub, EReal.coe_eq_zero,
      sub_eq_zero]
    exact sepCost _ _ _ _ _ _ _ _ (mul_nonneg (sub_nonneg.mpr hrd) htau.le) hd hr hrd hs hz hRI hRS hH
