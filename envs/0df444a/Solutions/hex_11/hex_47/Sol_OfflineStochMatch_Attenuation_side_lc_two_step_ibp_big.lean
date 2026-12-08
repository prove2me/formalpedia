-- Prove2me | solution 1 for OfflineStochMatch.Attenuation.side_lc_two_step_ibp_big
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-08T19:24:21.975169+00:00
-- url     : https://prove2.me/submissions/4d443b2b-26b9-4f40-a275-62ff20fcc53c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_3f.hex_55.Def_stepEnvIntegrand
import Theorems.hex_69.hex_7d.Thm_OfflineStochMatch_Attenuation_side_lc_two_step_env


namespace OfflineStochMatch.Attenuation.EnvProof

lemma one_sub_le_exp_quad (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    1 - x ≤ Real.exp (-(x + x ^ 2 / 2)) := by
  have hb := Real.exp_bound (x := x) (by rw [abs_le]; constructor <;> linarith) (n := 3) (by norm_num)
  have hx : |x| = x := abs_of_nonneg h0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hx] at hb
  norm_num [Nat.factorial] at hb
  have hu : Real.exp x ≤ 1 + x + x ^ 2 / 2 + 2 / 9 * x ^ 3 := by
    have := (abs_le.1 hb).2; nlinarith
  have hkey : Real.exp x * (1 - x) ≤ 1 - x ^ 2 / 2 := by
    have := mul_le_mul_of_nonneg_right hu (by linarith : (0:ℝ) ≤ 1 - x)
    nlinarith [pow_nonneg h0 3, pow_nonneg h0 4]
  have hq : 1 - x ^ 2 / 2 ≤ Real.exp (-(x ^ 2 / 2)) := by
    have := Real.add_one_le_exp (-(x ^ 2 / 2)); linarith
  have hsplit : Real.exp (-(x + x ^ 2 / 2)) = Real.exp (-x) * Real.exp (-(x ^ 2 / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have hex : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  have hpos := Real.exp_pos (-x)
  rw [hsplit]
  calc 1 - x = Real.exp (-x) * (Real.exp x * (1 - x)) := by rw [← mul_assoc, hex, one_mul]
    _ ≤ Real.exp (-x) * (1 - x ^ 2 / 2) := mul_le_mul_of_nonneg_left hkey hpos.le
    _ ≤ Real.exp (-x) * Real.exp (-(x ^ 2 / 2)) := mul_le_mul_of_nonneg_left hq hpos.le

/-- Per-edge lower envelope (log-concavity). -/
lemma edge_lo (x p ab v : ℝ) (hx0 : 0 ≤ x) (hxa : x ≤ ab) (hab0 : 0 < ab) (hab1 : ab ≤ 1) (hvab : 0 < 1 - v * ab)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    (v + Real.log (1 - v * ab) / ab) * (x / (1 - p * x / 2))
      ≤ v * (x / (1 - p * x / 2)) + Real.log (1 - v * x) := by
  have hq : 0 < 1 - p * x / 2 := by nlinarith
  set κ := x / (1 - p * x / 2) with hκ
  have hκq : κ * (1 - p * x / 2) = x := div_mul_cancel₀ _ hq.ne'
  have hxκ : x ≤ κ := by
    have h0 : 0 ≤ κ := div_nonneg hx0 hq.le
    have := mul_nonneg h0 (by positivity : 0 ≤ p * x / 2)
    linarith
  have hpos : 0 < 1 - v * ab := hvab
  have hL : Real.log (1 - v * ab) ≤ 0 :=
    Real.log_nonpos hpos.le (by have := mul_nonneg hv0 hab0.le; linarith)
  set t := x / ab with ht
  have ht0 : 0 ≤ t := div_nonneg hx0 hab0.le
  have ht1 : t ≤ 1 := (div_le_one hab0).2 hxa
  have htab : t * ab = x := div_mul_cancel₀ _ hab0.ne'
  have hconc := (strictConcaveOn_log_Ioi.concaveOn).2 (Set.mem_Ioi.2 one_pos)
    (Set.mem_Ioi.2 hpos) (by linarith : (0 : ℝ) ≤ 1 - t) ht0 (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hconc
  have harg : (1 - t) * 1 + t * (1 - v * ab) = 1 - v * x := by
    rw [← htab]; ring
  rw [harg] at hconc
  -- t * log ≥ (κ/ab) * log
  have h2 : (κ / ab) * Real.log (1 - v * ab) ≤ t * Real.log (1 - v * ab) := by
    apply mul_le_mul_of_nonpos_right _ hL
    exact div_le_div_of_nonneg_right hxκ hab0.le
  have e1 : (v + Real.log (1 - v * ab) / ab) * κ = v * κ + (κ / ab) * Real.log (1 - v * ab) := by
    field_simp
  rw [e1]; linarith

/-- Per-edge upper envelope. -/
lemma edge_hi (x p ab v : ℝ) (hx0 : 0 ≤ x) (hxa : x ≤ ab) (hab1 : ab ≤ 1) (hvab : 0 < 1 - v * ab)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    v * (x / (1 - p * x / 2)) + Real.log (1 - v * x)
      ≤ (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4) * (x / (1 - p * x / 2)) := by
  have hab0 : 0 ≤ ab := le_trans hx0 hxa
  have hvx' : v * x ≤ v * ab := mul_le_mul_of_nonneg_left hxa hv0
  have hq : 0 < 1 - p * x / 2 := by
    have h1 : x ≤ 1 := le_trans hxa hab1
    nlinarith
  set κ := x / (1 - p * x / 2) with hκ
  have hκq : κ * (1 - p * x / 2) = x := div_mul_cancel₀ _ hq.ne'
  have hκ0 : 0 ≤ κ := div_nonneg hx0 hq.le
  have hxκ : x ≤ κ := by
    have := mul_nonneg hκ0 (by positivity : 0 ≤ p * x / 2)
    linarith
  have hvx : v * x ≤ x := mul_le_of_le_one_left hx0 hv1
  have hvx0 : 0 ≤ v * x := mul_nonneg hv0 hx0
  have hpos : 0 < 1 - v * x := by linarith
  have hlog : Real.log (1 - v * x) ≤ -(v * x + (v * x) ^ 2 / 2) := by
    have h := one_sub_le_exp_quad (v * x) hvx0 (by linarith)
    have := Real.log_le_log hpos h
    rwa [Real.log_exp] at this
  -- algebra
  have hd : κ - x = p * κ * x / 2 := by linear_combination hκq
  have hx2 : κ * x - κ * x ^ 2 / 2 ≤ x ^ 2 := by
    have : x ^ 2 = κ * x - p * κ * x ^ 2 / 2 := by linear_combination (-x) * hκq
    have h3 : p * κ * x ^ 2 ≤ κ * x ^ 2 := by
      have := mul_le_mul_of_nonneg_right hp1 (mul_nonneg hκ0 (sq_nonneg x)); nlinarith
    linarith
  have hM : 0 ≤ κ * (ab - x) / 2 := by have := mul_nonneg hκ0 (sub_nonneg.2 hxa); linarith
  have hbr : κ * ab / 2 - κ * ab ^ 2 / 4 - x ^ 2 / 2 ≤ κ * (ab - x) / 2 := by
    have : x ^ 2 ≤ ab ^ 2 := pow_le_pow_left₀ hx0 hxa 2
    have h4 : κ * x ^ 2 ≤ κ * ab ^ 2 := mul_le_mul_of_nonneg_left this hκ0
    linarith
  have hv2 : v ^ 2 ≤ v := by nlinarith
  have s1 : v ^ 2 * (κ * ab / 2 - κ * ab ^ 2 / 4 - x ^ 2 / 2) ≤ v ^ 2 * (κ * (ab - x) / 2) :=
    mul_le_mul_of_nonneg_left hbr (sq_nonneg v)
  have s2 : v ^ 2 * (κ * (ab - x) / 2) ≤ v * (κ * (ab - x) / 2) :=
    mul_le_mul_of_nonneg_right hv2 hM
  have s3 : v * (p * κ * x / 2) ≤ v * (κ * x / 2) := by
    apply mul_le_mul_of_nonneg_left _ hv0
    have := mul_le_mul_of_nonneg_right hp1 (mul_nonneg hκ0 hx0); linarith
  have e : v * κ - v * x = v * (p * κ * x / 2) := by rw [← hd]; ring
  nlinarith [s1, s2, s3, e, hlog]

lemma prod_eq_exp {ι : Type} [DecidableEq ι] (E : Finset ι) (a : ι → ℝ) (v : ℝ)
    (h : ∀ g ∈ E, 0 < 1 - v * a g) :
    ∏ g ∈ E, (1 - v * a g) = Real.exp (∑ g ∈ E, Real.log (1 - v * a g)) := by
  rw [Real.exp_sum]
  exact Finset.prod_congr rfl (fun g hg => (Real.exp_log (h g hg)).symm)

theorem envelope {ι : Type} [DecidableEq ι] (E : Finset ι) (a p : ι → ℝ) (ab v Kc : ℝ)
    (hab0 : 0 < ab) (hab1 : ab ≤ 1) (hvab : 0 < 1 - v * ab) (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (h : ∀ g ∈ E, 0 ≤ a g ∧ a g ≤ ab ∧ 0 ≤ p g ∧ p g ≤ 1) :
    Real.exp (-(v * (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc))
        + (v + Real.log (1 - v * ab) / ab) * ∑ g ∈ E, a g / (1 - p g * a g / 2))
      ≤ Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g) ∧
    Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g)
      ≤ Real.exp (-(v * (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc))
        + (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4) * ∑ g ∈ E, a g / (1 - p g * a g / 2)) := by
  have hpos : ∀ g ∈ E, 0 < 1 - v * a g := by
    intro g hg
    obtain ⟨h1, h2, -, -⟩ := h g hg
    have : v * a g ≤ v * ab := mul_le_mul_of_nonneg_left h2 hv0
    linarith
  rw [prod_eq_exp E a v hpos, ← Real.exp_add]
  have hsum : -(v * Kc) + ∑ g ∈ E, Real.log (1 - v * a g)
      = -(v * (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc))
        + ∑ g ∈ E, (v * (a g / (1 - p g * a g / 2)) + Real.log (1 - v * a g)) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
  rw [hsum]
  constructor
  · apply Real.exp_le_exp.2
    have : (v + Real.log (1 - v * ab) / ab) * ∑ g ∈ E, a g / (1 - p g * a g / 2)
        ≤ ∑ g ∈ E, (v * (a g / (1 - p g * a g / 2)) + Real.log (1 - v * a g)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro g hg
      obtain ⟨h1, h2, h3, h4⟩ := h g hg
      exact edge_lo (a g) (p g) ab v h1 h2 hab0 hab1 hvab h3 h4 hv0 hv1
    linarith
  · apply Real.exp_le_exp.2
    have : ∑ g ∈ E, (v * (a g / (1 - p g * a g / 2)) + Real.log (1 - v * a g))
        ≤ (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4) * ∑ g ∈ E, a g / (1 - p g * a g / 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro g hg
      obtain ⟨h1, h2, h3, h4⟩ := h g hg
      exact edge_hi (a g) (p g) ab v h1 h2 hab1 hvab h3 h4 hv0 hv1
    linarith

end OfflineStochMatch.Attenuation.EnvProof


namespace OfflineStochMatch.Attenuation.IbpProof

open intervalIntegral

/-- Derivative of the survival product `Φ(v) = e^{-v Kc} ∏ (1 - v a_g)`. -/
lemma hasDeriv_Phi {ι : Type} [DecidableEq ι] (E : Finset ι) (a : ι → ℝ) (Kc x : ℝ) :
    HasDerivAt (fun v => Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g))
      (-Kc * Real.exp (-(x * Kc)) * ∏ g ∈ E, (1 - x * a g)
        - Real.exp (-(x * Kc)) * ∑ g ∈ E, a g * ∏ h ∈ E.erase g, (1 - x * a h)) x := by
  have hP := HasDerivAt.fun_finsetProd (u := E) (f := fun g v => 1 - v * a g) (f' := fun g => -a g)
      (x := x) (fun g _ => by simpa using ((hasDerivAt_id' x).mul_const (a g)).const_sub 1)
  have hE : HasDerivAt (fun v => Real.exp (-(v * Kc))) (Real.exp (-(x * Kc)) * (-Kc)) x := by
    have := ((hasDerivAt_id' x).mul_const Kc).neg.exp
    simpa using this
  refine (hE.mul hP).congr_deriv ?_
  simp only [smul_eq_mul]
  rw [show (∑ i ∈ E, (∏ j ∈ E.erase i, (1 - x * a j)) * -a i)
      = -∑ g ∈ E, a g * ∏ h ∈ E.erase g, (1 - x * a h) by
    rw [← Finset.sum_neg_distrib]; apply Finset.sum_congr rfl; intro g _; ring]
  ring

lemma hasDeriv_beta (a κ x : ℝ) :
    HasDerivAt (fun v => 1 - v * a - Real.exp (-(v * κ)))
      (κ * Real.exp (-(x * κ)) - a) x := by
  have h1 := ((hasDerivAt_id' x).mul_const a).const_sub 1
  have h2 : HasDerivAt (fun v => Real.exp (-(v * κ))) (Real.exp (-(x * κ)) * (-κ)) x := by
    simpa using ((hasDerivAt_id' x).mul_const κ).neg.exp
  refine (h1.sub h2).congr_deriv ?_
  simp; ring


/-- The integration-by-parts identity behind the step lemma. -/
lemma ibp_identity {ι : Type} [DecidableEq ι] (E : Finset ι) (a p : ι → ℝ) (af pf κ Kc Rc : ℝ) :
    (∫ v in (0 : ℝ)..1, Real.exp (-(v * Kc)) *
          ((∏ g ∈ E, (1 - v * a g)) *
              ((1 - pf) * (af - κ * Real.exp (-(v * κ)))
                + Rc * (1 - v * af - Real.exp (-(v * κ))))
            + (∑ g ∈ E, (1 - p g) * a g * ∏ h ∈ E.erase g, (1 - v * a h)) *
              (1 - v * af - Real.exp (-(v * κ)))))
      = -(Real.exp (-Kc) * (∏ g ∈ E, (1 - a g))) * (1 - af - Real.exp (-κ))
        + pf * (∫ v in (0 : ℝ)..1, Real.exp (-(v * Kc)) * (∏ g ∈ E, (1 - v * a g)) *
            (κ * Real.exp (-(v * κ)) - af))
        - (∫ v in (0 : ℝ)..1, Real.exp (-(v * Kc)) *
            ((Kc - Rc) * (∏ g ∈ E, (1 - v * a g))
              + ∑ g ∈ E, p g * a g * ∏ h ∈ E.erase g, (1 - v * a h)) *
            (1 - v * af - Real.exp (-(v * κ)))) := by
  set Φ : ℝ → ℝ := fun v => Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g) with hΦ
  set Φ' : ℝ → ℝ := fun x => -Kc * Real.exp (-(x * Kc)) * ∏ g ∈ E, (1 - x * a g)
        - Real.exp (-(x * Kc)) * ∑ g ∈ E, a g * ∏ h ∈ E.erase g, (1 - x * a h) with hΦ'
  set β : ℝ → ℝ := fun v => 1 - v * af - Real.exp (-(v * κ)) with hβ
  set w : ℝ → ℝ := fun x => κ * Real.exp (-(x * κ)) - af with hw
  set Pt : ℝ → ℝ := fun v => Real.exp (-(v * Kc)) *
            ((Kc - Rc) * (∏ g ∈ E, (1 - v * a g))
              + ∑ g ∈ E, p g * a g * ∏ h ∈ E.erase g, (1 - v * a h)) *
            (1 - v * af - Real.exp (-(v * κ))) with hPt
  have hd : ∀ x ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun v => Φ v * β v) (Φ' x * β x + Φ x * w x) x := by
    intro x _
    exact (hasDeriv_Phi E a Kc x).mul (hasDeriv_beta af κ x)
  have hcont1 : Continuous (fun x => Φ' x * β x + Φ x * w x) := by
    simp only [hΦ, hΦ', hβ, hw]; fun_prop
  have hFTC := integral_eq_sub_of_hasDerivAt hd (hcont1.intervalIntegrable 0 1)
  have hc2 : Continuous (fun v => Φ v * w v) := by simp only [hΦ, hw]; fun_prop
  have hc3 : Continuous Pt := by simp only [hPt]; fun_prop
  have hpt : ∀ v, Real.exp (-(v * Kc)) *
          ((∏ g ∈ E, (1 - v * a g)) *
              ((1 - pf) * (af - κ * Real.exp (-(v * κ)))
                + Rc * (1 - v * af - Real.exp (-(v * κ))))
            + (∑ g ∈ E, (1 - p g) * a g * ∏ h ∈ E.erase g, (1 - v * a h)) *
              (1 - v * af - Real.exp (-(v * κ))))
        = pf * (Φ v * w v) - (Φ' v * β v + Φ v * w v) - Pt v := by
    intro v
    have hS : (∑ g ∈ E, (1 - p g) * a g * ∏ h ∈ E.erase g, (1 - v * a h))
        = (∑ g ∈ E, a g * ∏ h ∈ E.erase g, (1 - v * a h))
          - ∑ g ∈ E, p g * a g * ∏ h ∈ E.erase g, (1 - v * a h) := by
      rw [← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl; intro g _; ring
    simp only [hΦ, hΦ', hβ, hw, hPt]
    rw [hS]; ring
  rw [intervalIntegral.integral_congr (fun v _ => hpt v)]
  have hA : Continuous (fun x => pf * (Φ x * w x)) := continuous_const.mul hc2
  have hB : Continuous (fun x => pf * (Φ x * w x) - (Φ' x * β x + Φ x * w x)) := hA.sub hcont1
  rw [intervalIntegral.integral_sub (f := fun x => pf * (Φ x * w x) - (Φ' x * β x + Φ x * w x))
      (g := Pt) (hB.intervalIntegrable 0 1) (hc3.intervalIntegrable 0 1)]
  rw [intervalIntegral.integral_sub (f := fun x => pf * (Φ x * w x))
      (g := fun x => Φ' x * β x + Φ x * w x) (hA.intervalIntegrable 0 1)
      (hcont1.intervalIntegrable 0 1)]
  rw [intervalIntegral.integral_const_mul, hFTC]
  simp only [hΦ, hβ, hw, hPt]
  simp
  ring

end OfflineStochMatch.Attenuation.IbpProof


namespace OfflineStochMatch.Attenuation.RedProof

open OfflineStochMatch.Attenuation.EnvProof

/-- Scalar selection: if the true survival `Q` and survival×hazard `QH` obey the envelope
bounds, then the true integrand dominates both envelope bounds. -/
lemma sel (Q QH Qlo Qhi Rr hl hu1 hu2 α β : ℝ) (hQ0 : 0 ≤ Q) (hlo : Qlo ≤ Q) (hhi : Q ≤ Qhi)
    (hRr : 0 ≤ Rr) (hl0 : 0 ≤ hl) (hu10 : 0 ≤ hu1)
    (hlq : Q * hl * Rr ≤ QH) (huq : QH ≤ Q * hu1 * Rr) (hu2q : QH ≤ Qhi * hu2 * Rr) :
    max (min (Qlo * (α + Rr * min (hl * β) (hu1 * β))) (Qhi * (α + Rr * min (hl * β) (hu1 * β))))
      (min (Qlo * α) (Qhi * α) + Rr * min (Qlo * hl * β) (Qhi * min hu1 hu2 * β))
      ≤ Q * α + QH * β := by
  apply max_le
  · -- coupled bound
    have h1 : Q * (Rr * min (hl * β) (hu1 * β)) ≤ QH * β := by
      rcases le_total 0 β with hb | hb
      · have := mul_le_mul_of_nonneg_right hlq hb
        have h2 : Q * (Rr * min (hl * β) (hu1 * β)) ≤ Q * (Rr * (hl * β)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_left _ _) hRr) hQ0
        nlinarith
      · have := mul_le_mul_of_nonpos_right huq hb
        have h2 : Q * (Rr * min (hl * β) (hu1 * β)) ≤ Q * (Rr * (hu1 * β)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) hRr) hQ0
        nlinarith
    set g := α + Rr * min (hl * β) (hu1 * β)
    have h3 : min (Qlo * g) (Qhi * g) ≤ Q * g := by
      rcases le_total 0 g with hg | hg
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hlo hg)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hhi hg)
    have : Q * g = Q * α + Q * (Rr * min (hl * β) (hu1 * β)) := by ring
    linarith
  · have h1 : min (Qlo * α) (Qhi * α) ≤ Q * α := by
      rcases le_total 0 α with hg | hg
      · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hlo hg)
      · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hhi hg)
    have h2 : Rr * min (Qlo * hl * β) (Qhi * min hu1 hu2 * β) ≤ QH * β := by
      rcases le_total 0 β with hb | hb
      · have e1 : Qlo * hl * Rr ≤ Q * hl * Rr :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlo hl0) hRr
        have e2 := mul_le_mul_of_nonneg_right (e1.trans hlq) hb
        have e3 : Rr * min (Qlo * hl * β) (Qhi * min hu1 hu2 * β) ≤ Rr * (Qlo * hl * β) :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hRr
        nlinarith
      · have e1 : QH ≤ Qhi * min hu1 hu2 * Rr := by
          rcases min_choice hu1 hu2 with h | h
          · rw [h]
            have : Q * hu1 * Rr ≤ Qhi * hu1 * Rr :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhi hu10) hRr
            linarith
          · rw [h]; exact hu2q
        have e2 := mul_le_mul_of_nonpos_right e1 hb
        have e3 : Rr * min (Qlo * hl * β) (Qhi * min hu1 hu2 * β)
            ≤ Rr * (Qhi * min hu1 hu2 * β) := mul_le_mul_of_nonneg_left (min_le_right _ _) hRr
        nlinarith
    linarith

/-- Hazard ratio bounds. -/
lemma hratio (x p ab v : ℝ) (hx0 : 0 ≤ x) (hxa : x ≤ ab) (hab1 : ab ≤ 1) (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hv0 : 0 ≤ v) (hvab : 0 < 1 - v * ab) :
    min 1 ((1 - ab / 2) / (1 - v * ab)) ≤ (1 - p * x / 2) / (1 - v * x) ∧
      (1 - p * x / 2) / (1 - v * x) ≤ 1 / (1 - v * ab) := by
  have hvx : v * x ≤ v * ab := mul_le_mul_of_nonneg_left hxa hv0
  have hpx : 0 < 1 - v * x := by linarith
  have hx1 : x ≤ 1 := le_trans hxa hab1
  constructor
  · have hF : (1 - x / 2) / (1 - v * x) ≤ (1 - p * x / 2) / (1 - v * x) := by
      apply div_le_div_of_nonneg_right _ hpx.le
      have := mul_le_mul_of_nonneg_right hp1 hx0; linarith
    refine le_trans ?_ hF
    rcases le_total (1 / 2) v with hv | hv
    · apply (min_le_left _ _).trans
      rw [le_div_iff₀ hpx]
      nlinarith
    · apply (min_le_right _ _).trans
      rw [div_le_div_iff₀ hvab hpx]
      nlinarith [mul_nonneg (sub_nonneg.2 hxa) (sub_nonneg.2 hv)]
  · rw [div_le_div_iff₀ hpx hvab]
    have : 0 ≤ p * x / 2 := by positivity
    nlinarith


/-- The envelope integrand is below `Q α + QH β` once the envelope bounds hold. -/
lemma pw_scalar (a p K R v Q QH : ℝ) (κ Kr Rr ab m M Qlo Qhi hl hu1 hu2 α β : ℝ)
    (hκ : κ = a / (1 - p * a / 2)) (hKr : Kr = K - κ) (hRr' : Rr = R - (1 - p) * κ)
    (hab : ab = min a Kr) (hm : m = v + Real.log (1 - v * ab) / ab)
    (hM : M = v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4)
    (hQlo : Qlo = Real.exp (-(v * Kr) + m * Kr)) (hQhi : Qhi = Real.exp (-(v * Kr) + M * Kr))
    (hhl : hl = min 1 ((1 - ab / 2) / (1 - v * ab))) (hhu1 : hu1 = 1 / (1 - v * ab))
    (hhu2 : hu2 = Real.exp (max (v - M) 0 * (ab / (1 - ab / 2))))
    (hα : α = (1 - p) * (a - κ * Real.exp (-(v * κ))))
    (hβ : β = 1 - v * a - Real.exp (-(v * κ)))
    (hQ0 : 0 ≤ Q) (hlo : Qlo ≤ Q) (hhi : Q ≤ Qhi)
    (hRr : 0 ≤ Rr) (hl0 : 0 ≤ hl) (hu10 : 0 ≤ hu1)
    (hlq : Q * hl * Rr ≤ QH) (huq : QH ≤ Q * hu1 * Rr) (hu2q : QH ≤ Qhi * hu2 * Rr) :
    stepEnvIntegrand a p K R v ≤ Q * α + QH * β := by
  have key := sel Q QH Qlo Qhi Rr hl hu1 hu2 α β hQ0 hlo hhi hRr hl0 hu10 hlq huq hu2q
  subst hα hβ hhu2 hhu1 hhl hQlo hQhi hM hm hab hRr' hKr hκ
  exact key


/-- One edge: the hazard term against the full product. -/
lemma term (x pg v ab P Pf : ℝ) (hx0 : 0 ≤ x) (hxa : x ≤ ab) (hab1 : ab ≤ 1) (hpg0 : 0 ≤ pg)
    (hpg1 : pg ≤ 1) (hv0 : 0 ≤ v) (hvab : 0 < 1 - v * ab) (hP : Pf = (1 - v * x) * P) (hP0 : 0 ≤ P) :
    min 1 ((1 - ab / 2) / (1 - v * ab)) * ((1 - pg) * (x / (1 - pg * x / 2))) * Pf ≤ (1 - pg) * x * P ∧
      (1 - pg) * x * P ≤ 1 / (1 - v * ab) * ((1 - pg) * (x / (1 - pg * x / 2))) * Pf := by
  obtain ⟨h1, h2⟩ := hratio x pg ab v hx0 hxa hab1 hpg0 hpg1 hv0 hvab
  have hx1 : x ≤ 1 := le_trans hxa hab1
  have hq : 0 < 1 - pg * x / 2 := by
    have := mul_le_mul hpg1 hx1 hx0 zero_le_one; linarith
  have hvx : v * x ≤ v * ab := mul_le_mul_of_nonneg_left hxa hv0
  have hpx : 0 < 1 - v * x := by linarith
  have hX : 0 ≤ (1 - pg) * (x / (1 - pg * x / 2)) * Pf := by
    rw [hP]; have := sub_nonneg.2 hpg1; positivity
  have key : (1 - pg) * x * P
      = (1 - pg * x / 2) / (1 - v * x) * ((1 - pg) * (x / (1 - pg * x / 2)) * Pf) := by
    have e1 : (1 - pg * x / 2) ≠ 0 := hq.ne'
    have e2 : (1 - v * x) ≠ 0 := hpx.ne'
    have e3 : (2 - pg * x) * (1 - x * v) ≠ 0 :=
      mul_ne_zero (by intro h; apply e1; linarith) (by intro h; apply e2; linarith)
    rw [hP, div_mul_eq_mul_div, eq_div_iff e2]
    have hc : x / (1 - pg * x / 2) * (1 - pg * x / 2) = x := div_mul_cancel₀ _ e1
    linear_combination (-(1 - pg) * (1 - v * x) * P) * hc
  rw [key, mul_assoc, mul_assoc (1 / (1 - v * ab))]
  exact ⟨mul_le_mul_of_nonneg_right h1 hX, mul_le_mul_of_nonneg_right h2 hX⟩

lemma kap_facts (x pg : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hpg0 : 0 ≤ pg) (hpg1 : pg ≤ 1) :
    0 < 1 - pg * x / 2 ∧ x ≤ x / (1 - pg * x / 2) ∧ 0 ≤ x / (1 - pg * x / 2) := by
  have hq : 0 < 1 - pg * x / 2 := by
    have := mul_le_mul hpg1 hx1 hx0 zero_le_one; linarith
  refine ⟨hq, ?_, div_nonneg hx0 hq.le⟩
  rw [le_div_iff₀ hq]
  have : 0 ≤ pg * x / 2 := by positivity
  nlinarith

lemma kap_le (x pg ab : ℝ) (hx0 : 0 ≤ x) (hxa : x ≤ ab) (hab1 : ab ≤ 1) (hpg0 : 0 ≤ pg)
    (hpg1 : pg ≤ 1) : x / (1 - pg * x / 2) ≤ ab / (1 - ab / 2) := by
  have hx1 : x ≤ 1 := le_trans hxa hab1
  have hq : 0 < 1 - pg * x / 2 := (kap_facts x pg hx0 hx1 hpg0 hpg1).1
  have hq2 : 0 < 1 - ab / 2 := by linarith
  rw [div_le_div_iff₀ hq hq2]
  have := mul_le_mul_of_nonneg_left hpg1 hx0
  nlinarith

/-- Hazard-weighted sum vs. survival × rate, both directions. -/
lemma QH_lohi {ι : Type} [DecidableEq ι] (E : Finset ι) (a p : ι → ℝ) (v Kc Rc ab : ℝ)
    (h : ∀ g ∈ E, 0 ≤ a g ∧ a g ≤ ab ∧ 0 ≤ p g ∧ p g ≤ 1) (hab1 : ab ≤ 1)
    (hvab : 0 < 1 - v * ab) (hv0 : 0 ≤ v) (hRc : 0 ≤ Rc) (hab0 : 0 ≤ ab) :
    Real.exp (-(v * Kc)) * (∏ g ∈ E, (1 - v * a g)) * min 1 ((1 - ab / 2) / (1 - v * ab)) *
        (∑ g ∈ E, (1 - p g) * (a g / (1 - p g * a g / 2)) + Rc)
      ≤ Real.exp (-(v * Kc)) * (Rc * ∏ g ∈ E, (1 - v * a g)
          + ∑ g ∈ E, (1 - p g) * a g * ∏ h ∈ E.erase g, (1 - v * a h)) ∧
    Real.exp (-(v * Kc)) * (Rc * ∏ g ∈ E, (1 - v * a g)
          + ∑ g ∈ E, (1 - p g) * a g * ∏ h ∈ E.erase g, (1 - v * a h))
      ≤ Real.exp (-(v * Kc)) * (∏ g ∈ E, (1 - v * a g)) * (1 / (1 - v * ab)) *
        (∑ g ∈ E, (1 - p g) * (a g / (1 - p g * a g / 2)) + Rc) := by
  have hpos : ∀ g ∈ E, 0 < 1 - v * a g := by
    intro g hg
    obtain ⟨h1, h2, -, -⟩ := h g hg
    have : v * a g ≤ v * ab := mul_le_mul_of_nonneg_left h2 hv0
    linarith
  set Pf := ∏ g ∈ E, (1 - v * a g) with hPf
  have hPf0 : 0 ≤ Pf := Finset.prod_nonneg fun g hg => (hpos g hg).le
  have hT : ∀ g ∈ E,
      min 1 ((1 - ab / 2) / (1 - v * ab)) * ((1 - p g) * (a g / (1 - p g * a g / 2))) * Pf
        ≤ (1 - p g) * a g * ∏ h ∈ E.erase g, (1 - v * a h) ∧
      (1 - p g) * a g * ∏ h ∈ E.erase g, (1 - v * a h)
        ≤ 1 / (1 - v * ab) * ((1 - p g) * (a g / (1 - p g * a g / 2))) * Pf := by
    intro g hg
    obtain ⟨h1, h2, h3, h4⟩ := h g hg
    exact term (a g) (p g) v ab _ Pf h1 h2 hab1 h3 h4 hv0 hvab
      (Finset.mul_prod_erase E (fun g => 1 - v * a g) hg).symm
      (Finset.prod_nonneg fun h hh => (hpos h (Finset.mem_of_mem_erase hh)).le)
  have hS1 := Finset.sum_le_sum fun g hg => (hT g hg).1
  have hS2 := Finset.sum_le_sum fun g hg => (hT g hg).2
  rw [← Finset.sum_mul, ← Finset.mul_sum] at hS1 hS2
  have hhl1 : min 1 ((1 - ab / 2) / (1 - v * ab)) ≤ 1 := min_le_left _ _
  have hhu1 : 1 ≤ 1 / (1 - v * ab) := by
    rw [le_div_iff₀ hvab]; have := mul_nonneg hv0 hab0; linarith
  have he : 0 ≤ Real.exp (-(v * Kc)) := (Real.exp_pos _).le
  have hc1 : min 1 ((1 - ab / 2) / (1 - v * ab)) * Rc * Pf ≤ 1 * Rc * Pf :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhl1 hRc) hPf0
  have hc2 : 1 * Rc * Pf ≤ 1 / (1 - v * ab) * Rc * Pf :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhu1 hRc) hPf0
  constructor
  · calc _ = Real.exp (-(v * Kc)) * (Pf * min 1 ((1 - ab / 2) / (1 - v * ab)) *
          (∑ g ∈ E, (1 - p g) * (a g / (1 - p g * a g / 2)) + Rc)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) he
  · calc _ ≤ Real.exp (-(v * Kc)) * (Pf * (1 / (1 - v * ab)) *
          (∑ g ∈ E, (1 - p g) * (a g / (1 - p g * a g / 2)) + Rc)) :=
            mul_le_mul_of_nonneg_left (by linarith) he
      _ = _ := by ring


lemma m_nonpos (v ab : ℝ) (hab0 : 0 < ab) (hvab : 0 < 1 - v * ab) :
    v + Real.log (1 - v * ab) / ab ≤ 0 := by
  have h := Real.log_le_sub_one_of_pos hvab
  have : Real.log (1 - v * ab) / ab ≤ -v := by
    rw [div_le_iff₀ hab0]; linarith
  linarith

lemma M_nonneg (v ab : ℝ) (hab0 : 0 ≤ ab) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4 := by
  have := sub_nonneg.2 hv1
  positivity

/-- Survival envelope with the total rest load `S + Kc`. -/
lemma Q_lohi {ι : Type} [DecidableEq ι] (E : Finset ι) (a p : ι → ℝ) (v Kc ab : ℝ)
    (h : ∀ g ∈ E, 0 ≤ a g ∧ a g ≤ ab ∧ 0 ≤ p g ∧ p g ≤ 1) (hab0 : 0 < ab) (hab1 : ab ≤ 1)
    (hvab : 0 < 1 - v * ab) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hKc : 0 ≤ Kc) :
    Real.exp (-(v * (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc))
        + (v + Real.log (1 - v * ab) / ab) * (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc))
      ≤ Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g) ∧
    Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g)
      ≤ Real.exp (-(v * (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc))
        + (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4) * (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc)) := by
  obtain ⟨e1, e2⟩ := envelope E a p ab v Kc hab0 hab1 hvab hv0 hv1 h
  have hm := m_nonpos v ab hab0 hvab
  have hM := M_nonneg v ab hab0.le hv0 hv1
  constructor
  · refine le_trans (Real.exp_le_exp.2 ?_) e1
    have := mul_nonpos_of_nonpos_of_nonneg hm hKc
    nlinarith
  · refine le_trans e2 (Real.exp_le_exp.2 ?_)
    have := mul_nonneg hM hKc
    nlinarith

/-- The joint bound on the hazard-weighted sum via the envelope of each `E.erase g`. -/
lemma QH_hu2 {ι : Type} [DecidableEq ι] (E : Finset ι) (a p : ι → ℝ) (v Kc Rc ab : ℝ)
    (h : ∀ g ∈ E, 0 ≤ a g ∧ a g ≤ ab ∧ 0 ≤ p g ∧ p g ≤ 1) (hab0 : 0 < ab) (hab1 : ab ≤ 1)
    (hvab : 0 < 1 - v * ab) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hKc : 0 ≤ Kc) (hRc : 0 ≤ Rc) :
    Real.exp (-(v * Kc)) * (Rc * ∏ g ∈ E, (1 - v * a g)
          + ∑ g ∈ E, (1 - p g) * a g * ∏ h ∈ E.erase g, (1 - v * a h))
      ≤ Real.exp (-(v * (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc))
          + (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4) * (∑ g ∈ E, a g / (1 - p g * a g / 2) + Kc))
        * Real.exp (max (v - (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4)) 0 * (ab / (1 - ab / 2)))
        * (∑ g ∈ E, (1 - p g) * (a g / (1 - p g * a g / 2)) + Rc) := by
  set M := v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4 with hM
  set S := ∑ g ∈ E, a g / (1 - p g * a g / 2) with hS
  set Qh := Real.exp (-(v * (S + Kc)) + M * (S + Kc)) with hQh
  set c := ab / (1 - ab / 2) with hc
  set H := Real.exp (max (v - M) 0 * c) with hH
  have hM0 : 0 ≤ M := M_nonneg v ab hab0.le hv0 hv1
  have hc0 : 0 ≤ c := div_nonneg hab0.le (by linarith)
  have hmx : 0 ≤ max (v - M) 0 := le_max_right _ _
  have hH1 : 1 ≤ H := Real.one_le_exp (mul_nonneg hmx hc0)
  have hQh0 : 0 ≤ Qh := (Real.exp_pos _).le
  have he : 0 ≤ Real.exp (-(v * Kc)) := (Real.exp_pos _).le
  have hpos : ∀ g ∈ E, 0 < 1 - v * a g := by
    intro g hg
    obtain ⟨h1, h2, -, -⟩ := h g hg
    have : v * a g ≤ v * ab := mul_le_mul_of_nonneg_left h2 hv0
    linarith
  -- Rc part
  have hR0 : Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g) ≤ Qh * H := by
    have := (Q_lohi E a p v Kc ab h hab0 hab1 hvab hv0 hv1 hKc).2
    calc _ ≤ Qh := this
      _ = Qh * 1 := (mul_one _).symm
      _ ≤ Qh * H := mul_le_mul_of_nonneg_left hH1 hQh0
  -- per-edge part
  have hT : ∀ g ∈ E, (1 - p g) * a g * (Real.exp (-(v * Kc)) * ∏ h ∈ E.erase g, (1 - v * a h))
      ≤ (1 - p g) * (a g / (1 - p g * a g / 2)) * (Qh * H) := by
    intro g hg
    obtain ⟨h1, h2, h3, h4⟩ := h g hg
    have hE' : ∀ k ∈ E.erase g, 0 ≤ a k ∧ a k ≤ ab ∧ 0 ≤ p k ∧ p k ≤ 1 :=
      fun k hk => h k (Finset.mem_of_mem_erase hk)
    have env := (envelope (E.erase g) a p ab v Kc hab0 hab1 hvab hv0 hv1 hE').2
    obtain ⟨hq, hxk, hk0⟩ := kap_facts (a g) (p g) h1 (le_trans h2 hab1) h3 h4
    have hkc := kap_le (a g) (p g) ab h1 h2 hab1 h3 h4
    have hSg := Finset.add_sum_erase E (fun g => a g / (1 - p g * a g / 2)) hg
    set Sg := ∑ k ∈ E.erase g, a k / (1 - p k * a k / 2)
    set κg := a g / (1 - p g * a g / 2)
    have hexp : -(v * (Sg + Kc)) + M * Sg ≤ -(v * (S + Kc)) + M * (S + Kc) + max (v - M) 0 * c := by
      have i1 : max (v - M) 0 * κg ≤ max (v - M) 0 * c := mul_le_mul_of_nonneg_left hkc hmx
      have i2 : (v - M) * κg ≤ max (v - M) 0 * κg := mul_le_mul_of_nonneg_right (le_max_left _ _) hk0
      have i3 : 0 ≤ M * Kc := mul_nonneg hM0 hKc
      have hSS : S = κg + Sg := hSg.symm
      rw [hSS]; nlinarith
    have hb : Real.exp (-(v * Kc)) * ∏ h ∈ E.erase g, (1 - v * a h) ≤ Qh * H := by
      refine le_trans env ?_
      rw [hQh, hH, ← Real.exp_add]
      exact Real.exp_le_exp.2 hexp
    have hpg : 0 ≤ 1 - p g := sub_nonneg.2 h4
    exact mul_le_mul (mul_le_mul_of_nonneg_left hxk hpg) hb
      (mul_nonneg he (Finset.prod_nonneg fun k hk => (hpos k (Finset.mem_of_mem_erase hk)).le))
      (mul_nonneg hpg hk0)
  have hsum := Finset.sum_le_sum hT
  rw [← Finset.sum_mul] at hsum
  have hL : Real.exp (-(v * Kc)) * (Rc * ∏ g ∈ E, (1 - v * a g)
          + ∑ g ∈ E, (1 - p g) * a g * ∏ h ∈ E.erase g, (1 - v * a h))
      = Rc * (Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g))
        + ∑ g ∈ E, (1 - p g) * a g * (Real.exp (-(v * Kc)) * ∏ h ∈ E.erase g, (1 - v * a h)) := by
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun g _ => by ring
  rw [hL]
  have hR1 := mul_le_mul_of_nonneg_left hR0 hRc
  calc _ ≤ Rc * (Qh * H) + (∑ g ∈ E, (1 - p g) * (a g / (1 - p g * a g / 2))) * (Qh * H) := by
        linarith
    _ = _ := by ring


/-- Pointwise: the envelope integrand is below the true Δ-form integrand of the step lemma. -/
lemma pointwise {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ) (f : ι)
    (hf : f ∈ D)
    (hp : ∀ g ∈ D, 0 ≤ p g ∧ p g ≤ 1)
    (ha : ∀ g ∈ D, 0 ≤ a g ∧ a g ≤ Real.exp (-(p g / 2)))
    (hmax : ∀ g ∈ D, a g ≤ a f)
    (Kc Rc R K : ℝ) (hRc : 0 ≤ Rc) (hRcK : Rc ≤ Kc)
    (hR : R = ∑ g ∈ D, (1 - p g) * (a g / (1 - p g * a g / 2)) + Rc)
    (hK : K = ∑ g ∈ D, a g / (1 - p g * a g / 2) + Kc)
    (hpos : 0 < a f) (v : ℝ) (hv0 : 0 < v) (hv1 : v < 1) :
    stepEnvIntegrand (a f) (p f) K R v ≤
      Real.exp (-(v * Kc)) *
          ((∏ g ∈ D.erase f, (1 - v * a g)) *
              ((1 - p f) * (a f - a f / (1 - p f * a f / 2) *
                  Real.exp (-(v * (a f / (1 - p f * a f / 2)))))
                + Rc * (1 - v * a f - Real.exp (-(v * (a f / (1 - p f * a f / 2))))))
            + (∑ g ∈ D.erase f, (1 - p g) * a g * ∏ h ∈ (D.erase f).erase g, (1 - v * a h)) *
              (1 - v * a f - Real.exp (-(v * (a f / (1 - p f * a f / 2)))))) := by
  have ha1 : ∀ g ∈ D, 0 ≤ a g ∧ a g ≤ 1 := by
    intro g hg
    obtain ⟨h1, h2⟩ := ha g hg
    obtain ⟨h3, -⟩ := hp g hg
    exact ⟨h1, h2.trans (Real.exp_le_one_iff.2 (by linarith))⟩
  set E := D.erase f with hEdef
  set S := ∑ g ∈ E, a g / (1 - p g * a g / 2) with hS
  set κf := a f / (1 - p f * a f / 2) with hκf
  have hkD : ∀ g ∈ D, 0 < 1 - p g * a g / 2 ∧ a g ≤ a g / (1 - p g * a g / 2) ∧
      0 ≤ a g / (1 - p g * a g / 2) := fun g hg =>
    kap_facts (a g) (p g) (ha1 g hg).1 (ha1 g hg).2 (hp g hg).1 (hp g hg).2
  have hKc : 0 ≤ Kc := le_trans hRc hRcK
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun g hg => (hkD g (Finset.mem_of_mem_erase hg)).2.2
  have hKr : S + Kc = K - κf := by
    have := Finset.add_sum_erase D (fun g => a g / (1 - p g * a g / 2)) hf
    rw [hK, ← this]; ring
  set Rs := ∑ g ∈ E, (1 - p g) * (a g / (1 - p g * a g / 2)) with hRs
  have hRr : Rs + Rc = R - (1 - p f) * κf := by
    have := Finset.add_sum_erase D (fun g => (1 - p g) * (a g / (1 - p g * a g / 2))) hf
    rw [hR, ← this]; ring
  have hRs0 : 0 ≤ Rs := Finset.sum_nonneg fun g hg => by
    have hg' := Finset.mem_of_mem_erase hg
    exact mul_nonneg (sub_nonneg.2 (hp g hg').2) (hkD g hg').2.2
  set ab := min (a f) (S + Kc) with hab
  have hab0 : 0 ≤ ab := le_min hpos.le (by linarith)
  have hab1 : ab ≤ 1 := (min_le_left _ _).trans (ha1 f hf).2
  have hvab : 0 < 1 - v * ab := by
    have := mul_le_mul_of_nonneg_left hab1 hv0.le; linarith
  have hE : ∀ g ∈ E, 0 ≤ a g ∧ a g ≤ ab ∧ 0 ≤ p g ∧ p g ≤ 1 := by
    intro g hg
    have hg' := Finset.mem_of_mem_erase hg
    refine ⟨(ha1 g hg').1, le_min (hmax g hg') ?_, (hp g hg').1, (hp g hg').2⟩
    have := Finset.single_le_sum (f := fun g => a g / (1 - p g * a g / 2))
      (fun k hk => (hkD k (Finset.mem_of_mem_erase hk)).2.2) hg
    have := (hkD g hg').2.1
    linarith
  obtain ⟨hlq, huq⟩ := QH_lohi E a p v Kc Rc ab hE hab1 hvab hv0.le hRc hab0
  have hQ0 : 0 ≤ Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g) :=
    mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun g hg => by
      obtain ⟨h1, h2, -, -⟩ := hE g hg
      have : v * a g ≤ v * ab := mul_le_mul_of_nonneg_left h2 hv0.le
      linarith)
  have hl0 : 0 ≤ min 1 ((1 - ab / 2) / (1 - v * ab)) :=
    le_min zero_le_one (div_nonneg (by linarith) hvab.le)
  have hu10 : 0 ≤ 1 / (1 - v * ab) := (one_div_pos.2 hvab).le
  have hRr0 : 0 ≤ Rs + Rc := by linarith
  -- envelope bounds (case split on the rest load)
  have hlohi : Real.exp (-(v * (S + Kc)) + (v + Real.log (1 - v * ab) / ab) * (S + Kc))
        ≤ Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g) ∧
      Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g)
        ≤ Real.exp (-(v * (S + Kc)) + (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4) * (S + Kc)) ∧
      Real.exp (-(v * Kc)) * (Rc * ∏ g ∈ E, (1 - v * a g)
          + ∑ g ∈ E, (1 - p g) * a g * ∏ h ∈ E.erase g, (1 - v * a h))
        ≤ Real.exp (-(v * (S + Kc)) + (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4) * (S + Kc))
          * Real.exp (max (v - (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4)) 0 * (ab / (1 - ab / 2)))
          * (Rs + Rc) := by
    rcases eq_or_lt_of_le (add_nonneg hS0 hKc) with h0 | h0
    · -- empty rest load
      have hKc0 : Kc = 0 := by linarith
      have hS00 : S = 0 := by linarith
      have hP1 : ∏ g ∈ E, (1 - v * a g) = 1 := by
        apply Finset.prod_eq_one
        intro g hg
        have hg' := Finset.mem_of_mem_erase hg
        have := Finset.single_le_sum (f := fun g => a g / (1 - p g * a g / 2))
          (fun k hk => (hkD k (Finset.mem_of_mem_erase hk)).2.2) hg
        have := (hkD g hg').2.1
        have := (ha1 g hg').1
        have : a g = 0 := by linarith
        rw [this]; ring
      have hQ1 : Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g) = 1 := by
        rw [hP1, hKc0]; simp
      rw [hQ1, ← h0]
      simp only [mul_zero, neg_zero, add_zero, Real.exp_zero, le_refl, true_and]
      have hRr00 : Rs + Rc = 0 := by
        have hRc0 : Rc = 0 := by linarith
        have : Rs ≤ 0 := by
          have hle : Rs ≤ S := Finset.sum_le_sum fun g hg => by
            have hg' := Finset.mem_of_mem_erase hg
            have := (hkD g hg').2.2
            have := (hp g hg').1
            nlinarith
          linarith
        linarith
      have := huq
      rw [hRr00, mul_zero] at this ⊢
      exact this
    · have hab0' : 0 < ab := lt_min hpos h0
      obtain ⟨q1, q2⟩ := Q_lohi E a p v Kc ab hE hab0' hab1 hvab hv0.le hv1.le hKc
      exact ⟨q1, q2, QH_hu2 E a p v Kc Rc ab hE hab0' hab1 hvab hv0.le hv1.le hKc hRc⟩
  obtain ⟨hlo, hhi, hu2q⟩ := hlohi
  have key := pw_scalar (a f) (p f) K R v (Real.exp (-(v * Kc)) * ∏ g ∈ E, (1 - v * a g))
    (Real.exp (-(v * Kc)) * (Rc * ∏ g ∈ E, (1 - v * a g)
          + ∑ g ∈ E, (1 - p g) * a g * ∏ h ∈ E.erase g, (1 - v * a h)))
    κf (S + Kc) (Rs + Rc) ab _ _ _ _ _ _ _ _ _ rfl hKr hRr rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    hQ0 hlo hhi hRr0 hl0 hu10 hlq huq hu2q
  refine key.trans (le_of_eq ?_)
  ring


lemma low_core (Qlo Qhi hl hu1 hu2 Rr α β : ℝ) (hQlo0 : 0 ≤ Qlo) (hQlo1 : Qlo ≤ 1)
    (hQhi0 : 0 ≤ Qhi) (hQhi1 : Qhi ≤ 1) (hl0 : 0 ≤ hl) (hl1 : hl ≤ 1) (hu0 : 0 ≤ min hu1 hu2)
    (hu8 : min hu1 hu2 ≤ 8) (hRr0 : 0 ≤ Rr) (hα2 : -2 ≤ α) (hβ1 : -1 ≤ β) :
    -(2 + 8 * Rr) ≤
      max (min (Qlo * (α + Rr * min (hl * β) (hu1 * β))) (Qhi * (α + Rr * min (hl * β) (hu1 * β))))
        (min (Qlo * α) (Qhi * α) + Rr * min (Qlo * hl * β) (Qhi * min hu1 hu2 * β)) := by
  have b1 : -2 ≤ min (Qlo * α) (Qhi * α) := by
    apply le_min
    · have := mul_nonneg hQlo0 (by linarith : 0 ≤ α + 2); nlinarith
    · have := mul_nonneg hQhi0 (by linarith : 0 ≤ α + 2); nlinarith
  have b2 : -8 ≤ min (Qlo * hl * β) (Qhi * min hu1 hu2 * β) := by
    apply le_min
    · have h0 : 0 ≤ Qlo * hl := mul_nonneg hQlo0 hl0
      have h1 : Qlo * hl ≤ 1 := by
        have := mul_le_mul hQlo1 hl1 hl0 zero_le_one; linarith
      have := mul_nonneg h0 (by linarith : 0 ≤ β + 1); nlinarith
    · have h0 : 0 ≤ Qhi * min hu1 hu2 := mul_nonneg hQhi0 hu0
      have h1 : Qhi * min hu1 hu2 ≤ 8 := by
        have := mul_le_mul hQhi1 hu8 hu0 zero_le_one; linarith
      have := mul_nonneg h0 (by linarith : 0 ≤ β + 1); nlinarith
  have b3 := mul_le_mul_of_nonneg_left b2 hRr0
  exact le_trans (by linarith) (le_max_right _ _)

lemma fact_Q (v ab Kr : ℝ) (hab0 : 0 ≤ ab) (hab1 : ab ≤ 1) (hKr0 : 0 ≤ Kr) (hv0 : 0 ≤ v)
    (hv1 : v < 1) :
    (0 ≤ Real.exp (-(v * Kr) + (v + Real.log (1 - v * ab) / ab) * Kr) ∧
      Real.exp (-(v * Kr) + (v + Real.log (1 - v * ab) / ab) * Kr) ≤ 1) ∧
    (0 ≤ Real.exp (-(v * Kr) + (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4) * Kr) ∧
      Real.exp (-(v * Kr) + (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4) * Kr) ≤ 1) := by
  have hvab' : v * ab ≤ v := mul_le_of_le_one_right hv0 hab1
  have hvab : 0 < 1 - v * ab := by linarith
  have hvab0 : 0 ≤ v * ab := mul_nonneg hv0 hab0
  refine ⟨⟨(Real.exp_pos _).le, ?_⟩, ⟨(Real.exp_pos _).le, ?_⟩⟩
  · rw [Real.exp_le_one_iff]
    have h1 : Real.log (1 - v * ab) ≤ 0 := Real.log_nonpos hvab.le (by linarith)
    have h2 := div_nonpos_of_nonpos_of_nonneg h1 hab0
    have := mul_nonpos_of_nonpos_of_nonneg h2 hKr0
    linarith
  · rw [Real.exp_le_one_iff]
    have e1 : v * ab / 2 * (1 - v) ≤ v / 2 := by
      have := mul_le_mul_of_nonneg_right hvab' (by linarith : (0:ℝ) ≤ 1 - v)
      nlinarith
    have e2 : v ^ 2 * ab ^ 2 / 4 ≤ v / 4 := by
      have : (v * ab) * (v * ab) ≤ v * 1 := mul_le_mul (hvab'.trans hv1.le |>.trans le_rfl |> fun h => by
        exact le_trans hvab' (le_of_eq rfl)) (by linarith) hvab0 hv0
      nlinarith
    have : (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4 - v) * Kr ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) hKr0
    linarith

lemma exp2_le : Real.exp 2 ≤ 8 := by
  have h1 := Real.exp_one_lt_d9
  have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith [Real.exp_pos 1]

lemma fact_h (v ab : ℝ) (hab0 : 0 ≤ ab) (hab1 : ab ≤ 1) (hv0 : 0 ≤ v) (hv1 : v < 1) :
    (0 ≤ min 1 ((1 - ab / 2) / (1 - v * ab)) ∧ min 1 ((1 - ab / 2) / (1 - v * ab)) ≤ 1) ∧
    (0 ≤ min (1 / (1 - v * ab)) (Real.exp (max (v - (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4)) 0
        * (ab / (1 - ab / 2)))) ∧
      min (1 / (1 - v * ab)) (Real.exp (max (v - (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4)) 0
        * (ab / (1 - ab / 2)))) ≤ 8) := by
  have hvab' : v * ab ≤ v := mul_le_of_le_one_right hv0 hab1
  have hvab : 0 < 1 - v * ab := by linarith
  have hM0 := M_nonneg v ab hab0 hv0 hv1.le
  refine ⟨⟨le_min zero_le_one (div_nonneg (by linarith) hvab.le), min_le_left _ _⟩,
    ⟨le_min (one_div_pos.2 hvab).le (Real.exp_pos _).le, (min_le_right _ _).trans ?_⟩⟩
  have i1 : max (v - (v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4)) 0 ≤ 1 :=
    max_le (by linarith) zero_le_one
  have i2 : ab / (1 - ab / 2) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have i3 : 0 ≤ ab / (1 - ab / 2) := div_nonneg hab0 (by linarith)
  have i4 := mul_le_mul i1 i2 i3 zero_le_one
  exact (Real.exp_le_exp.2 (by linarith)).trans exp2_le

lemma fact_ab (a p v : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hv0 : 0 ≤ v) (hv1 : v < 1) :
    -2 ≤ (1 - p) * (a - a / (1 - p * a / 2) * Real.exp (-(v * (a / (1 - p * a / 2))))) ∧
    -1 ≤ 1 - v * a - Real.exp (-(v * (a / (1 - p * a / 2)))) := by
  have hq : 1 / 2 ≤ 1 - p * a / 2 := by
    have := mul_le_mul hp1 ha1 ha0 zero_le_one; linarith
  set κ := a / (1 - p * a / 2)
  have hκ0 : 0 ≤ κ := div_nonneg ha0 (by linarith)
  have hκ2 : κ ≤ 2 := by
    show a / (1 - p * a / 2) ≤ 2
    rw [div_le_iff₀ (by linarith)]; linarith
  have hE0 : 0 < Real.exp (-(v * κ)) := Real.exp_pos _
  have hE1 : Real.exp (-(v * κ)) ≤ 1 := Real.exp_le_one_iff.2 (by
    have := mul_nonneg hv0 hκ0; linarith)
  constructor
  · have i1 : κ * Real.exp (-(v * κ)) ≤ 2 := by
      have := mul_le_mul hκ2 hE1 hE0.le zero_le_two; linarith
    have i3 : (1 - p) * (-2) ≤ (1 - p) * (a - κ * Real.exp (-(v * κ))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  · have := mul_le_mul hv1.le ha1 ha0 zero_le_one; linarith

/-- A uniform lower bound for the envelope integrand. -/
lemma low_scalar (a p K R v : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hKr0 : 0 ≤ K - a / (1 - p * a / 2)) (hRr0 : 0 ≤ R - (1 - p) * (a / (1 - p * a / 2)))
    (hv0 : 0 ≤ v) (hv1 : v < 1) :
    -(2 + 8 * (R - (1 - p) * (a / (1 - p * a / 2)))) ≤ stepEnvIntegrand a p K R v := by
  have hab0 : 0 ≤ min a (K - a / (1 - p * a / 2)) := le_min ha0 hKr0
  have hab1 : min a (K - a / (1 - p * a / 2)) ≤ 1 := (min_le_left _ _).trans ha1
  obtain ⟨⟨q1, q2⟩, ⟨q3, q4⟩⟩ := fact_Q v _ _ hab0 hab1 hKr0 hv0 hv1
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := fact_h v _ hab0 hab1 hv0 hv1
  obtain ⟨e1, e2⟩ := fact_ab a p v hp0 hp1 ha0 ha1 hv0 hv1
  exact low_core _ _ _ _ _ _ _ _ q1 q2 q3 q4 h1 h2 h3 h4 hRr0 e1 e2

/-- A measurable function squeezed between a constant and a continuous function on `(0,1)`
is interval integrable. -/
lemma ii_of_bounds (f Δ : ℝ → ℝ) (C : ℝ) (hf : Measurable f) (hΔ : Continuous Δ)
    (hlo : ∀ v ∈ Set.Ioo (0 : ℝ) 1, -C ≤ f v) (hhi : ∀ v ∈ Set.Ioo (0 : ℝ) 1, f v ≤ Δ v) :
    IntervalIntegrable f MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have hg : MeasureTheory.IntegrableOn (fun v => |C| + |Δ v|) (Set.Ioo (0 : ℝ) 1) :=
    ((by fun_prop : Continuous (fun v => |C| + |Δ v|)).continuousOn.integrableOn_Icc
      (a := 0) (b := 1)).mono_set Set.Ioo_subset_Icc_self
  refine MeasureTheory.Integrable.mono' hg hf.aestronglyMeasurable ?_
  refine MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioo fun v hv => ?_
  have h1 := hlo v hv
  have h2 := hhi v hv
  rw [Real.norm_eq_abs, abs_le]
  have h3 := le_abs_self C
  have h4 := abs_nonneg C
  constructor
  · have := abs_nonneg (Δ v); linarith
  · have := le_abs_self (Δ v); linarith

end OfflineStochMatch.Attenuation.RedProof


open OfflineStochMatch.Attenuation OfflineStochMatch.Attenuation.RedProof

theorem solution {ι : Type} [DecidableEq ι] (D : Finset ι) (a p : ι → ℝ) (f : ι)
    (hf : f ∈ D)
    (hp : ∀ g ∈ D, 0 ≤ p g ∧ p g ≤ 1)
    (ha : ∀ g ∈ D, 0 ≤ a g ∧ a g ≤ Real.exp (-(p g / 2)))
    (hmax : ∀ g ∈ D, a g ≤ a f)
    (Kc Rc R c K Θ : ℝ) (hRc : 0 ≤ Rc) (hRcK : Rc ≤ Kc)
    (hR : R = ∑ g ∈ D, (1 - p g) * (a g / (1 - p g * a g / 2)) + Rc)
    (hc : c = if R ≤ 1 then 1 else 1 / R)
    (hK : K = ∑ g ∈ D, a g / (1 - p g * a g / 2) + Kc)
    (hΘ : Θ = c * R)
    (hbud : ∑ g ∈ D, p g * (a g / (1 - p g * a g / 2)) + (Kc - Rc) + (1 - c) * R ≤ 1)
    (hRlow : R ≤ 3 / 2)
    (hbig : 1 / 100000 < a f) :
    0 ≤ -(Real.exp (-Kc) * (∏ g ∈ D.erase f, (1 - a g))) *
          (1 - a f - Real.exp (-(a f / (1 - p f * a f / 2))))
      + p f * (∫ v in (0 : ℝ)..1, Real.exp (-(v * Kc)) * (∏ g ∈ D.erase f, (1 - v * a g)) *
          (a f / (1 - p f * a f / 2) * Real.exp (-(v * (a f / (1 - p f * a f / 2)))) - a f))
      - (∫ v in (0 : ℝ)..1, Real.exp (-(v * Kc)) *
          ((Kc - Rc) * (∏ g ∈ D.erase f, (1 - v * a g))
            + ∑ g ∈ D.erase f, p g * a g * ∏ h ∈ (D.erase f).erase g, (1 - v * a h)) *
          (1 - v * a f - Real.exp (-(v * (a f / (1 - p f * a f / 2))))))
      + ((a f / (1 - p f * a f / 2) - a f) *
            (∫ v in (0 : ℝ)..1, Real.exp (-(v * K)) * (1 + v * Θ))
          - (a f / (1 - p f * a f / 2) - a f * (1 - a f) / (1 - p f * a f / 2) ^ 2) *
            ((∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)) * (1 + v * Θ))
              - c * (1 - p f) * (∫ v in (0 : ℝ)..1, v * Real.exp (-(v * K)))))
      + (1 - c) * (1 - p f) * (a f / (1 - p f * a f / 2)) *
          (∫ v in (0 : ℝ)..1, Real.exp (-(v * K))) := by
  obtain ⟨hpf0, hpf1⟩ := hp f hf
  obtain ⟨haf0, haf1⟩ := ha f hf
  have haf1' : a f ≤ 1 := haf1.trans (Real.exp_le_one_iff.2 (by linarith))
  have hpos : 0 < a f := lt_trans (by norm_num) hbig
  have hkD : ∀ g ∈ D, 0 < 1 - p g * a g / 2 ∧ a g ≤ a g / (1 - p g * a g / 2) ∧
      0 ≤ a g / (1 - p g * a g / 2) := fun g hg =>
    kap_facts (a g) (p g) (ha g hg).1 ((ha g hg).2.trans (Real.exp_le_one_iff.2
      (by linarith [(hp g hg).1]))) (hp g hg).1 (hp g hg).2
  have hKR' : K - R = ∑ g ∈ D, p g * (a g / (1 - p g * a g / 2)) + (Kc - Rc) := by
    rw [hK, hR]
    have : ∑ g ∈ D, a g / (1 - p g * a g / 2) - ∑ g ∈ D, (1 - p g) * (a g / (1 - p g * a g / 2))
        = ∑ g ∈ D, p g * (a g / (1 - p g * a g / 2)) := by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun g _ => by ring
    linarith
  have hRr : (1 - p f) * (a f / (1 - p f * a f / 2)) ≤ R := by
    have := Finset.single_le_sum (f := fun g => (1 - p g) * (a g / (1 - p g * a g / 2)))
      (fun g hg => mul_nonneg (sub_nonneg.2 (hp g hg).2) (hkD g hg).2.2) hf
    rw [hR]; linarith
  have hKR : R + p f * (a f / (1 - p f * a f / 2)) ≤ K := by
    have := Finset.single_le_sum (f := fun g => p g * (a g / (1 - p g * a g / 2)))
      (fun g hg => mul_nonneg (hp g hg).1 (hkD g hg).2.2) hf
    linarith
  have hbud' : K - R + (1 - c) * R ≤ 1 := by rw [hKR']; linarith
  have child := side_lc_two_step_env (a f) (p f) K R c Θ hpf0 hpf1 hbig haf1 hRr hKR hc hΘ
    hbud' hRlow
  rw [← IbpProof.ibp_identity (D.erase f) a p (a f) (p f) (a f / (1 - p f * a f / 2)) Kc Rc]
  have hpw : ∀ v ∈ Set.Ioo (0 : ℝ) 1, stepEnvIntegrand (a f) (p f) K R v ≤
      Real.exp (-(v * Kc)) *
          ((∏ g ∈ D.erase f, (1 - v * a g)) *
              ((1 - p f) * (a f - a f / (1 - p f * a f / 2) *
                  Real.exp (-(v * (a f / (1 - p f * a f / 2)))))
                + Rc * (1 - v * a f - Real.exp (-(v * (a f / (1 - p f * a f / 2))))))
            + (∑ g ∈ D.erase f, (1 - p g) * a g * ∏ h ∈ (D.erase f).erase g, (1 - v * a h)) *
              (1 - v * a f - Real.exp (-(v * (a f / (1 - p f * a f / 2)))))) :=
    fun v hv => pointwise D a p f hf hp ha hmax Kc Rc R K hRc hRcK hR hK hpos v hv.1 hv.2
  have hcont : Continuous (fun v : ℝ => Real.exp (-(v * Kc)) *
          ((∏ g ∈ D.erase f, (1 - v * a g)) *
              ((1 - p f) * (a f - a f / (1 - p f * a f / 2) *
                  Real.exp (-(v * (a f / (1 - p f * a f / 2)))))
                + Rc * (1 - v * a f - Real.exp (-(v * (a f / (1 - p f * a f / 2))))))
            + (∑ g ∈ D.erase f, (1 - p g) * a g * ∏ h ∈ (D.erase f).erase g, (1 - v * a h)) *
              (1 - v * a f - Real.exp (-(v * (a f / (1 - p f * a f / 2))))))) := by
    fun_prop
  have hmeas : Measurable (fun v => stepEnvIntegrand (a f) (p f) K R v) := by
    unfold stepEnvIntegrand; fun_prop
  have hI1 := ii_of_bounds _ _ (2 + 8 * (R - (1 - p f) * (a f / (1 - p f * a f / 2)))) hmeas hcont
    (fun v hv => low_scalar (a f) (p f) K R v hpf0 hpf1 haf0 haf1'
      (by nlinarith [(hkD f hf).2.2]) (by linarith) hv.1.le hv.2) hpw
  have hmono := intervalIntegral.integral_mono_on_of_le_Ioo (μ := MeasureTheory.volume)
    zero_le_one hI1 (hcont.intervalIntegrable 0 1) hpw
  linarith

