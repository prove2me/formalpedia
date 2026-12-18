-- Prove2me | solution 1 for AnonPricingLarge.appendix_sequential_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:46:25.791527+00:00
-- url     : https://prove2.me/submissions/946c4f2e-d5c6-48ec-bb49-ebaae07d6cad

import Theorems.hex_f0.hex_6d.Thm_AnonPricingLarge_triangular_positive_parameters
import Definitions.hex_7d.hex_47.Def_AnonPricingLarge_SPP

open MeasureTheory Set Filter AnonPricingLarge
open scoped ENNReal
noncomputable section

private lemma winners_lower {n : ℕ} (S : Finset (Fin n)) (k : ℕ) :
    min k S.card ≤ (S.filter fun i => (S.filter fun j => j < i).card < k).card := by
  classical
  let W := S.filter fun i => (S.filter fun j => j < i).card < k
  change _ ≤ W.card
  by_cases hall : S ⊆ W
  · exact le_trans (min_le_right _ _) (Finset.card_le_card hall)
  have hn : (S \ W).Nonempty := Finset.sdiff_nonempty.mpr hall
  let i := (S \ W).min' hn
  have hi := Finset.mem_sdiff.mp (Finset.min'_mem _ hn)
  have hc : k ≤ (S.filter fun j => j < i).card := by
    by_contra! h
    exact hi.2 (Finset.mem_filter.mpr ⟨hi.1,h⟩)
  apply le_trans (min_le_left _ _) (hc.trans (Finset.card_le_card ?_))
  intro j hj
  obtain ⟨hj,hji⟩ := Finset.mem_filter.mp hj
  by_contra hw
  exact hji.not_ge (Finset.min'_le _ _ (Finset.mem_sdiff.mpr ⟨hj,hw⟩))

private def offers {n : ℕ} (H : Finset (Fin n)) (a b : ℝ) (i : Fin n) := if i ∈ H then a else b
private abbrev wins {n : ℕ} (P v : Fin n → ℝ) (k : ℕ) (i : Fin n) :=
  P i ≤ v i ∧ (Finset.univ.filter (fun j => (P i < P j ∨ P j = P i ∧ j < i) ∧ P j ≤ v j)).card < k

private lemma tier_lower {n k : ℕ} (hk : 1 ≤ k) (v : Fin n → ℝ) (H : Finset (Fin n)) (a b : ℝ) (hab : b < a) :
    let P := offers H a b
    let A := H.filter fun i => a ≤ v i
    let B := Hᶜ.filter fun i => b ≤ v i
    let rev := ∑ i, if wins P v k i then ENNReal.ofReal (P i) else 0
    (A.Nonempty → ENNReal.ofReal a ≤ rev) ∧ (A = ∅ → k ≤ B.card → ENNReal.ofReal b * k ≤ rev) := by
  classical
  dsimp only
  let P := offers H a b
  let A := H.filter fun i => a ≤ v i
  let B := Hᶜ.filter fun i => b ≤ v i
  constructor
  · intro h
    let i := A.min' h
    have hi : i ∈ H ∧ a ≤ v i := Finset.mem_filter.mp (A.min'_mem h)
    have hw : wins P v k i := by
      refine ⟨by simpa [P,offers,hi.1] using hi.2, ?_⟩
      have he : (Finset.univ.filter fun j => (P i < P j ∨ P j = P i ∧ j < i) ∧ P j ≤ v j) = ∅ := by
        apply Finset.filter_eq_empty_iff.mpr
        intro j _ hj
        by_cases hH : j ∈ H
        · have hj' : j ∈ A := Finset.mem_filter.mpr ⟨hH,by simpa [P,offers,hH] using hj.2⟩
          have hji : i ≤ j := A.min'_le j hj'
          simpa [P,offers,hH,hi.1,not_lt.mpr hji] using hj.1
        · simpa [P,offers,hH,hi.1,not_lt_of_ge hab.le,ne_of_lt hab] using hj.1
      rw [he]; simpa using (show 0 < k by omega)
    apply le_trans _ (Finset.single_le_sum (f:=fun i => if wins P v k i then ENNReal.ofReal (P i) else 0) (fun _ _ => zero_le) (Finset.mem_univ i))
    rw [if_pos hw]; simp [P,offers,hi.1]
  · intro hempty hcount
    let W := B.filter fun i => (B.filter fun j => j < i).card < k
    have hW : k ≤ W.card := by
      have hh := winners_lower B k
      rwa [min_eq_left (show k ≤ B.card from hcount)] at hh
    have hw (i : Fin n) (hi : i ∈ W) : wins P v k i ∧ P i = b := by
      obtain ⟨hiB, hlt⟩ := Finset.mem_filter.mp hi
      obtain ⟨hiH,hb⟩ := Finset.mem_filter.mp hiB
      have hiP : P i = b := if_neg (Finset.mem_compl.mp hiH)
      refine ⟨⟨hiP ▸ hb, ?_⟩,hiP⟩
      apply lt_of_le_of_lt (Finset.card_le_card ?_) hlt
      intro j hj
      obtain ⟨hprec,haccept⟩ := (Finset.mem_filter.mp hj).2
      by_cases hH : j ∈ H
      · have hjA : j ∈ A := Finset.mem_filter.mpr ⟨hH,by simpa [P,offers,hH] using haccept⟩
        rw [show A = ∅ from hempty] at hjA
        exact (Finset.notMem_empty _ hjA).elim
      · have hjP : P j = b := if_neg hH
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hH,hjP ▸ haccept⟩,
          by simpa [hiP,hjP] using hprec⟩
    calc
      _ ≤ ENNReal.ofReal b * W.card := by gcongr
      _ = ∑ _ ∈ W, ENNReal.ofReal b := by simp [mul_comm]
      _ = ∑ i ∈ W, if wins P v k i then ENNReal.ofReal (P i) else 0 := by
        apply Finset.sum_congr rfl; intro i hi; rw [if_pos (hw i hi).1,(hw i hi).2]
      _ ≤ _ := Finset.sum_le_univ_sum_of_nonneg fun _ => zero_le

private lemma prod_factor {n : ℕ} (F : Fin n → ProbabilityMeasure ℝ) (H : Finset (Fin n)) (p c : ℝ) :
    let f := fun v : Fin n → ℝ => c^(H.filter (fun i => p ≤ v i)).card
    Integrable f (profileLaw F) ∧
    (∫ v, f v ∂profileLaw F) = ∏ i ∈ H, (1-(1-c)*(F i : Measure ℝ).real (Ici p)) := by
  classical
  let g (i : Fin n) (z : ℝ) := if i ∈ H then (if p ≤ z then c else 1) else 1
  have hg (i) : Integrable (g i) (F i : Measure ℝ) := by
    by_cases hi : i ∈ H
    · have he : g i = (Ici p).piecewise (fun _ => c) (fun _ => (1:ℝ)) := by
        ext z; by_cases hz : p ≤ z <;> simp [g,hi,Set.piecewise, hz]
      rw [he]
      exact (Integrable.piecewise measurableSet_Ici (integrable_const (μ:=(F i : Measure ℝ)) c).integrableOn (integrable_const (1:ℝ)).integrableOn)
    · simpa [g,hi] using (integrable_const (μ:=(F i : Measure ℝ)) (1:ℝ))
  have hrepr (v : Fin n → ℝ) : c^(H.filter (fun i => p ≤ v i)).card = ∏ i, g i (v i) := by
    simp only [g,Finset.prod_ite_mem,← Finset.prod_filter,Finset.prod_const,Finset.univ_inter]
  dsimp only
  simp_rw [hrepr]
  refine ⟨Integrable.fintype_prod hg, ?_⟩
  rw [profileLaw,integral_fintype_prod_eq_prod]
  have hterm (i : Fin n) : (∫ z, g i z ∂(F i : Measure ℝ)) =
      if i ∈ H then 1-(1-c)*(F i : Measure ℝ).real (Ici p) else 1 := by
    split_ifs with hi
    · have he (z : ℝ) : g i z = 1 + (Ici p).indicator (fun _ => c-1) z := by
        by_cases hz : p ≤ z <;> simp [g,hi,Set.indicator, hz]
      simp_rw [he]
      rw [integral_add (integrable_const _) ((integrable_const _).indicator measurableSet_Ici),
        integral_indicator_const _ measurableSet_Ici]
      simp [smul_eq_mul]; ring
    · simp [g,hi]
  simp_rw [hterm]
  simp [Finset.prod_ite_mem]

private lemma two_tier_bound {n k : ℕ} (hk : 1 ≤ k) (F : Fin n → ProbabilityMeasure ℝ)
    (H : Finset (Fin n)) (a b : ℝ) (hb : 0 ≤ b) (hab : b < a) :
    let U := ∏ i ∈ H, (1-(F i : Measure ℝ).real (Ici a))
    let V := ∏ i ∈ Hᶜ, (1-(1/2:ℝ)*(F i : Measure ℝ).real (Ici b))
    ENNReal.ofReal (a*(1-U)+b*k*(U-2^k*V)) ≤ SPP k F := by
  classical
  dsimp only
  haveI : IsProbabilityMeasure (profileLaw F) := by unfold profileLaw; infer_instance
  let P := offers H a b
  let X := fun v : Fin n → ℝ => (0:ℝ)^(H.filter fun i => a ≤ v i).card
  let Y := fun v : Fin n → ℝ => (1/2:ℝ)^(Hᶜ.filter fun i => b ≤ v i).card
  let g := fun v => a*(1-X v) + b*k*(X v-2^k*Y v)
  obtain ⟨hX,IX⟩ := prod_factor F H a 0
  obtain ⟨hY,IY⟩ := prod_factor F Hᶜ b (1/2)
  change Integrable X _ at hX
  change Integrable Y _ at hY
  change ∫ v, X v ∂profileLaw F = _ at IX
  change ∫ v, Y v ∂profileLaw F = _ at IY
  norm_num only [sub_zero,one_sub_div] at IX IY
  have hI1 := ((integrable_const (μ:=profileLaw F) (1:ℝ)).sub hX).const_mul a
  have hI2 := (hX.sub (hY.const_mul (2^k))).const_mul (b*k)
  have hI : Integrable g (profileLaw F) := hI1.add hI2
  have ig : (∫ v, g v ∂profileLaw F) = _ := integral_add hI1 hI2
  simp only [integral_const_mul,integral_sub (integrable_const _) hX,integral_sub hX (hY.const_mul _),
    integral_const,probReal_univ,one_smul,IX,IY] at ig
  simp only [one_mul] at ig
  rw [← ig]
  apply le_trans _ (le_iSup_of_le P (le_iSup_of_le (show ∀ i, 0 ≤ P i by intro i; dsimp [P,offers]; split <;> linarith) le_rfl) : sppRevenue k F P ≤ SPP k F)
  calc
    _ ≤ ENNReal.ofReal (∫ v, max (g v) 0 ∂profileLaw F) :=
      ENNReal.ofReal_le_ofReal (integral_mono hI hI.pos_part (fun _ => le_max_left _ _))
    _ = ∫⁻ v, ENNReal.ofReal (g v) ∂profileLaw F := by
      rw [ofReal_integral_eq_lintegral_ofReal hI.pos_part (Eventually.of_forall fun _ => le_max_right _ _)]
      simp
    _ ≤ _ := by
      apply lintegral_mono
      intro v
      have hrev := tier_lower hk v H a b hab
      let A := H.filter fun i => a ≤ v i
      let B := Hᶜ.filter fun i => b ≤ v i
      have hY0 : 0 ≤ Y v := by dsimp [Y]; positivity
      rcases A.eq_empty_or_nonempty with h | h
      · have hx : X v = 1 := by change (0:ℝ)^A.card = 1; simp [h]
        by_cases hB : k ≤ B.card
        · apply le_trans _ (hrev.2 h hB)
          rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul hb]
          apply ENNReal.ofReal_le_ofReal
          dsimp only [g]; rw [hx]; nlinarith [mul_nonneg (mul_nonneg hb (Nat.cast_nonneg k)) (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^k) hY0)]
        · have hY1 : 1 ≤ 2^k*Y v := by
            change 1 ≤ (2:ℝ)^k*(1/2)^B.card
            rw [one_div_pow, mul_one_div,le_div_iff₀ (by positivity)]
            simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_of_lt (lt_of_not_ge hB))
          have hg0 : g v ≤ 0 := by dsimp only [g]; rw [hx]; nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hb (Nat.cast_nonneg k)) (sub_nonpos.mpr hY1)]
          exact (ENNReal.ofReal_eq_zero.mpr hg0).le.trans zero_le
      · have hx : X v = 0 := by change (0:ℝ)^A.card = 0; exact zero_pow (Finset.card_pos.mpr h).ne'
        apply le_trans _ (hrev.1 h)
        apply ENNReal.ofReal_le_ofReal
        dsimp only [g]; rw [hx]; nlinarith [mul_nonneg (mul_nonneg hb (Nat.cast_nonneg k)) (mul_nonneg (by positivity : 0 ≤ (2:ℝ)^k) hY0)]

private lemma thin_pow_bound (n : ℕ) {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) :
    1-(n:ℝ)*x ≤ (1-x)^n ∧ (1-x)^n ≤ 1/(1+(n:ℝ)*x) := by
  constructor
  · simpa [sub_eq_add_neg] using one_add_mul_le_pow (by linarith : -2 ≤ -x) n
  apply (le_div_iff₀ (by positivity)).2
  apply le_trans (mul_le_mul_of_nonneg_left (one_add_mul_le_pow (by linarith : -2 ≤ x) n) (pow_nonneg (by linarith) n))
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith [sq_nonneg x])

private lemma tail_at_cap (r q : ℝ) (hr : 0 < r) (hq : 0 < q) (hq1 : q < 1) :
    (triLaw r q).real (Ici (r/q)) = q := by
  have ht := (triangular_positive_parameters r q hr hq hq1).2.2.1 (r/q) (by positivity)
  have hden : 0 < r/(1-q)+r/q := add_pos (div_pos hr (sub_pos.mpr hq1)) (div_pos hr hq)
  have he : r/(1-q)/(r/(1-q)+r/q) = q := by
    apply (div_eq_iff hden.ne').2
    field_simp [hq.ne',ne_of_gt (sub_pos.mpr hq1)]; ring
  simp [Measure.real,ht,he,hq.le]

theorem solution (k m : ℕ) (hk : 1 ≤ k) (hm : 2 ≤ m)
    (F : Fin (m + m^10) → ProbabilityMeasure ℝ)
    (hF : ∀ i, (F i : Measure ℝ) = if (i:ℕ) < m then triLaw (1/(m:ℝ)) (1/(m:ℝ)^2)
        else triLaw (1/((m:ℝ)*k)) (1/(m:ℝ))) :
    ENNReal.ofReal (2-(2+2*(2:ℝ)^k)/m) ≤ SPP k F := by
  classical
  have hm' : (1:ℝ) < m := by exact_mod_cast (show 1 < m by omega)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  let H := Finset.univ.filter (fun i : Fin (m+m^10) => (i:ℕ) < m)
  have hcard : H.card = m := by
    suffices (∑ i : Fin (m+m^10), if (i:ℕ) < m then 1 else 0 : ℕ) = m by simpa [H,Finset.sum_boole] using this
    rw [Fin.sum_univ_add]; simp
  have hcomp : Hᶜ.card = m^10 := by simp [Finset.card_compl,hcard]
  have hH (i : Fin (m+m^10)) (hi : i ∈ H) : (F i : Measure ℝ).real (Ici (m:ℝ)) = 1/(m:ℝ)^2 := by
    rw [hF,if_pos (Finset.mem_filter.mp hi).2]
    have he : (1/(m:ℝ))/(1/(m:ℝ)^2) = m := by field_simp
    have ht := tail_at_cap (1/(m:ℝ)) (1/(m:ℝ)^2) (by positivity) (by positivity)
      ((div_lt_one (by positivity)).2 (by nlinarith [sq_nonneg ((m:ℝ)-1)]))
    rw [he] at ht
    exact ht
  have hL (i : Fin (m+m^10)) (hi : i ∈ Hᶜ) : (F i : Measure ℝ).real (Ici (1/(k:ℝ))) = 1/(m:ℝ) := by
    have hiN : ¬ (i:ℕ) < m := by simpa [H] using Finset.mem_compl.mp hi
    rw [hF,if_neg hiN]
    have he : (1/((m:ℝ)*k))/(1/m) = 1/k := by field_simp
    simpa only [he] using tail_at_cap (1/((m:ℝ)*k)) (1/m) (by positivity) (by positivity) ((div_lt_one (by positivity)).2 hm')
  let u := (1-1/(m:ℝ)^2)^m
  let w := (1-1/(2*(m:ℝ)))^(m^10)
  have hU : (∏ i ∈ H, (1-(F i : Measure ℝ).real (Ici (m:ℝ)))) = u := by
    change _ = (1-1/(m:ℝ)^2)^m
    calc
      _ = ∏ _ ∈ H, (1-1/(m:ℝ)^2) := Finset.prod_congr rfl (fun i hi => by rw [hH i hi])
      _ = _ := by rw [Finset.prod_const,hcard]
  have hV : (∏ i ∈ Hᶜ, (1-(1/2:ℝ)*(F i : Measure ℝ).real (Ici (1/(k:ℝ))))) = w := by
    change _ = (1-1/(2*(m:ℝ)))^(m^10)
    calc
      _ = ∏ _ ∈ Hᶜ, (1-1/(2*(m:ℝ))) := Finset.prod_congr rfl (fun i hi => by rw [hL i hi]; ring)
      _ = _ := by rw [Finset.prod_const,hcomp]
  have hab : 1/(k:ℝ) < m := (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hk').trans_lt (by simpa using hm')
  have Hbound := two_tier_bound hk F H (m:ℝ) (1/k) (by positivity) hab
  dsimp only at Hbound
  rw [hU,hV,one_div_mul_cancel (by positivity : (k:ℝ) ≠ 0),one_mul] at Hbound
  apply le_trans (ENNReal.ofReal_le_ofReal ?_) Hbound
  obtain ⟨hu,hu'⟩ := thin_pow_bound m (by positivity : 0 ≤ 1/(m:ℝ)^2)
    ((div_le_one (by positivity)).2 (by nlinarith [sq_nonneg ((m:ℝ)-1)]))
  have hu1 : 1-1/(m:ℝ) ≤ u := by
    convert hu using 1; field_simp
  have hu2 : (m:ℝ)*(1-u) ≥ 1-1/(m:ℝ) := by
    have hh : (m:ℝ)*(1/(m:ℝ)^2) = 1/m := by field_simp
    rw [hh] at hu'
    have haux : 1/(1+1/(m:ℝ)) = m/(m+1:ℝ) := by field_simp
    change u ≤ _ at hu'
    rw [haux] at hu'
    have hmul := (le_div_iff₀ (by positivity)).mp hu'
    have hmul' := mul_le_mul_of_nonneg_right hmul (by positivity : 0 ≤ (m:ℝ))
    have h := mul_nonneg (sub_nonneg.mpr hu') (show 0 ≤ (m:ℝ) by positivity)
    calc
      1-1/(m:ℝ) ≤ (m:ℝ)*(1-m/(m+1:ℝ)) := by field_simp; nlinarith
      _ ≤ _ := by nlinarith
  have hw' := (thin_pow_bound (m^10) (by positivity : 0 ≤ 1/(2*(m:ℝ))) ((div_le_one (by positivity)).2 (by linarith))).2
  have hw : w ≤ 2/(m:ℝ) := by
    apply hw'.trans
    push_cast
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    have hs : (m:ℝ)^2 ≤ (m:ℝ)^10 := pow_le_pow_right₀ hm'.le (by omega)
    field_simp
    nlinarith
  have hpow := mul_le_mul_of_nonneg_left hw (by positivity : 0 ≤ (2:ℝ)^k)
  simp only [div_eq_mul_inv] at hu1 hu2 hpow ⊢
  linarith only [hu1,hu2,hpow]
