-- Prove2me | solution 1 for SymNormLoad.lemma_2_10
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-01T23:54:12.991869+00:00
-- url     : https://prove2.me/submissions/33abf61d-933d-4a47-8844-8482f2ed61f4

import Mathlib
import Definitions.hex_ab.hex_48.Def_SymNormLoad_IsMonotoneSymmetricNorm
import Definitions.hex_1e.hex_44.Def_SymNormLoad_IsLoadTransform
import Definitions.hex_cb.hex_e1.Def_SymNormLoad_Phi__cbe170
import Theorems.hex_0a.hex_2b.Thm_SymNormLoad_lemma_2_2
import Theorems.hex_55.hex_b5.Thm_SymNormLoad_lemma_2_3
import Theorems.hex_1e.hex_b5.Thm_SymNormLoad_lemma_2_5

section
namespace SymNormLoad
namespace Dev.L210

open Set MeasureTheory

variable {M : ℕ} {Ψ : (Fin M → ℝ) → ℝ}

lemma phi_zero (hΨ : IsMonotoneSymmetricNorm Ψ) : phi Ψ 0 = 0 := by
  have h0 : flatVec M 0 = (0 : ℝ) • (0 : Fin M → ℝ) := by
    funext i; simp [flatVec]
  have := hΨ.smul 0 (0 : Fin M → ℝ)
  unfold phi
  rw [h0, this]; simp

lemma flatVec_nonneg (k : ℕ) : 0 ≤ flatVec M k := by
  intro i; unfold flatVec; split_ifs <;> simp

lemma phi_mono (hΨ : IsMonotoneSymmetricNorm Ψ) : Monotone (phi Ψ) := by
  intro a b hab
  apply hΨ.mono _ _ (flatVec_nonneg a)
  intro i
  unfold flatVec
  split_ifs with h1 h2 <;> first | (exfalso; omega) | simp

lemma phiBar_nat (n : ℕ) (hn : n ≤ M) : phiBar Ψ (n : ℝ) = phi Ψ n := by
  unfold phiBar
  have h1 : max 0 (min (n : ℝ) (M : ℝ)) = n := by
    rw [min_eq_left (by exact_mod_cast hn)]; exact max_eq_right (by positivity)
  simp only [h1, Nat.floor_natCast, sub_self, zero_mul, add_zero]

lemma phiBar_small (hΨ : IsMonotoneSymmetricNorm Ψ) (hM : 1 ≤ M) (s : ℝ) (h0 : 0 ≤ s)
    (h1 : s ≤ 1) : phiBar Ψ s = s * phi Ψ 1 := by
  rcases h1.lt_or_eq with h | h
  · unfold phiBar
    have hs : max 0 (min s (M : ℝ)) = s := by
      rw [min_eq_left (by have : (1 : ℝ) ≤ M := by exact_mod_cast hM
                          linarith)]
      exact max_eq_right h0
    have hf : ⌊s⌋₊ = 0 := Nat.floor_eq_zero.2 h
    simp only [hs, hf, phi_zero hΨ]; simp
  · subst h
    have := phiBar_nat (Ψ := Ψ) 1 hM
    simpa using this

lemma phiBar_nonneg (hΨ : IsMonotoneSymmetricNorm Ψ) (hM : 2 ≤ M) (s : ℝ) (h0 : 0 ≤ s)
    (h1 : s ≤ M) : 0 ≤ phiBar Ψ s := by
  obtain ⟨hmo, -⟩ := lemma_2_3 M hM Ψ hΨ
  have h00 : phiBar Ψ ((0 : ℕ) : ℝ) = 0 := by
    rw [phiBar_nat 0 (by omega), phi_zero hΨ]
  have := hmo ⟨le_refl (0 : ℝ), by positivity⟩ ⟨h0, h1⟩ h0
  simp only [Nat.cast_zero] at h00
  linarith

lemma bound_gen (hΨ : IsMonotoneSymmetricNorm Ψ) (hM : 2 ≤ M) (n : ℕ) (hn : n ≤ M) (s : ℝ)
    (hs0 : 0 < s) (hsM : s ≤ M) : (phi Ψ n : ℝ) ≤ phiBar Ψ s * (1 + n / s) := by
  obtain ⟨hmo, han⟩ := lemma_2_3 M hM Ψ hΨ
  have hnB : phiBar Ψ n = phi Ψ n := phiBar_nat n hn
  have hnn := phiBar_nonneg hΨ hM s hs0.le hsM
  have hnc : (n : ℝ) ≤ M := by exact_mod_cast hn
  rcases le_or_gt (n : ℝ) s with h | h
  · calc phi Ψ n = phiBar Ψ n := hnB.symm
      _ ≤ phiBar Ψ s := hmo ⟨by positivity, hnc⟩ ⟨hs0.le, hsM⟩ h
      _ ≤ _ := by
        have : 0 ≤ (n : ℝ) / s := by positivity
        nlinarith
  · have hnpos : (0 : ℝ) < n := hs0.trans h
    have h3 := han ⟨hs0, hsM⟩ ⟨hnpos, hnc⟩ h.le
    simp only at h3
    rw [div_le_div_iff₀ hnpos hs0] at h3
    rw [← hnB]
    have h4 : phiBar Ψ n ≤ phiBar Ψ s * (n / s) := by
      rw [mul_div_assoc', le_div_iff₀ hs0]; linarith
    have : phiBar Ψ s * (1 + n / s) = phiBar Ψ s + phiBar Ψ s * (n / s) := by ring
    linarith

lemma bound_small (hΨ : IsMonotoneSymmetricNorm Ψ) (hM : 2 ≤ M) (n : ℕ) (hn : n ≤ M) (s : ℝ)
    (hs0 : 0 < s) (hs1 : s ≤ 1) : (phi Ψ n : ℝ) ≤ phiBar Ψ s * (n / s) := by
  obtain ⟨hmo, han⟩ := lemma_2_3 M hM Ψ hΨ
  have hnB : phiBar Ψ n = phi Ψ n := phiBar_nat n hn
  have hnc : (n : ℝ) ≤ M := by exact_mod_cast hn
  have hps : phiBar Ψ s = s * phi Ψ 1 := phiBar_small hΨ (by omega) s hs0.le hs1
  rw [hps]
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp [phi_zero hΨ]
  · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast h
    have h1M : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
    have h3 := han ⟨by norm_num, h1M⟩ ⟨by linarith, hnc⟩ hn1
    simp only at h3
    have h11 : phiBar Ψ ((1 : ℕ) : ℝ) = phi Ψ 1 := phiBar_nat 1 (by omega)
    simp only [Nat.cast_one] at h11
    rw [h11, hnB, div_one, div_le_iff₀ (by linarith)] at h3
    have : s * phi Ψ 1 * (n / s) = phi Ψ 1 * n := by field_simp
    rw [this]; linarith

lemma ftc (f f' : ℝ → ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hd : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt f (f' t) (Ici 0) t)
    (hint : IntervalIntegrable f' volume 0 b) : ∫ t in (0 : ℝ)..b, f' t = f b - f 0 := by
  refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hb ?_ ?_ hint
  · intro t ht
    exact (hd t ht.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
  · intro t ht
    exact (hd t ht.1.le).mono (fun y hy => le_of_lt (lt_trans ht.1 hy))


lemma countAbove_anti (x : Fin M → ℝ) {t t' : ℝ} (htt : t ≤ t') :
    countAbove x t' ≤ countAbove x t := by
  unfold countAbove
  apply Finset.card_le_card
  intro i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  intro hi; linarith

lemma countAbove_le (x : Fin M → ℝ) (t : ℝ) : countAbove x t ≤ M := by
  unfold countAbove
  calc _ ≤ (Finset.univ : Finset (Fin M)).card := Finset.card_filter_le _ _
    _ = M := by simp

lemma countAbove_cast (x : Fin M → ℝ) (t : ℝ) :
    (countAbove x t : ℝ) = ∑ i, (if t < x i then (1 : ℝ) else 0) := by
  unfold countAbove
  rw [Finset.card_filter]; push_cast; rfl

end Dev.L210

open Dev.L210 in
theorem chk_lemma_2_10 (M : ℕ) (hM : 2 ≤ M) (Ψ : (Fin M → ℝ) → ℝ)
    (hΨ : IsMonotoneSymmetricNorm Ψ) (h : ℝ → ℝ) (hh : IsLoadTransform Ψ h)
    (x : Fin M → ℝ) (hx : 0 ≤ x) :
    Ψ x ≤ (1 / Real.log (3 / 2)) * (Real.log M + (Phi h x - M) / M) := by
  have hMr : (2 : ℝ) ≤ M := by exact_mod_cast hM
  have hMpos : (0 : ℝ) < M := by linarith
  have hc : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = Real.log (3 / 2) := ⟨_, rfl⟩
  rw [← hcdef] at hc
  obtain ⟨hsm, -, -, -⟩ := lemma_2_5 M hM Ψ hΨ h hh
  have hmo : MonotoneOn h (Set.Ici 0) := hsm.monotoneOn
  have h0 : h 0 = 0 := hh.1
  have hd := hh.2
  rw [← hcdef] at hd
  have hh0 : ∀ t : ℝ, 0 ≤ t → 0 ≤ h t := fun t ht => by
    have := hmo (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 ht) ht
    linarith
  have hcont : ∀ b : ℝ, ContinuousOn h (Set.Icc 0 b) := fun b t ht =>
    (hd t ht.1).continuousWithinAt.mono Set.Icc_subset_Ici_self
  obtain ⟨P, hP⟩ : ∃ P : ℝ → ℝ, ∀ t, P t = phiBar Ψ (M * Real.exp (-h t)) := ⟨_, fun _ => rfl⟩
  have hd' : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt h (c * P t) (Set.Ici 0) t := fun t ht => by
    rw [hP]; exact hd t ht
  have hs0 : ∀ t, 0 < (M : ℝ) * Real.exp (-h t) := fun t => by positivity
  have hsM : ∀ t : ℝ, 0 ≤ t → (M : ℝ) * Real.exp (-h t) ≤ M := fun t ht => by
    have : Real.exp (-h t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hh0 t ht])
    nlinarith
  have hPnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ P t := fun t ht => by
    rw [hP]; exact phiBar_nonneg hΨ hM _ (hs0 t).le (hsM t ht)
  have hsanti : ∀ t t' : ℝ, 0 ≤ t → t ≤ t' →
      (M : ℝ) * Real.exp (-h t') ≤ M * Real.exp (-h t) := by
    intro t t' ht htt
    have h1 := hmo (Set.mem_Ici.2 ht) (Set.mem_Ici.2 (ht.trans htt)) htt
    have : Real.exp (-h t') ≤ Real.exp (-h t) := Real.exp_le_exp.2 (by linarith)
    nlinarith
  obtain ⟨hmo3, han3⟩ := lemma_2_3 M hM Ψ hΨ
  have hPanti : ∀ t t' : ℝ, 0 ≤ t → t ≤ t' → P t' ≤ P t := fun t t' ht htt => by
    rw [hP, hP]
    exact hmo3 ⟨(hs0 t').le, hsM t' (ht.trans htt)⟩ ⟨(hs0 t).le, hsM t ht⟩
      (hsanti t t' ht htt)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ → ℝ, ∀ t, Q t = P t * Real.exp (h t) / M := ⟨_, fun _ => rfl⟩
  have hQ' : ∀ t, Q t = P t / ((M : ℝ) * Real.exp (-h t)) := by
    intro t; rw [hQ, Real.exp_neg]; field_simp
  have hQmono : ∀ t t' : ℝ, 0 ≤ t → t ≤ t' → Q t ≤ Q t' := fun t t' ht htt => by
    rw [hQ', hQ', hP, hP]
    exact han3 ⟨hs0 t', hsM t' (ht.trans htt)⟩ ⟨hs0 t, hsM t ht⟩ (hsanti t t' ht htt)
  have hQnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ Q t := fun t ht => by
    rw [hQ]; have := hPnn t ht; positivity
  have hu : ∀ b : ℝ, 0 ≤ b → ∀ t ∈ Set.uIcc (0 : ℝ) b, 0 ≤ t := fun b hb t ht => by
    rw [Set.uIcc_of_le hb] at ht; exact ht.1
  have hPint : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable P MeasureTheory.volume 0 b := fun b hb =>
    AntitoneOn.intervalIntegrable (fun t ht t' ht' htt => hPanti t t' (hu b hb t ht) htt)
  have hQint : ∀ b : ℝ, 0 ≤ b → IntervalIntegrable Q MeasureTheory.volume 0 b := fun b hb =>
    MonotoneOn.intervalIntegrable (fun t ht t' ht' htt => hQmono t t' (hu b hb t ht) htt)
  -- indicator of exp (h t) < M
  obtain ⟨ind, hind⟩ : ∃ ind : ℝ → ℝ, ∀ t, ind t = if Real.exp (h t) < M then 1 else 0 :=
    ⟨_, fun _ => rfl⟩
  have hind01 : ∀ t, 0 ≤ ind t ∧ ind t ≤ 1 := fun t => by
    rw [hind]; split_ifs <;> norm_num
  have hindanti : ∀ t t' : ℝ, 0 ≤ t → t ≤ t' → ind t' ≤ ind t := fun t t' ht htt => by
    have h1 := hmo (Set.mem_Ici.2 ht) (Set.mem_Ici.2 (ht.trans htt)) htt
    rw [hind, hind]
    split_ifs with h2 h3
    · exact le_rfl
    · exfalso; exact h3 (lt_of_le_of_lt (Real.exp_le_exp.2 h1) h2) |>.elim
    · norm_num
    · exact le_rfl
  have hPind : ∀ b : ℝ, 0 ≤ b →
      IntervalIntegrable (fun t => P t * ind t) MeasureTheory.volume 0 b := fun b hb =>
    AntitoneOn.intervalIntegrable (fun t ht t' ht' htt =>
      mul_le_mul (hPanti t t' (hu b hb t ht) htt) (hindanti t t' (hu b hb t ht) htt)
        (hind01 t').1 (hPnn t (hu b hb t ht)))
  -- pointwise key bound
  have hkey : ∀ t : ℝ, 0 ≤ t → ∀ n : ℕ, n ≤ M → (phi Ψ n : ℝ) ≤ P t * ind t + Q t * n := by
    intro t ht n hn
    have hs := hs0 t
    have hsm' := hsM t ht
    by_cases hlt : Real.exp (h t) < M
    · have := bound_gen hΨ hM n hn _ hs hsm'
      rw [hind, if_pos hlt, hQ', hP]
      have e : phiBar Ψ (M * Real.exp (-h t)) * (1 + n / (M * Real.exp (-h t))) =
          phiBar Ψ (M * Real.exp (-h t)) * 1 +
            phiBar Ψ (M * Real.exp (-h t)) / (M * Real.exp (-h t)) * n := by ring
      linarith
    · have hs1 : (M : ℝ) * Real.exp (-h t) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        linarith [not_lt.1 hlt]
      have := bound_small hΨ hM n hn _ hs hs1
      rw [hind, if_neg hlt, hQ', hP]
      have e : phiBar Ψ (M * Real.exp (-h t)) * (n / (M * Real.exp (-h t))) =
          phiBar Ψ (M * Real.exp (-h t)) * 0 +
            phiBar Ψ (M * Real.exp (-h t)) / (M * Real.exp (-h t)) * n := by ring
      linarith
  -- B
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = ∑ i, x i := ⟨_, rfl⟩
  have hB : 0 ≤ B := by rw [hBdef]; exact Finset.sum_nonneg (fun i _ => hx i)
  have hxB : ∀ i, x i ≤ B := fun i => by
    rw [hBdef]; exact Finset.single_le_sum (fun j _ => hx j) (Finset.mem_univ i)
  have hNzero : ∀ t : ℝ, B ≤ t → countAbove x t = 0 := by
    intro t ht
    unfold countAbove
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _; exact not_lt.2 ((hxB i).trans ht)
  have h22 := (lemma_2_2 M hM Ψ hΨ x hx).2
  have step1 : ∫ t in Set.Ioi (0 : ℝ), phi Ψ (countAbove x t) =
      ∫ t in (0 : ℝ)..B, phi Ψ (countAbove x t) := by
    rw [intervalIntegral.integral_of_le hB]
    refine MeasureTheory.setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Set.Ioc_subset_Ioi_self ?_
    intro t ht
    have : B ≤ t := by
      by_contra hcon
      exact ht.2 ⟨ht.1, not_le.1 hcon |>.le⟩
    rw [hNzero t this, phi_zero hΨ]
  -- integrability
  have I1 : IntervalIntegrable (fun t => phi Ψ (countAbove x t)) MeasureTheory.volume 0 B :=
    Antitone.intervalIntegrable (fun t t' htt => phi_mono hΨ (countAbove_anti x htt))
  have I3 : ∀ i, IntervalIntegrable (Set.indicator (Set.Iio (x i)) Q) MeasureTheory.volume 0 B := by
    intro i
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hB]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hB).1 (hQint B hB)).indicator
      measurableSet_Iio
  have Isum : IntervalIntegrable (fun t => ∑ i, Set.indicator (Set.Iio (x i)) Q t)
      MeasureTheory.volume 0 B := by
    have := IntervalIntegrable.sum Finset.univ (fun i _ => I3 i)
    simpa [Finset.sum_fn] using this
  -- main integral inequality
  have step2 : ∫ t in (0 : ℝ)..B, phi Ψ (countAbove x t) ≤
      (∫ t in (0 : ℝ)..B, P t * ind t) +
        ∑ i, ∫ t in (0 : ℝ)..B, Set.indicator (Set.Iio (x i)) Q t := by
    have e : (∫ t in (0 : ℝ)..B, P t * ind t) +
        ∑ i, ∫ t in (0 : ℝ)..B, Set.indicator (Set.Iio (x i)) Q t =
        ∫ t in (0 : ℝ)..B, (P t * ind t + ∑ i, Set.indicator (Set.Iio (x i)) Q t) := by
      rw [intervalIntegral.integral_add (hPind B hB) Isum,
        intervalIntegral.integral_finsetSum (fun i _ => I3 i)]
    rw [e]
    refine intervalIntegral.integral_mono_on hB I1 ((hPind B hB).add Isum) ?_
    intro t ht
    have := hkey t ht.1 (countAbove x t) (countAbove_le x t)
    refine this.trans (le_of_eq ?_)
    congr 1
    rw [countAbove_cast, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hti : t < x i
    · simp [Set.indicator_apply, hti]
    · simp [Set.indicator_apply, hti]
  -- (A)
  have hA : c * ∫ t in (0 : ℝ)..B, P t * ind t ≤ Real.log M := by
    have hF : ∀ b : ℝ, 0 ≤ b → ∫ t in (0 : ℝ)..b, c * P t = h b := fun b hb => by
      rw [ftc h (fun t => c * P t) b hb hd' ((hPint b hb).const_mul c), h0, sub_zero]
    have hmul : c * ∫ t in (0 : ℝ)..B, P t * ind t = ∫ t in (0 : ℝ)..B, c * (P t * ind t) := by
      rw [intervalIntegral.integral_const_mul]
    rw [hmul]
    by_cases hcase : Real.exp (h B) ≤ M
    · calc ∫ t in (0 : ℝ)..B, c * (P t * ind t) ≤ ∫ t in (0 : ℝ)..B, c * P t := by
            refine intervalIntegral.integral_mono_on hB ((hPind B hB).const_mul c)
              ((hPint B hB).const_mul c) ?_
            intro t ht
            exact mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_right (hPnn t ht.1) (hind01 t).2) hc.le
        _ = h B := hF B hB
        _ ≤ Real.log M := (Real.le_log_iff_exp_le hMpos).2 hcase
    · push Not at hcase
      have hlogB : Real.log M ≤ h B := (Real.log_le_iff_le_exp hMpos).2 hcase.le
      have hlog0 : 0 ≤ Real.log M := Real.log_nonneg (by linarith)
      obtain ⟨T, hT, hTeq⟩ := intermediate_value_Icc hB (hcont B)
        (show Real.log M ∈ Set.Icc (h 0) (h B) from ⟨by rw [h0]; exact hlog0, hlogB⟩)
      have hT0 : 0 ≤ T := hT.1
      have hTB : T ≤ B := hT.2
      have hsplit : ∫ t in (0 : ℝ)..B, c * (P t * ind t) =
          (∫ t in (0 : ℝ)..T, c * (P t * ind t)) + ∫ t in T..B, c * (P t * ind t) := by
        have hi : IntervalIntegrable (fun t => c * (P t * ind t)) MeasureTheory.volume 0 B :=
          (hPind B hB).const_mul c
        rw [intervalIntegral.integral_add_adjacent_intervals]
        · exact hi.mono_set (by
            rw [Set.uIcc_of_le hB, Set.uIcc_of_le hT0]; exact Set.Icc_subset_Icc le_rfl hTB)
        · exact hi.mono_set (by
            rw [Set.uIcc_of_le hB, Set.uIcc_of_le hTB]; exact Set.Icc_subset_Icc hT0 le_rfl)
      have hz : ∫ t in T..B, c * (P t * ind t) = 0 := by
        have : ∫ t in T..B, c * (P t * ind t) = ∫ t in T..B, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          intro t ht
          rw [Set.uIcc_of_le hTB] at ht
          have h1 := hmo (Set.mem_Ici.2 hT0) (Set.mem_Ici.2 (hT0.trans ht.1)) ht.1
          have h2 : (M : ℝ) ≤ Real.exp (h t) := by
            calc (M : ℝ) = Real.exp (h T) := by rw [hTeq, Real.exp_log hMpos]
              _ ≤ _ := Real.exp_le_exp.2 h1
          simp only [hind, if_neg (not_lt.2 h2)]; ring
        rw [this]; simp
      rw [hsplit, hz, add_zero]
      calc ∫ t in (0 : ℝ)..T, c * (P t * ind t) ≤ ∫ t in (0 : ℝ)..T, c * P t := by
            refine intervalIntegral.integral_mono_on hT0 ((hPind T hT0).const_mul c)
              ((hPint T hT0).const_mul c) ?_
            intro t ht
            exact mul_le_mul_of_nonneg_left
              (mul_le_of_le_one_right (hPnn t ht.1) (hind01 t).2) hc.le
        _ = h T := hF T hT0
        _ = _ := hTeq
  -- (B)
  have hBi : ∀ i, c * ∫ t in (0 : ℝ)..B, Set.indicator (Set.Iio (x i)) Q t ≤
      (Real.exp (h (x i)) - 1) / M := by
    intro i
    have hxi0 : 0 ≤ x i := hx i
    have hF : c * ∫ t in (0 : ℝ)..(x i), Q t = (Real.exp (h (x i)) - 1) / M := by
      rw [← intervalIntegral.integral_const_mul]
      rw [ftc (fun t => Real.exp (h t) / M) (fun t => c * Q t) (x i) hxi0 ?_
        ((hQint _ hxi0).const_mul c)]
      · simp [h0]
        ring
      · intro t ht
        have := ((hd' t ht).exp).div_const (M : ℝ)
        refine this.congr_deriv ?_
        rw [hQ]; ring
    have hi := I3 i
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := x i)
      (hi.mono_set (by
        rw [Set.uIcc_of_le hB, Set.uIcc_of_le hxi0]; exact Set.Icc_subset_Icc le_rfl (hxB i)))
      (hi.mono_set (by
        rw [Set.uIcc_of_le hB, Set.uIcc_of_le (hxB i)]; exact Set.Icc_subset_Icc hxi0 le_rfl))]
    have hz : ∫ t in (x i)..B, Set.indicator (Set.Iio (x i)) Q t = 0 := by
      have : ∫ t in (x i)..B, Set.indicator (Set.Iio (x i)) Q t = ∫ t in (x i)..B, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [Set.uIcc_of_le (hxB i)] at ht
        simp [Set.indicator_apply, not_lt.2 ht.1]
      rw [this]; simp
    rw [hz, add_zero, ← hF, mul_le_mul_iff_right₀ hc]
    refine intervalIntegral.integral_mono_on hxi0
      ((hi.mono_set (by
        rw [Set.uIcc_of_le hB, Set.uIcc_of_le hxi0]; exact Set.Icc_subset_Icc le_rfl (hxB i))))
      (hQint _ hxi0) ?_
    intro t ht
    simp only [Set.indicator_apply, Set.mem_Iio]
    split_ifs
    · exact le_rfl
    · exact hQnn t ht.1
  -- assemble
  have hPhi : (Phi h x - M) / M = ∑ i, (Real.exp (h (x i)) - 1) / M := by
    unfold Phi pen
    rw [← Finset.sum_div]
    congr 1
    rw [Finset.sum_sub_distrib]; simp
  rw [hPhi, one_div, ← div_eq_inv_mul, ← hcdef, le_div_iff₀ hc]
  calc Ψ x * c ≤ ((∫ t in (0 : ℝ)..B, P t * ind t) +
        ∑ i, ∫ t in (0 : ℝ)..B, Set.indicator (Set.Iio (x i)) Q t) * c := by
        refine mul_le_mul_of_nonneg_right (h22.trans (step1 ▸ step2)) hc.le
    _ = c * (∫ t in (0 : ℝ)..B, P t * ind t) +
        ∑ i, c * ∫ t in (0 : ℝ)..B, Set.indicator (Set.Iio (x i)) Q t := by
        rw [add_mul, Finset.sum_mul]; congr 1
        · ring
        · apply Finset.sum_congr rfl; intro i _; ring
    _ ≤ _ := add_le_add hA (Finset.sum_le_sum (fun i _ => hBi i))

end SymNormLoad
end

theorem solution : type_of% @SymNormLoad.chk_lemma_2_10 := @SymNormLoad.chk_lemma_2_10
