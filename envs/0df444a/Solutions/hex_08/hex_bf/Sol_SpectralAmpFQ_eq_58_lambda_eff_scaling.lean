-- Prove2me | solution 1 for SpectralAmpFQ.eq_58_lambda_eff_scaling
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-14T06:39:25.031095+00:00
-- url     : https://prove2.me/submissions/ce465c69-4df8-4538-8539-be519e39ec9c

import Mathlib
import Definitions.hex_78.hex_84.Def_SpectralAmpFQ_Norms

set_option autoImplicit false

open Finset SpectralAmpFQ
open Classical

noncomputable section

private abbrev cube (r : ℕ) := SpectralAmpFQ.box (r : ℤ)

private theorem mem_cube {r : ℕ} {ν : Mom} :
    ν ∈ cube r ↔ ∀ i, -(r : ℤ) ≤ ν i ∧ ν i ≤ (r : ℤ) := by
  simp [SpectralAmpFQ.box, Fintype.mem_piFinset]

private theorem cube_le {r s : ℕ} (h : r ≤ s) : cube r ⊆ cube s := by
  intro ν hν
  have h' : (r : ℤ) ≤ (s : ℤ) := by exact_mod_cast h
  exact mem_cube.mpr fun i => ⟨(neg_le_neg h').trans (mem_cube.mp hν i).1,
    (mem_cube.mp hν i).2.trans h'⟩

private theorem cube_card (r : ℕ) : (cube r).card = (2*r+1)^3 := by
  simp [SpectralAmpFQ.box, Int.card_Icc]
  have h : 0 ≤ (↑r + 1 + ↑r : ℤ) := by positivity
  have he : (↑r + 1 + ↑r : ℤ).toNat = 2*r+1 := by omega
  rw [he]

private theorem sqnorm_lb {r : ℕ} {ν : Mom} (h : ν ∉ cube r) :
    ((r : ℝ) + 1)^2 ≤ sqNorm ν := by
  rw [mem_cube] at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  have hh : ν i ≤ -(r : ℤ) - 1 ∨ (r : ℤ) + 1 ≤ ν i := by omega
  have hv : (ν i : ℝ) ≤ -(r : ℝ) - 1 ∨ (r : ℝ) + 1 ≤ (ν i : ℝ) := by exact_mod_cast hh
  refine le_trans ?_ (single_le_sum (fun j _ => sq_nonneg (ν j : ℝ)) (mem_univ i))
  rcases hv with hv | hv
  · nlinarith [mul_nonneg (show 0 ≤ -(ν i : ℝ) - ((r : ℝ) + 1) by linarith)
      (show 0 ≤ -(ν i : ℝ) + ((r : ℝ) + 1) by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ (ν i : ℝ) - ((r : ℝ) + 1) by linarith)
      (show 0 ≤ (ν i : ℝ) + ((r : ℝ) + 1) by linarith)]

private theorem norm_sum (r : ℕ) : ∑ ν ∈ (cube r).erase 0, 1 / sqNorm ν ≤ 26 * (r : ℝ) := by
  induction r with
  | zero =>
    have h : cube 0 = {0} := by
      ext ν
      simp only [mem_cube, Nat.cast_zero, neg_zero, mem_singleton]
      exact ⟨fun hν => funext fun i => le_antisymm (hν i).2 (hν i).1,
        fun hν i => by simp [hν]⟩
    simp [h]
  | succ r ih =>
    have h0 : (0 : Mom) ∈ cube r := mem_cube.mpr fun _ => by simp
    have hsub : cube r ⊆ cube (r + 1) := cube_le (Nat.le_succ r)
    let shell := cube (r + 1) \ cube r
    have hsplit : (cube (r + 1)).erase 0 = shell ∪ (cube r).erase 0 := by
      ext ν
      simp only [shell, mem_erase, mem_union, mem_sdiff]
      constructor
      · rintro ⟨hν, hν'⟩
        by_cases h : ν ∈ cube r
        · exact Or.inr ⟨hν,h⟩
        · exact Or.inl ⟨hν',h⟩
      · rintro (⟨ha,hb⟩ | ⟨ha,hb⟩)
        · exact ⟨fun hh => hb (hh.symm ▸ h0), ha⟩
        · exact ⟨ha, hsub hb⟩
    have hd : Disjoint shell ((cube r).erase 0) :=
      Finset.disjoint_left.mpr fun ν hν hν' => (mem_sdiff.mp hν).2 (mem_erase.mp hν').2
    have hcard : (shell.card : ℝ) ≤ 26 * ((r : ℝ) + 1)^2 := by
      have he : shell.card + (cube r).card = (cube (r+1)).card :=
        by rw [show shell.card = _ from card_sdiff_of_subset hsub,
          Nat.sub_add_cancel (card_le_card hsub)]
      have he' : (shell.card : ℝ) + (2*(r : ℝ)+1)^3 = (2*((r : ℝ)+1)+1)^3 := by
        rw [cube_card, cube_card] at he
        exact_mod_cast he
      nlinarith
    have hr : 0 < ((r : ℝ) + 1)^2 := by positivity
    rw [hsplit, sum_union hd]
    have hs : ∑ ν ∈ shell, 1 / sqNorm ν ≤ 26 := by
      calc
        _ ≤ ∑ _ν ∈ shell, 1 / ((r : ℝ)+1)^2 :=
          sum_le_sum fun ν hν => one_div_le_one_div_of_le hr (sqnorm_lb (mem_sdiff.mp hν).2)
        _ = (shell.card : ℝ) / ((r : ℝ)+1)^2 := by simp [div_eq_mul_inv]
        _ ≤ _ := (div_le_iff₀ hr).mpr hcard
    push_cast
    linarith

private theorem cout_bound (n : ℕ) (hn : 1 ≤ n) (Ω : ℝ) (hΩ : 0 < Ω) :
    0 ≤ lamOut n Ω ∧ lamOut n Ω ≤ 26 * invSpacing n Ω := by
  have hc : 0 < cbrtVol Ω := Real.rpow_pos_of_pos hΩ _
  have hc3 : cbrtVol Ω ^ 3 = Ω := by
    rw [cbrtVol, ← Real.rpow_mul_natCast hΩ.le]
    norm_num
  have hf (ν : Mom) (hν : ν ∈ gridG0 n) :
      Cnu Ω ν = (2 * Real.pi * cbrtVol Ω)⁻¹ * (1 / sqNorm ν) := by
    have hne := (mem_erase.mp hν).1
    have hs : 0 < sqNorm ν := by
      obtain ⟨i, hi⟩ : ∃ i : Fin 3, ν i ≠ 0 := by
        by_contra! hh
        exact hne (funext hh)
      exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i, mem_univ _, sq_pos_of_ne_zero (by exact_mod_cast hi)⟩
    have hk : kSq Ω ν = (2 * Real.pi / cbrtVol Ω)^2 * sqNorm ν := by
      rw [kSq, sqNorm, mul_sum]
      exact sum_congr rfl fun _ _ => by unfold kvec; ring
    rw [Cnu, hk]
    field_simp [hc.ne', hΩ.ne', hs.ne', Real.pi_ne_zero]
    rw [hc3]
  have hgrid : gridG0 n = (cube (n-1)).erase 0 := by
    unfold gridG0 cube
    rw [Nat.cast_sub hn, Nat.cast_one]
  have hn' : ((n-1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
  have hpi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hcoeff : (2 * Real.pi * cbrtVol Ω)⁻¹ ≤ (cbrtVol Ω)⁻¹ :=
    by simpa only [one_div] using
      (one_div_le_one_div_of_le hc (by simpa using mul_le_mul_of_nonneg_right hpi hc.le))
  unfold lamOut
  rw [sum_congr rfl hf, ← mul_sum, hgrid]
  have hsum : 0 ≤ ∑ ν ∈ (cube (n-1)).erase 0, 1 / sqNorm ν :=
    sum_nonneg fun _ _ => by unfold sqNorm; positivity
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (cbrtVol Ω)⁻¹ * (26 * ((n-1 : ℕ) : ℝ)) :=
      mul_le_mul hcoeff (norm_sum (n-1)) hsum (inv_nonneg.mpr hc.le)
    _ ≤ (cbrtVol Ω)⁻¹ * (26 * n) := by gcongr
    _ = _ := by unfold invSpacing; ring

private theorem lamTjw_bound (np : ℕ) (Ω : ℝ) (hΩ : 0 < Ω) :
    0 ≤ lamTjw np Ω ∧ lamTjw np Ω ≤ 2 * Real.pi * invSpacing (npGrid np) Ω := by
  have hc : 0 < cbrtVol Ω := Real.rpow_pos_of_pos hΩ _
  have hgeom : ∑ x ∈ range (np-1), (2 : ℝ)^x = (2 : ℝ)^(np-1) - 1 := by
    simpa only [show (2 : ℝ) - 1 = 1 by norm_num, mul_one] using geom_sum_mul (2 : ℝ) (np-1)
  have hcast : (npGrid np : ℝ) = (2 : ℝ)^np - 1 := by
    unfold npGrid
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  have hpow : (2 : ℝ)^(np-1) ≤ (2 : ℝ)^np :=
    pow_le_pow_right₀ (by norm_num) (Nat.sub_le np 1)
  have hs : Real.sqrt 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
  constructor
  · unfold lamTjw
    exact sum_nonneg fun _ _ => by positivity
  · unfold lamTjw invSpacing
    rw [← mul_sum, hgeom, hcast]
    calc
      _ ≤ (2 * Real.pi / cbrtVol Ω) * ((2 : ℝ)^np - 1) := by
        gcongr
        exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))
      _ = _ := by ring

set_option maxHeartbeats 500000 in
theorem solution (cZ cβ cE Δ₀ : ℝ) (hcZ : 0 ≤ cZ) (hcβ : 0 ≤ cβ) (hcE : 0 ≤ cE)
    (hΔ₀ : 0 < Δ₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ (η np L : ℕ) (Ω : ℝ) (ζ : Fin L → ℝ) (R : Fin L → Fin 3 → ℝ) (E₀ : ℝ),
      1 ≤ η → 1 ≤ np → 0 < Ω → (∀ ℓ, 0 ≤ ζ ℓ) → ∑ ℓ, ζ ℓ ≤ cZ * η →
      betaNuc (npGrid np) Ω ζ R ≤ cβ * η * invSpacing (npGrid np) Ω →
      spacing (npGrid np) Ω ≤ Δ₀ →
      AboveGround (Ham η (npGrid np) Ω ζ R) E₀ → E₀ ≤ cE * η →
      lamEff (lamSOS η np Ω (∑ ℓ, ζ ℓ)) (E₀ + shiftBeta η (npGrid np) Ω ζ R) ≤
        C * ((η : ℝ) * invSpacing (npGrid np) Ω ^ ((3 : ℝ) / 2)
          + (η : ℝ) ^ ((3 : ℝ) / 2) * invSpacing (npGrid np) Ω) := by
  let K := 12 * Real.pi ^ 2 + 26 * ((1 + cZ)^2 + 1)
  let M := cE * Δ₀ + 26 + cβ
  have hK : 0 < K := by dsimp [K]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  refine ⟨Real.sqrt (K*M), Real.sqrt_pos.2 (mul_pos hK hM), ?_⟩
  intro η np L Ω ζ R E₀ hη hnp hΩ hζ hZ hβ hΔ _ hE
  have hn : 1 ≤ npGrid np := by
    unfold npGrid
    have hp : 2 ^ (1 : ℕ) ≤ 2 ^ np := Nat.pow_le_pow_right (by decide) hnp
    omega
  let x := invSpacing (npGrid np) Ω
  have hx : 0 < x := div_pos (by exact_mod_cast (show 0 < npGrid np from hn)) (Real.rpow_pos_of_pos hΩ _)
  have hη' : (1 : ℝ) ≤ η := by exact_mod_cast hη
  have hnon : 0 ≤ (η : ℝ) := by positivity
  have hΔ' : 1 ≤ Δ₀ * x := by
    have hh : spacing (npGrid np) Ω * x = 1 := by
      unfold spacing x invSpacing
      have hc : 0 < cbrtVol Ω := Real.rpow_pos_of_pos hΩ _
      field_simp [show (npGrid np : ℝ) ≠ 0 by positivity, hc.ne']
    nlinarith [mul_le_mul_of_nonneg_right hΔ hx.le]
  obtain ⟨hout₀, hout⟩ := cout_bound _ hn _ hΩ
  obtain ⟨ht₀, ht⟩ := lamTjw_bound np Ω hΩ
  let lam := lamSOS η np Ω (∑ ℓ, ζ ℓ)
  let gap := E₀ + shiftBeta η (npGrid np) Ω ζ R
  have hlamdef : lam = 3 * (η : ℝ) * lamTjw np Ω ^ 2 +
      lamOut (npGrid np) Ω * ((η : ℝ) + ∑ ℓ, ζ ℓ)^2 + (η : ℝ) * lamOut (npGrid np) Ω := by
    simp [lam, lamSOS, lamOut, ← mul_sum, mul_comm, mul_assoc]
  have hlam0 : 0 ≤ lam := by rw [hlamdef]; positivity
  have hlam : lam ≤ K * ((η : ℝ) * x^2 + (η : ℝ)^2 * x) := by
    have hza : 0 ≤ (η : ℝ) + ∑ ℓ, ζ ℓ := add_nonneg hnon (sum_nonneg fun i _ => hζ i)
    have hzb : (η : ℝ) + ∑ ℓ, ζ ℓ ≤ (1+cZ) * η := by linarith
    rw [hlamdef]
    calc
      _ ≤ 3 * (η : ℝ) * (2 * Real.pi * x)^2 +
          (26*x) * ((1+cZ) * η)^2 + (η : ℝ)^2 * (26*x) := by
        have hη2 : (η : ℝ) ≤ η ^ 2 := by nlinarith
        gcongr
      _ = (12 * Real.pi^2) * ((η : ℝ) * x^2) +
           (26*((1+cZ)^2+1)) * ((η : ℝ)^2 * x) := by ring
      _ ≤ _ := by
        dsimp [K]
        nlinarith [mul_nonneg (show 0 ≤ 12 * Real.pi^2 by positivity)
          (show 0 ≤ (η : ℝ)^2 * x by positivity),
          mul_nonneg (show 0 ≤ 26*((1+cZ)^2+1) by positivity)
            (show 0 ≤ (η : ℝ) * x^2 by positivity)]
  have hgap : gap ≤ M * (η : ℝ) * x := by
    have hE' : E₀ ≤ cE * η * (Δ₀ * x) := by
      exact hE.trans (le_mul_of_one_le_right (by positivity) hΔ')
    have hl := mul_le_mul_of_nonneg_left hout hnon
    dsimp [gap, shiftBeta, M]
    change _ ≤ _ at hE'
    change (η : ℝ) * lamOut (npGrid np) Ω ≤ η * (26*x) at hl
    change betaNuc (npGrid np) Ω ζ R ≤ cβ * η * x at hβ
    linarith
  have pow32 (y : ℝ) (hy : 0 ≤ y) : y ^ ((3 : ℝ)/2) = y * Real.sqrt y := by
    rw [show (3 : ℝ)/2 = 1 + 1/2 by norm_num, Real.rpow_add' hy (by norm_num),
      Real.rpow_one, Real.sqrt_eq_rpow]
  have hηs := Real.sq_sqrt hnon
  have hxs := Real.sq_sqrt hx.le
  have hpos : 0 ≤ Real.sqrt (K*M) * ((η : ℝ) * (x * Real.sqrt x) +
      ((η : ℝ) * Real.sqrt η) * x) := by positivity
  change Real.sqrt ((lam-gap)*gap) ≤ Real.sqrt (K*M) * ((η : ℝ)*x^((3:ℝ)/2) + (η : ℝ)^((3:ℝ)/2)*x)
  rw [pow32 x hx.le, pow32 η hnon, Real.sqrt_le_iff]
  refine ⟨hpos, ?_⟩
  by_cases hg : 0 ≤ gap
  · calc
      _ ≤ lam * gap := mul_le_mul_of_nonneg_right (sub_le_self _ hg) hg
      _ ≤ (K * ((η : ℝ) * x^2 + (η : ℝ)^2 * x)) * (M * (η : ℝ) * x) :=
        mul_le_mul hlam hgap hg (by positivity)
      _ ≤ _ := by
        rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ K*M)]
        have hfact : (K * ((η : ℝ) * x^2 + (η : ℝ)^2 * x)) * (M * (η : ℝ) * x) =
            (K*M) * (((η : ℝ) * x^2 + (η : ℝ)^2 * x) * ((η : ℝ)*x)) := by ring
        rw [hfact]
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK.le hM.le)
        calc
          _ = ((η : ℝ)*(x*Real.sqrt x))^2 + (((η : ℝ)*Real.sqrt η)*x)^2 := by
            rw [mul_pow, mul_pow, mul_pow, mul_pow, hxs, hηs]
            ring
          _ ≤ _ := by
            have ha : 0 ≤ (η : ℝ)*(x*Real.sqrt x) := by positivity
            have hb : 0 ≤ ((η : ℝ)*Real.sqrt η)*x := by positivity
            exact (le_add_of_nonneg_right (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
              (mul_nonneg ha hb))).trans_eq (by ring)
  · exact (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ((le_of_not_ge hg).trans hlam0))
      (le_of_not_ge hg)).trans (sq_nonneg _)
