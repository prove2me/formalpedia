-- Prove2me | solution 1 for Gram.Optimal.sharp
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T08:43:02.228887+00:00
-- url     : https://prove2.me/submissions/8de450fc-8ba3-4a28-baf6-ac79f890b9c5

import Mathlib
import Definitions.hex_52.hex_4d.Def_GramFrameFiniteModel
set_option autoImplicit false

namespace Gram.ShMain
open Gram Finset Filter Topology

lemma dot_smul' {I : Type} [Fintype I] (c : ℝ) (x y : I → ℝ) :
    dot (fun i => c * x i) y = c * dot x y := by
  simp [dot, Finset.mul_sum, mul_assoc]

lemma rad_smul' {I : Type} [Fintype I] (b x : I → ℝ) (c : ℝ) :
    rad b (fun i => c * x i) = c ^ 2 * rad b x := by
  simp [rad, Finset.mul_sum, mul_pow]; refine Finset.sum_congr rfl (fun i _ => by ring)

theorem main {I S : Type} [Fintype I] [Fintype S] {k : ℕ} {l b : I → ℝ}
    {p : S → ℝ} {X : S → I → ℝ} {L : ℝ} (hk : 2 ≤ k) (h : Optimal k l b L p X) (C : ℝ) :
    (∀ (T : Type) [Fintype T] (q : T → ℝ) (Y : T → I → ℝ), Fits l q Y →
      C * (∑ t, q t * (rad b (Y t)-1)^2) ≤ energy (2*k) q Y - L) ↔
    C ≤ 2 * L * ((k:ℝ)-1) := by
  have hall := h.2.2.2.2.2
  have cert := h.2.2.1
  have hfit := h.2.2.2.1
  constructor
  · intro H
    have hL : 0 < L := cert.positive
    have hp1 : ∑ s, p s = 1 := hfit.2.1
    have key : ∀ v : ℝ, 1 < v → C * (v - 1) ≤ L * (v ^ (2*k-2) - 1) := by
      intro v hv
      have hv0 : 0 < v := by linarith
      set u : ℝ := 1 / v with hu
      have huv : u * v = 1 := by rw [hu]; field_simp
      have hu0 : 0 < u := by positivity
      have hu1 : u < 1 := by rw [hu, div_lt_one hv0]; exact hv
      set c : ℝ := Real.sqrt v with hcdef
      have hc : c ^ 2 = v := Real.sq_sqrt hv0.le
      let q : Option S → ℝ := fun o => o.elim (1 - u) (fun s => u * p s)
      let Y : Option S → I → ℝ := fun o => o.elim (fun _ => 0) (fun s i => c * X s i)
      have hform : ∀ (n : ℕ) (x : I → ℝ), form n q Y x =
          (1 - u) * (0:ℝ) ^ n + u * c ^ n * form n p X x := by
        intro n x
        simp only [form, Fintype.sum_option, q, Y, Option.elim]
        have h0 : dot (fun _ : I => (0:ℝ)) x = 0 := by simp [dot]
        rw [h0]
        simp only [dot_smul', mul_pow, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl (fun s _ => by ring)
      have hfq : Fits l q Y := by
        refine ⟨?_, ?_, ?_⟩
        · rintro (_|s)
          · simp [q]; linarith
          · simp [q]; exact mul_nonneg hu0.le (hfit.1 s)
        · simp [Fintype.sum_option, q, ← Finset.mul_sum, hp1]
        · intro x
          rw [hform 2 x, hfit.2.2 x]
          simp
          have : u * c ^ 2 = 1 := by rw [hc]; exact huv
          rw [this, one_mul]
      have hH := H (Option S) q Y hfq
      have hpoly : ∀ x, form (2*k) q Y x = u * v ^ k * L * rad b x ^ k := by
        intro x
        rw [hform, cert.polynomial x]
        have hk0 : 2 * k ≠ 0 := by omega
        have : c ^ (2*k) = v ^ k := by rw [pow_mul, hc]
        rw [zero_pow hk0, this]; ring
      have hlev : ∀ s, rad b (X s) = 1 := fun s => cert.level s
      have hvar : ∑ t, q t * (rad b (Y t) - 1)^2 = v - 1 := by
        simp only [Fintype.sum_option, q, Y, Option.elim]
        have h0 : rad b (fun _ : I => (0:ℝ)) = 0 := by simp [rad]
        have h1 : ∀ s, rad b (fun i => c * X s i) = v := by
          intro s; rw [rad_smul', hc, hlev]; ring
        simp only [h0, h1, ← Finset.mul_sum, ← Finset.sum_mul, hp1]
        nlinarith [huv]
      have hen : energy (2*k) q Y = L * v ^ (2*k-2) := by
        simp only [energy, Fintype.sum_option]
        simp only [hpoly]
        simp only [q, Y, Option.elim]
        have hk0 : k ≠ 0 := by omega
        have h0 : rad b (fun _ : I => (0:ℝ)) = 0 := by simp [rad]
        have h1 : ∀ s, rad b (fun i => c * X s i) = v := by
          intro s; rw [rad_smul', hc, hlev]; ring
        rw [h0, zero_pow hk0]
        simp only [h1, ← Finset.mul_sum]
        have e : v ^ (2*k) = v ^ (2*k-2) * v ^ 2 := by rw [← pow_add]; congr 1; omega
        have e2 : (u * v ^ k * L * v ^ k) = u * L * v ^ (2*k) := by
          rw [show v ^ (2*k) = v^k * v^k by rw [two_mul, pow_add]]; ring
        simp only [e2]
        simp only [← Finset.mul_sum, hp1, e]
        have : u * u * v ^ 2 = 1 := by nlinarith [huv]
        have hs : ∑ x, u * p x * (u * L * (v ^ (2 * k - 2) * v ^ 2)) =
            (∑ x, p x) * (u * u * v ^ 2 * L * v ^ (2 * k - 2)) := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun x _ => by ring)
        rw [hs, hp1, this]; ring
      rw [hvar, hen] at hH
      linarith
    -- limit
    have hm : ∀ v : ℝ, 1 < v → C ≤ L * ∑ j ∈ range (2*k-2), v ^ j := by
      intro v hv
      have hg := geom_sum_mul v (2*k-2)
      have h2 := key v hv
      have hv1 : 0 < v - 1 := by linarith
      by_contra hcon
      rw [not_le] at hcon
      have := mul_lt_mul_of_pos_right hcon hv1
      nlinarith [hg]
    have hcont : ContinuousAt (fun v : ℝ => L * ∑ j ∈ range (2*k-2), v ^ j) 1 := by fun_prop
    have hlim : Tendsto (fun v : ℝ => L * ∑ j ∈ range (2*k-2), v ^ j) (𝓝[>] 1)
        (𝓝 (L * ∑ j ∈ range (2*k-2), (1:ℝ) ^ j)) :=
      (hcont.tendsto).mono_left nhdsWithin_le_nhds
    have := ge_of_tendsto hlim (eventually_nhdsWithin_of_forall (fun v hv => hm v hv))
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at this
    have hc : ((2*k-2 : ℕ) : ℝ) = 2 * ((k:ℝ) - 1) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hc] at this
    linarith
  · intro hC T _ q Y hF
    obtain ⟨_, _, _, h4⟩ := hall T q Y hF
    have hg : 0 ≤ gap (2*k) q Y p X :=
      Finset.sum_nonneg (fun f _ => sq_nonneg _)
    have hv : 0 ≤ ∑ t, q t * (rad b (Y t) - 1)^2 :=
      Finset.sum_nonneg (fun t _ => mul_nonneg (hF.1 t) (sq_nonneg _))
    have hk1 : (0:ℝ) ≤ (k:ℝ) - 1 := by
      have : (2:ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hL : 0 < L := cert.positive
    have hmul : C * (∑ t, q t * (rad b (Y t) - 1)^2) ≤
        2 * L * ((k:ℝ)-1) * (∑ t, q t * (rad b (Y t) - 1)^2) :=
      mul_le_mul_of_nonneg_right hC hv
    linarith

end Gram.ShMain

theorem solution {I S : Type} [Fintype I] [Fintype S] {k : ℕ} {l b : I → ℝ}
    {p : S → ℝ} {X : S → I → ℝ} {L : ℝ} (hk : 2 ≤ k) (h : Gram.Optimal k l b L p X) (C : ℝ) :
    (∀ (T : Type) [Fintype T] (q : T → ℝ) (Y : T → I → ℝ), Gram.Fits l q Y →
      C * (∑ t, q t * (Gram.rad b (Y t)-1)^2) ≤ Gram.energy (2*k) q Y - L) ↔
    C ≤ 2 * L * ((k:ℝ)-1) := Gram.ShMain.main hk h C
