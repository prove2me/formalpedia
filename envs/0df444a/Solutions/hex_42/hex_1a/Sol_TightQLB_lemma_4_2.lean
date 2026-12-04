-- Prove2me | solution 1 for TightQLB.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:32:57.124872+00:00
-- url     : https://prove2.me/submissions/ddc7d692-b59c-4a1a-b0dc-f85af345c7d3

import Mathlib
import Definitions.hex_9e.hex_57.Def_TightQLB_Recording
open QAlgorithms

namespace TightQLB.L42

open Finset

variable {n : ℕ} {H : Type} [Fintype H]

lemma charS_eq_prod (S : Finset (Qubits n)) (fb : Qubits n → Bool) :
    charS S fb = ∏ y, (if y ∈ S then fval fb y else 1) := by
  unfold charS; rw [Finset.prod_ite_mem]; simp

lemma orth (S T : Finset (Qubits n)) :
    ∑ fb : Qubits n → Bool, charS S fb * charS T fb =
      if S = T then (Fintype.card (Qubits n → Bool) : ℝ) else 0 := by
  simp_rw [charS_eq_prod, ← Finset.prod_mul_distrib]
  have := (Fintype.prod_sum (fun y (b : Bool) =>
    (if y ∈ S then (if b then (-1:ℝ) else 1) else 1) *
      (if y ∈ T then (if b then (-1:ℝ) else 1) else 1))).symm
  simp only [fval]
  rw [this]
  split_ifs with hST
  · subst hST
    rw [Fintype.card_fun, Fintype.card_bool]; push_cast
    rw [← Finset.card_univ, ← Finset.prod_const]
    apply Finset.prod_congr rfl; intro y _
    by_cases h1 : y ∈ S <;> simp [h1] <;> norm_num
  · obtain ⟨y, hy⟩ : ∃ y, ¬ (y ∈ S ↔ y ∈ T) := by
      by_contra h; push Not at h; exact hST (Finset.ext h)
    apply Finset.prod_eq_zero (Finset.mem_univ y)
    by_cases h1 : y ∈ S <;> by_cases h2 : y ∈ T <;> simp_all

lemma char_inv (f g : Qubits n → Bool) :
    ∑ S : Finset (Qubits n), charS S f * charS S g =
      if f = g then (Fintype.card (Qubits n → Bool) : ℝ) else 0 := by
  have h1 : ∀ S : Finset (Qubits n), charS S f * charS S g = ∏ y ∈ S, (fval f y * fval g y) := by
    intro S; unfold charS; rw [Finset.prod_mul_distrib]
  simp_rw [h1]
  rw [← Finset.powerset_univ, ← Finset.prod_one_add]
  split_ifs with hfg
  · subst hfg
    rw [Fintype.card_fun, Fintype.card_bool]; push_cast
    rw [← Finset.card_univ, ← Finset.prod_const]
    apply Finset.prod_congr rfl; intro y _
    unfold fval; split_ifs <;> norm_num
  · obtain ⟨y, hy⟩ : ∃ y, f y ≠ g y := by
      by_contra h; push Not at h; exact hfg (funext h)
    apply Finset.prod_eq_zero (Finset.mem_univ y)
    unfold fval; cases hf : f y <;> cases hg : g y <;> simp_all

lemma card_ne : (Fintype.card (Qubits n → Bool) : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

lemma coeff_char_sum (s : Finset (Finset (Qubits n))) (e : Finset (Qubits n) → Finset (Qubits n))
    (w : Finset (Qubits n) → ℂ) (T : Finset (Qubits n)) :
    (Fintype.card (Qubits n → Bool) : ℂ)⁻¹ *
        ∑ fb, (charS T fb : ℂ) * ∑ S ∈ s, (charS (e S) fb : ℂ) * w S =
      ∑ S ∈ s, if T = e S then w S else 0 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro S _
  have ho := orth T (e S)
  calc ∑ fb, (Fintype.card (Qubits n → Bool) : ℂ)⁻¹ * ((charS T fb : ℂ) * ((charS (e S) fb : ℂ) * w S))
      = (Fintype.card (Qubits n → Bool) : ℂ)⁻¹ * w S *
          ((∑ fb : Qubits n → Bool, charS T fb * charS (e S) fb : ℝ) : ℂ) := by
        push_cast; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    _ = _ := by
        rw [ho]; split_ifs
        · push_cast; field_simp [card_ne]
        · simp

lemma coeff_aOp {H : Type} (x : Qubits n) (Φ : Fn n H) (T : Finset (Qubits n)) (h : H) :
    coeff (aOp x Φ) T h = if x ∈ T then 0 else coeff Φ (insert x T) h := by
  have : coeff (aOp x Φ) T h =
      ∑ S ∈ univ.filter (fun S : Finset (Qubits n) => x ∈ S),
        if T = S.erase x then coeff Φ S h else 0 := by
    rw [← coeff_char_sum]; rfl
  rw [this]; split_ifs with hx
  · apply sum_eq_zero; intro S _; rw [if_neg]; rintro rfl; simp at hx
  · rw [sum_eq_single (insert x T)]
    · simp [erase_insert hx]
    · intro S hS hne; rw [if_neg]; rintro rfl; simp at hS; exact hne (insert_erase hS).symm
    · intro h; simp at h

lemma coeff_aOpAdj {H : Type} (x : Qubits n) (Φ : Fn n H) (T : Finset (Qubits n)) (h : H) :
    coeff (aOpAdj x Φ) T h = if x ∈ T then coeff Φ (T.erase x) h else 0 := by
  have : coeff (aOpAdj x Φ) T h =
      ∑ S ∈ univ.filter (fun S : Finset (Qubits n) => x ∉ S),
        if T = insert x S then coeff Φ S h else 0 := by
    rw [← coeff_char_sum]; rfl
  rw [this]; split_ifs with hx
  · rw [sum_eq_single (T.erase x)]
    · simp [insert_erase hx]
    · intro S hS hne; rw [if_neg]; rintro rfl; simp at hS; exact hne (erase_insert hS).symm
    · intro h; simp at h
  · apply sum_eq_zero; intro S _; rw [if_neg]; rintro rfl; exact hx (mem_insert_self _ _)

lemma coeff_sub {H : Type} (Φ Ψ : Fn n H) (T : Finset (Qubits n)) (h : H) :
    coeff (Φ - Ψ) T h = coeff Φ T h - coeff Ψ T h := by
  simp [coeff, mul_sub, Finset.sum_sub_distrib]

lemma coeff_lin {H : Type} (Φ : Fn n H) (s : ℂ) (F : Qubits n → Fn n H) (w : Qubits n → ℂ)
    (hΦ : ∀ fb h, Φ fb h = s * ∑ x, w x * F x fb h) (T : Finset (Qubits n)) (h : H) :
    coeff Φ T h = s * ∑ x, w x * coeff (F x) T h := by
  unfold coeff
  simp_rw [hΦ, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro fb _
  ring

noncomputable def sc (n : ℕ) : ℝ := (Real.sqrt ((2 : ℝ) ^ n))⁻¹

noncomputable def Bs (z : Qubits n) (c : Finset (Qubits n) → ℂ) : Finset (Qubits n) → ℂ :=
  fun T => (sc n : ℂ) * ∑ x, (chi z x : ℂ) * (if x ∈ T then 0 else c (insert x T))

noncomputable def Bds (z : Qubits n) (c : Finset (Qubits n) → ℂ) : Finset (Qubits n) → ℂ :=
  fun T => (sc n : ℂ) * ∑ x, (chi z x : ℂ) * (if x ∈ T then c (T.erase x) else 0)

lemma coeff_bOp {H : Type} (z : Qubits n) (Φ : Fn n H) (T : Finset (Qubits n)) (h : H) :
    coeff (bOp z Φ) T h = Bs z (fun S => coeff Φ S h) T := by
  rw [coeff_lin (bOp z Φ) (sc n : ℂ) (fun x => aOp x Φ) (fun x => (chi z x : ℂ))]
  · simp only [Bs, coeff_aOp]
  · intro fb h; simp [bOp, sc, Finset.sum_apply, Complex.real_smul]

lemma coeff_bOpAdj {H : Type} (z : Qubits n) (Φ : Fn n H) (T : Finset (Qubits n)) (h : H) :
    coeff (bOpAdj z Φ) T h = Bds z (fun S => coeff Φ S h) T := by
  rw [coeff_lin (bOpAdj z Φ) (sc n : ℂ) (fun x => aOpAdj x Φ) (fun x => (chi z x : ℂ))]
  · simp only [Bds, coeff_aOpAdj]
  · intro fb h; simp [bOpAdj, sc, Finset.sum_apply, Complex.real_smul]

lemma ip_self (Φ : Fn n H) :
    ip Φ Φ = ∑ h, ∑ S, star (coeff Φ S h) * coeff Φ S h := by
  have key : ∀ h, ∑ S, star (coeff Φ S h) * coeff Φ S h =
      (Fintype.card (Qubits n → Bool) : ℂ)⁻¹ * ∑ f, star (Φ f h) * Φ f h := by
    intro h
    have e1 : ∀ S, star (coeff Φ S h) =
        (Fintype.card (Qubits n → Bool) : ℂ)⁻¹ * ∑ f, (charS S f : ℂ) * star (Φ f h) := by
      intro S; simp [coeff, star_sum, Complex.conj_ofReal, mul_comm]
    simp_rw [e1]
    calc ∑ S, ((Fintype.card (Qubits n → Bool) : ℂ)⁻¹ * ∑ f, (charS S f : ℂ) * star (Φ f h)) *
          coeff Φ S h
        = (Fintype.card (Qubits n → Bool) : ℂ)⁻¹ * (Fintype.card (Qubits n → Bool) : ℂ)⁻¹ *
            ∑ f, ∑ g, star (Φ g h) * Φ f h *
              ((∑ S : Finset (Qubits n), charS S f * charS S g : ℝ) : ℂ) := by
          unfold coeff
          push_cast
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro f _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro g _
          apply Finset.sum_congr rfl; intro S _
          ring
      _ = _ := by
          simp_rw [char_inv]
          simp only [apply_ite (fun r : ℝ => (r : ℂ)), Complex.ofReal_zero, mul_ite, mul_zero,
            Finset.sum_ite_eq, Finset.mem_univ, if_true]
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro f _
          push_cast
          field_simp [card_ne]
  unfold ip
  simp_rw [key, ← Finset.mul_sum]
  rw [Finset.sum_comm]

def ipc (c d : Finset (Qubits n) → ℂ) : ℂ := ∑ S, star (c S) * d S

noncomputable def Qc (c : Finset (Qubits n) → ℂ) : ℝ := (ipc c c).re

lemma ipc_conj (c d : Finset (Qubits n) → ℂ) : star (ipc c d) = ipc d c := by
  simp [ipc, star_sum, mul_comm]

lemma reindex (x : Qubits n) (G : Finset (Qubits n) → Finset (Qubits n) → ℂ) :
    ∑ T, (if x ∈ T then 0 else G (insert x T) T) =
      ∑ S, (if x ∈ S then G S (S.erase x) else 0) := by
  calc ∑ T, (if x ∈ T then 0 else G (insert x T) T)
      = ∑ T ∈ univ.filter (fun T : Finset (Qubits n) => x ∉ T), G (insert x T) T := by
        rw [Finset.sum_filter]; apply Finset.sum_congr rfl; intro T _; split_ifs <;> simp_all
    _ = ∑ S ∈ univ.filter (fun S : Finset (Qubits n) => x ∈ S), G S (S.erase x) := by
        apply Finset.sum_nbij' (insert x) (fun S => S.erase x)
        · intro T hT; simp
        · intro S hS; simp
        · intro T hT; simp at hT; simp [erase_insert hT]
        · intro S hS; simp at hS; simp [insert_erase hS]
        · intro T hT; simp at hT; simp [erase_insert hT]
    _ = _ := by rw [Finset.sum_filter]

lemma adj (z : Qubits n) (c d : Finset (Qubits n) → ℂ) : ipc (Bs z c) d = ipc c (Bds z d) := by
  calc ipc (Bs z c) d
      = (sc n : ℂ) * ∑ x, (chi z x : ℂ) *
          ∑ T, (if x ∈ T then 0 else star (c (insert x T)) * d T) := by
        unfold ipc Bs
        simp only [star_mul', star_sum, Complex.conj_ofReal, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro x _
        apply Finset.sum_congr rfl; intro T _
        split_ifs <;> simp; ring
    _ = (sc n : ℂ) * ∑ x, (chi z x : ℂ) *
          ∑ S, (if x ∈ S then star (c S) * d (S.erase x) else 0) := by
        simp_rw [reindex _ (fun S T => star (c S) * d T)]
    _ = _ := by
        unfold ipc Bds
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro S _
        apply Finset.sum_congr rfl; intro x _
        split_ifs <;> simp; ring

lemma chi_sq (z x : Qubits n) : (chi z x : ℂ) * (chi z x : ℂ) = 1 := by
  unfold chi; split_ifs <;> norm_num

lemma sc_sq : (sc n : ℂ) * (sc n : ℂ) = ((2 : ℂ) ^ n)⁻¹ := by
  rw [← Complex.ofReal_mul]
  have : sc n * sc n = ((2 : ℝ) ^ n)⁻¹ := by
    unfold sc; rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  rw [this]; push_cast; ring

lemma comm_B (z : Qubits n) (h : Finset (Qubits n) → ℂ) (T : Finset (Qubits n)) :
    Bs z (Bds z h) T - Bds z (Bs z h) T =
      ((1 - 2 * (T.card : ℝ) / 2 ^ n : ℝ) : ℂ) * h T := by
  set P : Qubits n → Qubits n → ℂ := fun x y =>
    if x ∈ T then 0 else if y ∈ insert x T then h ((insert x T).erase y) else 0
  set R : Qubits n → Qubits n → ℂ := fun x y =>
    if y ∈ T then (if x ∈ T.erase y then 0 else h (insert x (T.erase y))) else 0
  have e1 : Bs z (Bds z h) T =
      (sc n : ℂ) * (sc n : ℂ) * ∑ x, ∑ y, (chi z x : ℂ) * (chi z y : ℂ) * P x y := by
    unfold Bs Bds
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    by_cases hx : x ∈ T
    · simp [P, hx]
    · simp only [P, hx, if_false, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _
      ring
  have e2 : Bds z (Bs z h) T =
      (sc n : ℂ) * (sc n : ℂ) * ∑ x, ∑ y, (chi z x : ℂ) * (chi z y : ℂ) * R x y := by
    unfold Bs Bds
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    by_cases hy : y ∈ T
    · simp only [R, hy, if_true, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro x _
      ring
    · simp [R, hy]
  have e3 : ∀ x y, P x y - R x y = if x = y then (if x ∈ T then -h T else h T) else 0 := by
    intro x y
    by_cases hxy : x = y
    · subst hxy
      by_cases hx : x ∈ T
      · simp [P, R, hx, insert_erase hx]
      · simp [P, R, hx, erase_insert hx]
    · by_cases hx : x ∈ T <;> by_cases hy : y ∈ T
      · simp [P, R, hx, hy, hxy]
      · simp [P, R, hx, hy, hxy]
      · simp [P, R, hx, hy, hxy, erase_insert_of_ne hxy]
      · have : y ≠ x := fun e => hxy e.symm
        simp [P, R, hx, hy, this, hxy]
  rw [e1, e2, ← mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub, e3, mul_ite, mul_zero, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, chi_sq, one_mul, sc_sq]
  have hs : ∑ x, (if x ∈ T then -h T else h T) = ((2 : ℂ) ^ n - 2 * T.card) * h T := by
    rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.filter_not,
      Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, Finset.sum_const,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
    simp
    rw [Nat.cast_sub (by simpa using Finset.card_le_univ T)]
    push_cast; ring
  rw [hs]; push_cast; field_simp

lemma adj' (z : Qubits n) (u v : Finset (Qubits n) → ℂ) : ipc (Bds z u) v = ipc u (Bs z v) := by
  rw [← ipc_conj v (Bds z u), ← adj, ipc_conj]

lemma core (z : Qubits n) (h : Finset (Qubits n) → ℂ) : Qc (Bds z h) ≤ Qc h + Qc (Bs z h) := by
  have k : Qc (Bds z h) - Qc (Bs z h) ≤ Qc h := by
    unfold Qc
    rw [adj', adj, ← Complex.sub_re]
    unfold ipc
    rw [← Finset.sum_sub_distrib]
    simp_rw [← mul_sub, comm_B]
    rw [Complex.re_sum, Complex.re_sum]
    apply Finset.sum_le_sum; intro T _
    rw [mul_left_comm, Complex.re_ofReal_mul]
    have hq : 0 ≤ (star (h T) * h T).re := by
      simp [Complex.mul_re]; nlinarith [sq_nonneg (h T).re, sq_nonneg (h T).im]
    have hr : 1 - 2 * (T.card : ℝ) / 2 ^ n ≤ 1 := by
      have : 0 ≤ 2 * (T.card : ℝ) / 2 ^ n := by positivity
      linarith
    nlinarith
  linarith

lemma scalar (z : Qubits n) (c : Finset (Qubits n) → ℂ) :
    Qc (Bs z c) + Qc (Bds z (Bs z c) - c) ≤ Qc c + Qc (Bs z (Bs z c)) := by
  have hsub : ∀ u v : Finset (Qubits n) → ℂ,
      ipc (u - v) (u - v) = ipc u u - ipc u v - ipc v u + ipc v v := by
    intro u v; unfold ipc
    simp only [Pi.sub_apply, star_sub, sub_mul, mul_sub, Finset.sum_sub_distrib]; ring
  have h1 : ipc c (Bds z (Bs z c)) = ipc (Bs z c) (Bs z c) := (adj z c (Bs z c)).symm
  have h2 : ipc (Bds z (Bs z c)) c = star (ipc (Bs z c) (Bs z c)) := by rw [← ipc_conj, h1]
  have hc := core z (Bs z c)
  have e : Qc (Bds z (Bs z c) - c) =
      Qc (Bds z (Bs z c)) - 2 * Qc (Bs z c) + Qc c := by
    unfold Qc; rw [hsub, h1, h2]
    simp only [Complex.add_re, Complex.sub_re, Complex.star_def, Complex.conj_re]
    ring
  rw [e]; linarith

end TightQLB.L42

open TightQLB TightQLB.L42 in
theorem solution {n : ℕ} {H : Type} [Fintype H] (g : Fn n H) (z : Qubits n) :
    nsq (bOp z g) + nsq (bOpAdj z (bOp z g) - g) ≤ nsq g + nsq (bOp z (bOp z g)) := by
  have hn : ∀ Φ : Fn n H, nsq Φ = ∑ h, Qc (fun S => coeff Φ S h) := by
    intro Φ; unfold nsq Qc ipc; rw [ip_self, Complex.re_sum]
  rw [hn, hn, hn, hn, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum; intro h _
  have e1 : (fun S => coeff (bOp z g) S h) = Bs z (fun S => coeff g S h) :=
    funext (fun S => coeff_bOp z g S h)
  have e2 : (fun S => coeff (bOpAdj z (bOp z g) - g) S h) =
      Bds z (Bs z (fun S => coeff g S h)) - (fun S => coeff g S h) := by
    funext S; rw [coeff_sub, coeff_bOpAdj, e1]; rfl
  have e3 : (fun S => coeff (bOp z (bOp z g)) S h) = Bs z (Bs z (fun S => coeff g S h)) := by
    funext S; rw [coeff_bOp, e1]
  rw [e1, e2, e3]
  exact scalar z _
