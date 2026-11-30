-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS25.claim_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:40:40.089123+00:00
-- url     : https://prove2.me/submissions/78323fc4-bd8d-462b-86c7-bda275d42b4b

import Theorems.hex_56.hex_25.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_lemma_4_2
import Theorems.hex_f3.hex_9a.Thm_NetworkEquilibriumCLS_LinearNash_FGHS25_lemma_4_3
import Definitions.hex_72.hex_19.Def_NetworkEquilibriumCLS_LinearNash_KKT2DPromise

open NetworkEquilibriumCLS.LinearNash NetworkEquilibriumCLS.LinearNash.FGHS25

namespace MS44

structure Hyp (N : ℕ) (Γ : ℝ) (A : Fin (N + 1) × Fin (N + 1) → Fin 5 → ℝ)
    (g : Fin (N + 1) × Fin (N + 1) → Fin 2 → ℝ) : Prop where
  hN : 0 < N
  hΓ : 6 / (1 / (N : ℝ)) ≤ Γ
  hA : ∀ q i, 0.4 ≤ A q i ∧ A q i ≤ 0.6
  hg : ∀ q i, -0.01 ≤ g q i ∧ g q i ≤ 0.01
  h1 : ∀ q q', dInf (gridPt N q) (gridPt N q') ≤ 1 / (N : ℝ) → dInf (g q) (g q') ≤ 1 / (N : ℝ)
  h2 : ∀ q q', dInf (gridPt N q) (gridPt N q') ≤ 1 / (N : ℝ) → ∀ i j,
      |A q' i - A q j - ∑ k, 2 * g q k * (gridPt N q' k - gridPt N q k)| ≤ (1 / (N : ℝ)) ^ 2

theorem basics {N : ℕ} {Γ : ℝ} {A g} (H : Hyp N Γ A g) :
    0 < 1 / (N : ℝ) ∧ 1 / (N : ℝ) ≤ 1 ∧ 6 ≤ Γ * (1 / (N : ℝ)) ∧ 0 < Γ ∧ 3 / Γ ≤ 1 / (N : ℝ) / 2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast H.hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast H.hN
  have hΓ := H.hΓ
  rw [div_div_eq_mul_div, div_one] at hΓ
  have hΓp : 0 < Γ := by linarith
  refine ⟨by positivity, by rw [div_le_one hN']; exact hN1, ?_, hΓp, ?_⟩
  · rw [mul_one_div, le_div_iff₀ hN']; linarith
  · rw [div_le_iff₀ hΓp]; field_simp; nlinarith

theorem grid_mem (N : ℕ) (hN : 0 < N) (q : Fin (N + 1) × Fin (N + 1)) (k : Fin 2) :
    0 ≤ gridPt N q k ∧ gridPt N q k ≤ 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : ((q.1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp q.1.2
  have h2 : ((q.2 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp q.2.2
  fin_cases k <;> simp [gridPt] <;> constructor <;>
    first | positivity | (rw [div_le_one hN']; assumption)

theorem prodlb (a b s t : ℝ) (ha : |a| ≤ s) (hb : |b| ≤ t) : -(s * t) ≤ a * b := by
  have h := mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg a).trans ha)
  rw [← abs_mul] at h
  linarith [neg_abs_le (a * b)]

theorem F_ge {N : ℕ} {Γ : ℝ} {A g} (H : Hyp N Γ A g) (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) :
    1 / 3 ≤ mesaMax N Γ A g x :=
  (lemma_4_3 N H.hN Γ (basics H).2.2.2.1 A g H.hA H.hg x hx).1

theorem far {N : ℕ} {Γ : ℝ} {A g} (H : Hyp N Γ A g) (q : Fin (N + 1) × Fin (N + 1)) (x : Fin 2 → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hf : 1 / (N : ℝ) ≤ dInf x (gridPt N q)) :
    mesa (1 / (N : ℝ)) Γ (gridPt N q) (A q) (g q) x ≤ 0 := by
  obtain ⟨hl, -, -, hΓ, h3⟩ := basics H
  refine lemma_4_2 _ Γ hl hΓ _ _ _ (grid_mem N H.hN q) (fun i => ⟨by linarith [(H.hg q i).1], by linarith [(H.hg q i).2]⟩)
    (fun i => ⟨by linarith [(H.hA q i).1], by linarith [(H.hA q i).2]⟩) x hx (by linarith)

theorem adj_coord (N : ℕ) (hN : 0 < N) (a b : Fin (N + 1))
    (h : |(a : ℝ) / N - (b : ℝ) / N| < 3 / 2 * (1 / (N : ℝ))) : |(a : ℝ) / N - (b : ℝ) / N| ≤ 1 / (N : ℝ) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have e : (a : ℝ) / N - (b : ℝ) / N = (((a : ℤ) - (b : ℤ) : ℤ) : ℝ) / N := by push_cast; ring
  rw [e, abs_div, abs_of_pos hN'] at h ⊢
  rw [div_le_div_iff_of_pos_right hN']
  have h' : |(((a : ℤ) - (b : ℤ) : ℤ) : ℝ)| < 3 / 2 := by
    have := (div_lt_div_iff_of_pos_right hN').mp (by rwa [show 3 / 2 * (1 / (N : ℝ)) = (3 / 2) / N by ring] at h)
    exact this
  have hd : |((a : ℤ) - (b : ℤ))| ≤ 1 := by
    by_contra hc
    have hc' : (2 : ℤ) ≤ |((a : ℤ) - (b : ℤ))| := by omega
    have : (2 : ℝ) ≤ ((|((a : ℤ) - (b : ℤ))| : ℤ) : ℝ) := by exact_mod_cast hc'
    rw [Int.cast_abs] at this; linarith
  have : ((|((a : ℤ) - (b : ℤ))| : ℤ) : ℝ) ≤ 1 := by exact_mod_cast hd
  rwa [Int.cast_abs] at this

theorem sum2 (f : Fin 2 → ℝ) : ∑ k, f k = f 0 + f 1 := Fin.sum_univ_two f

theorem claim {N : ℕ} {Γ : ℝ} {A g} (H : Hyp N Γ A g) (q : Fin (N + 1) × Fin (N + 1))
    (hq : 9 * (1 / (N : ℝ)) ≤ g q 0) (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (heq : mPr (1 / (N : ℝ)) Γ (gridPt N q) (A q 1) (g q) x = mesa (1 / (N : ℝ)) Γ (gridPt N q) (A q) (g q) x) :
    mPr (1 / (N : ℝ)) Γ (gridPt N q) (A q 1) (g q) x < mesaMax N Γ A g x := by
  obtain ⟨hl, hl1, hΓl, hΓ, h3⟩ := basics H
  set ℓ := 1 / (N : ℝ) with hℓ
  by_cases hfar : ℓ ≤ dInf x (gridPt N q)
  · have := far H q x hx hfar
    have := F_ge H x hx
    linarith
  push Not at hfar
  have hu : |x 0 - gridPt N q 0| < ℓ := lt_of_le_of_lt (le_max_left _ _) hfar
  have hv : |x 1 - gridPt N q 1| < ℓ := lt_of_le_of_lt (le_max_right _ _) hfar
  have hself : dInf (gridPt N q) (gridPt N q) ≤ ℓ := by simp [dInf]; exact hl.le
  have hrc := H.h2 q q hself 1 0
  have hrc' : -(ℓ ^ 2) ≤ A q 1 - A q 0 := by
    simp only [sub_self, mul_zero, Finset.sum_const_zero, sub_zero] at hrc; linarith [neg_abs_le (A q 1 - A q 0)]
  have hle : ∀ y, mPr ℓ Γ (gridPt N q) (A q 1) (g q) x ≤ y → y = mesa ℓ Γ (gridPt N q) (A q) (g q) x → True :=
    fun _ _ _ => trivial
  have hPrc : mPr ℓ Γ (gridPt N q) (A q 1) (g q) x ≤ mPc (gridPt N q) (A q 0) (g q) x := by
    rw [heq]; exact min_le_left _ _
  have hPrt : mPr ℓ Γ (gridPt N q) (A q 1) (g q) x ≤ mPt ℓ Γ (gridPt N q) (A q 2) (g q) x := by
    rw [heq]; exact min_le_of_right_le (min_le_of_right_le (min_le_left _ _))
  have hPrb : mPr ℓ Γ (gridPt N q) (A q 1) (g q) x ≤ mPb ℓ Γ (gridPt N q) (A q 4) (g q) x := by
    rw [heq]; exact min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_right _ _)))
  by_cases hlast : (q.1 : ℕ) = N
  · exfalso
    have hN' : (0 : ℝ) < N := by exact_mod_cast H.hN
    have hp0 : gridPt N q 0 = 1 := by
      simp [gridPt, hlast, hN'.ne']
    have hx0 := (hx 0).2
    unfold mPr mPc at hPrc
    rw [hp0] at hPrc
    nlinarith [mul_nonneg hΓ.le (show 0 ≤ 1 - x 0 by linarith)]
  have hlt : (q.1 : ℕ) + 1 < N + 1 := by have := q.1.2; omega
  set q' : Fin (N + 1) × Fin (N + 1) := (⟨(q.1 : ℕ) + 1, hlt⟩, q.2) with hq'
  have hp'0 : gridPt N q' 0 = gridPt N q 0 + ℓ := by simp [gridPt, hq', hℓ]; push_cast; ring
  have hp'1 : gridPt N q' 1 = gridPt N q 1 := by simp [gridPt, hq']
  have hadj : dInf (gridPt N q) (gridPt N q') ≤ ℓ := by
    simp only [dInf, hp'0, hp'1, sub_self, abs_zero]
    rw [show gridPt N q 0 - (gridPt N q 0 + ℓ) = -ℓ by ring, abs_neg, abs_of_pos hl]
    exact max_le le_rfl hl.le
  have hg1 := H.h1 q q' hadj
  have hd0 : |g q' 0 - g q 0| ≤ ℓ := by
    rw [abs_sub_comm]; exact (le_max_left _ _).trans hg1
  have hd1 : |g q' 1 - g q 1| ≤ ℓ := by
    rw [abs_sub_comm]; exact (le_max_right _ _).trans hg1
  have hs : ∑ k, 2 * g q k * (gridPt N q' k - gridPt N q k) = 2 * g q 0 * ℓ := by
    rw [sum2, hp'0, hp'1]; ring
  have k : ∀ i j, -(ℓ ^ 2) ≤ A q' i - A q j - 2 * g q 0 * ℓ ∧ A q' i - A q j - 2 * g q 0 * ℓ ≤ ℓ ^ 2 :=
    fun i j => abs_le.mp (by have := H.h2 q q' hadj i j; rwa [hs] at this)
  have k00 := (k 0 0).1
  have k22 := (k 2 2).1
  have k44 := (k 4 4).1
  have k11 := (k 1 1).1
  have k31 := (k 3 1).1
  have hum : |x 0 - gridPt N q 0 - ℓ| ≤ 2 * ℓ := by
    rw [abs_lt] at hu; rw [abs_le]; constructor <;> linarith
  have pr0 := prodlb _ _ _ _ hum hd0
  have pr1 := prodlb _ _ _ _ hv.le hd1
  have hqℓ := mul_le_mul_of_nonneg_right hq hl.le
  have hsq : 0 < ℓ * ℓ := mul_pos hl hl
  refine lt_of_lt_of_le ?_ (Finset.le_sup' (fun q => mesa ℓ Γ (gridPt N q) (A q) (g q) x) (Finset.mem_univ q'))
  show _ < mesa ℓ Γ (gridPt N q') (A q') (g q') x
  unfold mesa
  refine lt_min ?_ (lt_min ?_ (lt_min ?_ (lt_min ?_ ?_)))
  · refine lt_of_le_of_lt hPrc ?_
    unfold mPc; rw [hp'0, hp'1]
    linarith
  · unfold mPr; rw [hp'0, hp'1]
    linarith
  · refine lt_of_le_of_lt hPrt ?_
    unfold mPt; rw [hp'0, hp'1]
    linarith
  · unfold mPc mPr at hPrc
    unfold mPl mPr; rw [hp'0, hp'1]
    linarith
  · refine lt_of_le_of_lt hPrb ?_
    unfold mPb; rw [hp'0, hp'1]
    linarith

theorem gp (N : ℕ) (q : Fin (N + 1) × Fin (N + 1)) :
    gridPt N q 0 = ((q.1 : ℕ) : ℝ) / N ∧ gridPt N q 1 = ((q.2 : ℕ) : ℝ) / N := ⟨rfl, rfl⟩

theorem adj {N : ℕ} {Γ : ℝ} {A g} (H : Hyp N Γ A g) (q₀ q : Fin (N + 1) × Fin (N + 1)) (x : Fin 2 → ℝ)
    (h1 : dInf x (gridPt N q₀) < 1 / (N : ℝ)) (h2 : dInf x (gridPt N q) ≤ 1 / (N : ℝ) / 2) :
    dInf (gridPt N q₀) (gridPt N q) ≤ 1 / (N : ℝ) := by
  have c : ∀ k, |gridPt N q₀ k - gridPt N q k| < 3 / 2 * (1 / (N : ℝ)) := by
    intro k
    have a1 : |x k - gridPt N q₀ k| < 1 / (N : ℝ) := by
      fin_cases k
      · exact lt_of_le_of_lt (le_max_left _ _) h1
      · exact lt_of_le_of_lt (le_max_right _ _) h1
    have a2 : |x k - gridPt N q k| ≤ 1 / (N : ℝ) / 2 := by
      fin_cases k
      · exact (le_max_left _ _).trans h2
      · exact (le_max_right _ _).trans h2
    have := abs_sub_le (gridPt N q₀ k) (x k) (gridPt N q k)
    have s1 : |gridPt N q₀ k - x k| = |x k - gridPt N q₀ k| := abs_sub_comm _ _
    linarith
  have c0 := c 0
  have c1 := c 1
  rw [(gp N q₀).1, (gp N q).1] at c0
  rw [(gp N q₀).2, (gp N q).2] at c1
  unfold dInf
  rw [(gp N q₀).1, (gp N q).1, (gp N q₀).2, (gp N q).2]
  exact max_le (adj_coord N H.hN _ _ c0) (adj_coord N H.hN _ _ c1)

theorem line_r (ℓ Γ : ℝ) (p : Fin 2 → ℝ) (A : Fin 5 → ℝ) (g x : Fin 2 → ℝ) (t f0 : ℝ) (hΓ : 0 < Γ) (ht : 0 ≤ t)
    (hm : f0 ≤ mesa ℓ Γ p A g x) (hr : f0 + t * Γ ≤ mPr ℓ Γ p (A 1) g x) :
    f0 + t * g 0 ≤ mesa ℓ Γ p A g (x + t • Pi.single 0 1) := by
  have e0 : (x + t • (Pi.single 0 1 : Fin 2 → ℝ)) 0 = x 0 + t := by simp
  have e1 : (x + t • (Pi.single 0 1 : Fin 2 → ℝ)) 1 = x 1 := by simp
  simp only [mesa, le_min_iff] at hm ⊢
  obtain ⟨m1, m2, m3, m4, m5⟩ := hm
  unfold mPc mPr mPt mPl mPb at *
  rw [e0, e1]
  have := mul_nonneg ht hΓ.le
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem lineDeriv {N : ℕ} {Γ : ℝ} {A g} (x e : Fin 2 → ℝ) (hd : DifferentiableAt ℝ (mesaMax N Γ A g) x) :
    HasDerivAt (fun t : ℝ => mesaMax N Γ A g (x + t • e)) (fderiv ℝ (mesaMax N Γ A g) x e) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    rw [one_smul] at this
    exact this
  have h2 : HasFDerivAt (mesaMax N Γ A g) (fderiv ℝ (mesaMax N Γ A g) x) ((fun t : ℝ => x + t • e) 0) := by
    simp only [zero_smul, add_zero]; exact hd.hasFDerivAt
  exact h2.comp_hasDerivAt (0 : ℝ) hlin

theorem bullet1 {N : ℕ} {Γ : ℝ} {A g} (H : Hyp N Γ A g) (q : Fin (N + 1) × Fin (N + 1)) (x : Fin 2 → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxq : dInf x (gridPt N q) ≤ 1 / (N : ℝ) / 2)
    (hd : DifferentiableAt ℝ (mesaMax N Γ A g) x) (hq : 10 * (1 / (N : ℝ)) ≤ g q 0) :
    g q 0 - 1 / (N : ℝ) ≤ fderiv ℝ (mesaMax N Γ A g) x (Pi.single 0 1) := by
  obtain ⟨hl, hl1, hΓl, hΓ, h3⟩ := basics H
  obtain ⟨q₀, -, hq₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun q => mesa (1 / (N : ℝ)) Γ (gridPt N q) (A q) (g q) x)
  have hfx : mesaMax N Γ A g x = mesa (1 / (N : ℝ)) Γ (gridPt N q₀) (A q₀) (g q₀) x := hq₀
  have hnear : dInf x (gridPt N q₀) < 1 / (N : ℝ) := by
    by_contra h
    push Not at h
    have := far H q₀ x hx h
    have := F_ge H x hx
    linarith
  have hadj := adj H q₀ q x hnear hxq
  have hgg : |g q₀ 0 - g q 0| ≤ 1 / (N : ℝ) := (le_max_left _ _).trans (H.h1 q₀ q hadj)
  rw [abs_le] at hgg
  have hq9 : 9 * (1 / (N : ℝ)) ≤ g q₀ 0 := by linarith
  have hPr : mesaMax N Γ A g x < mPr (1 / (N : ℝ)) Γ (gridPt N q₀) (A q₀ 1) (g q₀) x := by
    by_contra h
    push Not at h
    have hle : mesa (1 / (N : ℝ)) Γ (gridPt N q₀) (A q₀) (g q₀) x ≤ mPr (1 / (N : ℝ)) Γ (gridPt N q₀) (A q₀ 1) (g q₀) x :=
      min_le_of_right_le (min_le_left _ _)
    have heq := le_antisymm (h.trans hfx.le) hle
    have := claim H q₀ hq9 x hx heq
    linarith
  set δ := (mPr (1 / (N : ℝ)) Γ (gridPt N q₀) (A q₀ 1) (g q₀) x - mesaMax N Γ A g x) / Γ with hδ
  have hδp : 0 < δ := div_pos (by linarith) hΓ
  have hT := (lineDeriv x (Pi.single 0 1) hd).tendsto_slope_zero_right
  have key : g q₀ 0 ≤ fderiv ℝ (mesaMax N Γ A g) x (Pi.single 0 1) := by
    refine ge_of_tendsto hT (Filter.mem_of_superset (Ioo_mem_nhdsGT hδp) (fun t ht => ?_))
    obtain ⟨ht0, htδ⟩ := ht
    show g q₀ 0 ≤ t⁻¹ • (mesaMax N Γ A g (x + (0 + t) • Pi.single 0 1) - mesaMax N Γ A g (x + (0 : ℝ) • Pi.single 0 1))
    rw [zero_add, zero_smul, add_zero, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ ht0]
    have htΓ : t * Γ < mPr (1 / (N : ℝ)) Γ (gridPt N q₀) (A q₀ 1) (g q₀) x - mesaMax N Γ A g x := by
      rw [hδ, lt_div_iff₀ hΓ] at htδ; linarith
    have hl1 := line_r (1 / (N : ℝ)) Γ (gridPt N q₀) (A q₀) (g q₀) x t (mesaMax N Γ A g x) hΓ ht0.le hfx.le (by linarith)
    have hl2 : mesa (1 / (N : ℝ)) Γ (gridPt N q₀) (A q₀) (g q₀) (x + t • Pi.single 0 1) ≤ mesaMax N Γ A g (x + t • Pi.single 0 1) := by
      unfold mesaMax; exact Finset.le_sup' (fun q => mesa (1 / (N : ℝ)) Γ (gridPt N q) (A q) (g q) (x + t • Pi.single 0 1)) (Finset.mem_univ q₀)
    linarith
  linarith

theorem selfA {N : ℕ} {Γ : ℝ} {A g} (H : Hyp N Γ A g) (q : Fin (N + 1) × Fin (N + 1)) (i j : Fin 5) :
    A q i - A q j ≤ (1 / (N : ℝ)) ^ 2 := by
  have hself : dInf (gridPt N q) (gridPt N q) ≤ 1 / (N : ℝ) := by
    simp only [dInf, sub_self, abs_zero, max_self]; exact (basics H).1.le
  have hrc := H.h2 q q hself i j
  simp only [sub_self, mul_zero, Finset.sum_const_zero, sub_zero] at hrc
  linarith [le_abs_self (A q i - A q j)]

theorem claim_l {N : ℕ} {Γ : ℝ} {A g} (H : Hyp N Γ A g) (q : Fin (N + 1) × Fin (N + 1))
    (hq : g q 0 ≤ -(9 * (1 / (N : ℝ)))) (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (heq : mPl (1 / (N : ℝ)) Γ (gridPt N q) (A q 3) (g q) x = mesa (1 / (N : ℝ)) Γ (gridPt N q) (A q) (g q) x) :
    mPl (1 / (N : ℝ)) Γ (gridPt N q) (A q 3) (g q) x < mesaMax N Γ A g x := by
  obtain ⟨hl, hl1, hΓl, hΓ, h3⟩ := basics H
  have hN' : (0 : ℝ) < N := by exact_mod_cast H.hN
  have s03 := selfA H q 0 3
  set ℓ := 1 / (N : ℝ) with hℓ
  by_cases hfar : ℓ ≤ dInf x (gridPt N q)
  · have := far H q x hx hfar
    have := F_ge H x hx
    linarith
  push Not at hfar
  have hu : |x 0 - gridPt N q 0| < ℓ := lt_of_le_of_lt (le_max_left _ _) hfar
  have hv : |x 1 - gridPt N q 1| < ℓ := lt_of_le_of_lt (le_max_right _ _) hfar
  have hPc : mPl ℓ Γ (gridPt N q) (A q 3) (g q) x ≤ mPc (gridPt N q) (A q 0) (g q) x := by
    rw [heq]; exact min_le_left _ _
  have hPt : mPl ℓ Γ (gridPt N q) (A q 3) (g q) x ≤ mPt ℓ Γ (gridPt N q) (A q 2) (g q) x := by
    rw [heq]; exact min_le_of_right_le (min_le_of_right_le (min_le_left _ _))
  have hPb : mPl ℓ Γ (gridPt N q) (A q 3) (g q) x ≤ mPb ℓ Γ (gridPt N q) (A q 4) (g q) x := by
    rw [heq]; exact min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_right _ _)))
  have hll : ℓ * ℓ ≤ 1 * ℓ := mul_le_mul_of_nonneg_right hl1 hl.le
  by_cases hfirst : (q.1 : ℕ) = 0
  · exfalso
    have hp0 : gridPt N q 0 = 0 := by rw [(gp N q).1, hfirst]; simp
    unfold mPl mPc at hPc
    rw [hp0] at hPc
    have := mul_nonneg hΓ.le (hx 0).1
    nlinarith
  have hpos : 1 ≤ (q.1 : ℕ) := Nat.one_le_iff_ne_zero.mpr hfirst
  have hlt : (q.1 : ℕ) - 1 < N + 1 := by have := q.1.2; omega
  set q' : Fin (N + 1) × Fin (N + 1) := (⟨(q.1 : ℕ) - 1, hlt⟩, q.2) with hq'
  have hp'0 : gridPt N q' 0 = gridPt N q 0 - ℓ := by
    rw [(gp N q').1, (gp N q).1, hℓ]
    show (((q.1 : ℕ) - 1 : ℕ) : ℝ) / N = _
    rw [Nat.cast_sub hpos]; push_cast; ring
  have hp'1 : gridPt N q' 1 = gridPt N q 1 := rfl
  have hadj : dInf (gridPt N q) (gridPt N q') ≤ ℓ := by
    simp only [dInf, hp'0, hp'1, sub_self, abs_zero]
    rw [show gridPt N q 0 - (gridPt N q 0 - ℓ) = ℓ by ring, abs_of_pos hl]
    exact max_le le_rfl hl.le
  have hg1 := H.h1 q q' hadj
  have hd0 : |g q' 0 - g q 0| ≤ ℓ := by
    rw [abs_sub_comm]; exact (le_max_left _ _).trans hg1
  have hd1 : |g q' 1 - g q 1| ≤ ℓ := by
    rw [abs_sub_comm]; exact (le_max_right _ _).trans hg1
  have hs : ∑ k, 2 * g q k * (gridPt N q' k - gridPt N q k) = -(2 * g q 0 * ℓ) := by
    rw [sum2, hp'0, hp'1]; ring
  have k : ∀ i j, -(ℓ ^ 2) ≤ A q' i - A q j + 2 * g q 0 * ℓ ∧ A q' i - A q j + 2 * g q 0 * ℓ ≤ ℓ ^ 2 :=
    fun i j => abs_le.mp (by have := H.h2 q q' hadj i j; rw [hs, sub_neg_eq_add] at this; exact this)
  have k00 := (k 0 0).1
  have k22 := (k 2 2).1
  have k44 := (k 4 4).1
  have k33 := (k 3 3).1
  have k13 := (k 1 3).1
  have hum : |x 0 - gridPt N q 0 + ℓ| ≤ 2 * ℓ := by
    rw [abs_lt] at hu; rw [abs_le]; constructor <;> linarith
  have pr0 := prodlb _ _ _ _ hum hd0
  have pr1 := prodlb _ _ _ _ hv.le hd1
  have hqℓ := mul_le_mul_of_nonneg_right hq hl.le
  have hsq : 0 < ℓ * ℓ := mul_pos hl hl
  refine lt_of_lt_of_le ?_ (Finset.le_sup' (fun q => mesa ℓ Γ (gridPt N q) (A q) (g q) x) (Finset.mem_univ q'))
  show _ < mesa ℓ Γ (gridPt N q') (A q') (g q') x
  unfold mesa
  refine lt_min ?_ (lt_min ?_ (lt_min ?_ (lt_min ?_ ?_)))
  · refine lt_of_le_of_lt hPc ?_
    unfold mPc; rw [hp'0, hp'1]
    linarith
  · unfold mPc mPl at hPc
    unfold mPr mPl; rw [hp'0, hp'1]
    linarith
  · refine lt_of_le_of_lt hPt ?_
    unfold mPt; rw [hp'0, hp'1]
    linarith
  · unfold mPl; rw [hp'0, hp'1]
    linarith
  · refine lt_of_le_of_lt hPb ?_
    unfold mPb; rw [hp'0, hp'1]
    linarith

theorem claim_t {N : ℕ} {Γ : ℝ} {A g} (H : Hyp N Γ A g) (q : Fin (N + 1) × Fin (N + 1))
    (hq : 9 * (1 / (N : ℝ)) ≤ g q 1) (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (heq : mPt (1 / (N : ℝ)) Γ (gridPt N q) (A q 2) (g q) x = mesa (1 / (N : ℝ)) Γ (gridPt N q) (A q) (g q) x) :
    mPt (1 / (N : ℝ)) Γ (gridPt N q) (A q 2) (g q) x < mesaMax N Γ A g x := by
  obtain ⟨hl, hl1, hΓl, hΓ, h3⟩ := basics H
  have hN' : (0 : ℝ) < N := by exact_mod_cast H.hN
  have s02 := selfA H q 0 2
  set ℓ := 1 / (N : ℝ) with hℓ
  by_cases hfar : ℓ ≤ dInf x (gridPt N q)
  · have := far H q x hx hfar
    have := F_ge H x hx
    linarith
  push Not at hfar
  have hu : |x 0 - gridPt N q 0| < ℓ := lt_of_le_of_lt (le_max_left _ _) hfar
  have hv : |x 1 - gridPt N q 1| < ℓ := lt_of_le_of_lt (le_max_right _ _) hfar
  have hPc : mPt ℓ Γ (gridPt N q) (A q 2) (g q) x ≤ mPc (gridPt N q) (A q 0) (g q) x := by
    rw [heq]; exact min_le_left _ _
  have hPr : mPt ℓ Γ (gridPt N q) (A q 2) (g q) x ≤ mPr ℓ Γ (gridPt N q) (A q 1) (g q) x := by
    rw [heq]; exact min_le_of_right_le (min_le_left _ _)
  have hPl : mPt ℓ Γ (gridPt N q) (A q 2) (g q) x ≤ mPl ℓ Γ (gridPt N q) (A q 3) (g q) x := by
    rw [heq]; exact min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))
  have hll : ℓ * ℓ ≤ 1 * ℓ := mul_le_mul_of_nonneg_right hl1 hl.le
  by_cases hlast : (q.2 : ℕ) = N
  · exfalso
    have hp1 : gridPt N q 1 = 1 := by rw [(gp N q).2, hlast]; exact div_self hN'.ne'
    have hx1 := (hx 1).2
    unfold mPt mPc at hPc
    rw [hp1] at hPc
    have := mul_nonneg hΓ.le (show 0 ≤ 1 - x 1 by linarith)
    nlinarith
  have hlt : (q.2 : ℕ) + 1 < N + 1 := by have := q.2.2; omega
  set q' : Fin (N + 1) × Fin (N + 1) := (q.1, ⟨(q.2 : ℕ) + 1, hlt⟩) with hq'
  have hp'1 : gridPt N q' 1 = gridPt N q 1 + ℓ := by
    rw [(gp N q').2, (gp N q).2, hℓ]
    show (((q.2 : ℕ) + 1 : ℕ) : ℝ) / N = _
    push_cast; ring
  have hp'0 : gridPt N q' 0 = gridPt N q 0 := rfl
  have hadj : dInf (gridPt N q) (gridPt N q') ≤ ℓ := by
    simp only [dInf, hp'0, hp'1, sub_self, abs_zero]
    rw [show gridPt N q 1 - (gridPt N q 1 + ℓ) = -ℓ by ring, abs_neg, abs_of_pos hl]
    exact max_le hl.le le_rfl
  have hg1 := H.h1 q q' hadj
  have hd0 : |g q' 0 - g q 0| ≤ ℓ := by
    rw [abs_sub_comm]; exact (le_max_left _ _).trans hg1
  have hd1 : |g q' 1 - g q 1| ≤ ℓ := by
    rw [abs_sub_comm]; exact (le_max_right _ _).trans hg1
  have hs : ∑ k, 2 * g q k * (gridPt N q' k - gridPt N q k) = 2 * g q 1 * ℓ := by
    rw [sum2, hp'0, hp'1]; ring
  have k : ∀ i j, -(ℓ ^ 2) ≤ A q' i - A q j - 2 * g q 1 * ℓ ∧ A q' i - A q j - 2 * g q 1 * ℓ ≤ ℓ ^ 2 :=
    fun i j => abs_le.mp (by have := H.h2 q q' hadj i j; rwa [hs] at this)
  have k00 := (k 0 0).1
  have k11 := (k 1 1).1
  have k22 := (k 2 2).1
  have k33 := (k 3 3).1
  have k42 := (k 4 2).1
  have hvm : |x 1 - gridPt N q 1 - ℓ| ≤ 2 * ℓ := by
    rw [abs_lt] at hv; rw [abs_le]; constructor <;> linarith
  have pr0 := prodlb _ _ _ _ hu.le hd0
  have pr1 := prodlb _ _ _ _ hvm hd1
  have hqℓ := mul_le_mul_of_nonneg_right hq hl.le
  have hsq : 0 < ℓ * ℓ := mul_pos hl hl
  refine lt_of_lt_of_le ?_ (Finset.le_sup' (fun q => mesa ℓ Γ (gridPt N q) (A q) (g q) x) (Finset.mem_univ q'))
  show _ < mesa ℓ Γ (gridPt N q') (A q') (g q') x
  unfold mesa
  refine lt_min ?_ (lt_min ?_ (lt_min ?_ (lt_min ?_ ?_)))
  · refine lt_of_le_of_lt hPc ?_
    unfold mPc; rw [hp'0, hp'1]
    linarith
  · refine lt_of_le_of_lt hPr ?_
    unfold mPr; rw [hp'0, hp'1]
    linarith
  · unfold mPt; rw [hp'0, hp'1]
    linarith
  · refine lt_of_le_of_lt hPl ?_
    unfold mPl; rw [hp'0, hp'1]
    linarith
  · unfold mPc mPt at hPc
    unfold mPb mPt; rw [hp'0, hp'1]
    linarith

theorem claim_b {N : ℕ} {Γ : ℝ} {A g} (H : Hyp N Γ A g) (q : Fin (N + 1) × Fin (N + 1))
    (hq : g q 1 ≤ -(9 * (1 / (N : ℝ)))) (x : Fin 2 → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (heq : mPb (1 / (N : ℝ)) Γ (gridPt N q) (A q 4) (g q) x = mesa (1 / (N : ℝ)) Γ (gridPt N q) (A q) (g q) x) :
    mPb (1 / (N : ℝ)) Γ (gridPt N q) (A q 4) (g q) x < mesaMax N Γ A g x := by
  obtain ⟨hl, hl1, hΓl, hΓ, h3⟩ := basics H
  have hN' : (0 : ℝ) < N := by exact_mod_cast H.hN
  have s04 := selfA H q 0 4
  set ℓ := 1 / (N : ℝ) with hℓ
  by_cases hfar : ℓ ≤ dInf x (gridPt N q)
  · have := far H q x hx hfar
    have := F_ge H x hx
    linarith
  push Not at hfar
  have hu : |x 0 - gridPt N q 0| < ℓ := lt_of_le_of_lt (le_max_left _ _) hfar
  have hv : |x 1 - gridPt N q 1| < ℓ := lt_of_le_of_lt (le_max_right _ _) hfar
  have hPc : mPb ℓ Γ (gridPt N q) (A q 4) (g q) x ≤ mPc (gridPt N q) (A q 0) (g q) x := by
    rw [heq]; exact min_le_left _ _
  have hPr : mPb ℓ Γ (gridPt N q) (A q 4) (g q) x ≤ mPr ℓ Γ (gridPt N q) (A q 1) (g q) x := by
    rw [heq]; exact min_le_of_right_le (min_le_left _ _)
  have hPl : mPb ℓ Γ (gridPt N q) (A q 4) (g q) x ≤ mPl ℓ Γ (gridPt N q) (A q 3) (g q) x := by
    rw [heq]; exact min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))
  have hll : ℓ * ℓ ≤ 1 * ℓ := mul_le_mul_of_nonneg_right hl1 hl.le
  by_cases hfirst : (q.2 : ℕ) = 0
  · exfalso
    have hp1 : gridPt N q 1 = 0 := by rw [(gp N q).2, hfirst]; simp
    unfold mPb mPc at hPc
    rw [hp1] at hPc
    have := mul_nonneg hΓ.le (hx 1).1
    nlinarith
  have hpos : 1 ≤ (q.2 : ℕ) := Nat.one_le_iff_ne_zero.mpr hfirst
  have hlt : (q.2 : ℕ) - 1 < N + 1 := by have := q.2.2; omega
  set q' : Fin (N + 1) × Fin (N + 1) := (q.1, ⟨(q.2 : ℕ) - 1, hlt⟩) with hq'
  have hp'1 : gridPt N q' 1 = gridPt N q 1 - ℓ := by
    rw [(gp N q').2, (gp N q).2, hℓ]
    show (((q.2 : ℕ) - 1 : ℕ) : ℝ) / N = _
    rw [Nat.cast_sub hpos]; push_cast; ring
  have hp'0 : gridPt N q' 0 = gridPt N q 0 := rfl
  have hadj : dInf (gridPt N q) (gridPt N q') ≤ ℓ := by
    simp only [dInf, hp'0, hp'1, sub_self, abs_zero]
    rw [show gridPt N q 1 - (gridPt N q 1 - ℓ) = ℓ by ring, abs_of_pos hl]
    exact max_le hl.le le_rfl
  have hg1 := H.h1 q q' hadj
  have hd0 : |g q' 0 - g q 0| ≤ ℓ := by
    rw [abs_sub_comm]; exact (le_max_left _ _).trans hg1
  have hd1 : |g q' 1 - g q 1| ≤ ℓ := by
    rw [abs_sub_comm]; exact (le_max_right _ _).trans hg1
  have hs : ∑ k, 2 * g q k * (gridPt N q' k - gridPt N q k) = -(2 * g q 1 * ℓ) := by
    rw [sum2, hp'0, hp'1]; ring
  have k : ∀ i j, -(ℓ ^ 2) ≤ A q' i - A q j + 2 * g q 1 * ℓ ∧ A q' i - A q j + 2 * g q 1 * ℓ ≤ ℓ ^ 2 :=
    fun i j => abs_le.mp (by have := H.h2 q q' hadj i j; rw [hs, sub_neg_eq_add] at this; exact this)
  have k00 := (k 0 0).1
  have k11 := (k 1 1).1
  have k24 := (k 2 4).1
  have k33 := (k 3 3).1
  have k44 := (k 4 4).1
  have hvm : |x 1 - gridPt N q 1 + ℓ| ≤ 2 * ℓ := by
    rw [abs_lt] at hv; rw [abs_le]; constructor <;> linarith
  have pr0 := prodlb _ _ _ _ hu.le hd0
  have pr1 := prodlb _ _ _ _ hvm hd1
  have hqℓ := mul_le_mul_of_nonneg_right hq hl.le
  have hsq : 0 < ℓ * ℓ := mul_pos hl hl
  refine lt_of_lt_of_le ?_ (Finset.le_sup' (fun q => mesa ℓ Γ (gridPt N q) (A q) (g q) x) (Finset.mem_univ q'))
  show _ < mesa ℓ Γ (gridPt N q') (A q') (g q') x
  unfold mesa
  refine lt_min ?_ (lt_min ?_ (lt_min ?_ (lt_min ?_ ?_)))
  · refine lt_of_le_of_lt hPc ?_
    unfold mPc; rw [hp'0, hp'1]
    linarith
  · refine lt_of_le_of_lt hPr ?_
    unfold mPr; rw [hp'0, hp'1]
    linarith
  · unfold mPc mPb at hPc
    unfold mPt mPb; rw [hp'0, hp'1]
    linarith
  · refine lt_of_le_of_lt hPl ?_
    unfold mPl; rw [hp'0, hp'1]
    linarith
  · unfold mPb; rw [hp'0, hp'1]
    linarith

theorem line_l (ℓ Γ : ℝ) (p : Fin 2 → ℝ) (A : Fin 5 → ℝ) (g x : Fin 2 → ℝ) (t f0 : ℝ) (hΓ : 0 < Γ) (ht : t ≤ 0)
    (hm : f0 ≤ mesa ℓ Γ p A g x) (hr : f0 - t * Γ ≤ mPl ℓ Γ p (A 3) g x) :
    f0 + t * g 0 ≤ mesa ℓ Γ p A g (x + t • Pi.single 0 1) := by
  have e0 : (x + t • (Pi.single 0 1 : Fin 2 → ℝ)) 0 = x 0 + t := by simp
  have e1 : (x + t • (Pi.single 0 1 : Fin 2 → ℝ)) 1 = x 1 := by simp
  simp only [mesa, le_min_iff] at hm ⊢
  obtain ⟨m1, m2, m3, m4, m5⟩ := hm
  unfold mPc mPr mPt mPl mPb at *
  rw [e0, e1]
  have := mul_nonneg (neg_nonneg.mpr ht) hΓ.le
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem line_t (ℓ Γ : ℝ) (p : Fin 2 → ℝ) (A : Fin 5 → ℝ) (g x : Fin 2 → ℝ) (t f0 : ℝ) (hΓ : 0 < Γ) (ht : 0 ≤ t)
    (hm : f0 ≤ mesa ℓ Γ p A g x) (hr : f0 + t * Γ ≤ mPt ℓ Γ p (A 2) g x) :
    f0 + t * g 1 ≤ mesa ℓ Γ p A g (x + t • Pi.single 1 1) := by
  have e0 : (x + t • (Pi.single 1 1 : Fin 2 → ℝ)) 0 = x 0 := by simp
  have e1 : (x + t • (Pi.single 1 1 : Fin 2 → ℝ)) 1 = x 1 + t := by simp
  simp only [mesa, le_min_iff] at hm ⊢
  obtain ⟨m1, m2, m3, m4, m5⟩ := hm
  unfold mPc mPr mPt mPl mPb at *
  rw [e0, e1]
  have := mul_nonneg ht hΓ.le
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem line_b (ℓ Γ : ℝ) (p : Fin 2 → ℝ) (A : Fin 5 → ℝ) (g x : Fin 2 → ℝ) (t f0 : ℝ) (hΓ : 0 < Γ) (ht : t ≤ 0)
    (hm : f0 ≤ mesa ℓ Γ p A g x) (hr : f0 - t * Γ ≤ mPb ℓ Γ p (A 4) g x) :
    f0 + t * g 1 ≤ mesa ℓ Γ p A g (x + t • Pi.single 1 1) := by
  have e0 : (x + t • (Pi.single 1 1 : Fin 2 → ℝ)) 0 = x 0 := by simp
  have e1 : (x + t • (Pi.single 1 1 : Fin 2 → ℝ)) 1 = x 1 + t := by simp
  simp only [mesa, le_min_iff] at hm ⊢
  obtain ⟨m1, m2, m3, m4, m5⟩ := hm
  unfold mPc mPr mPt mPl mPb at *
  rw [e0, e1]
  have := mul_nonneg (neg_nonneg.mpr ht) hΓ.le
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem nearest {N : ℕ} {Γ : ℝ} {A g} (H : Hyp N Γ A g) (q : Fin (N + 1) × Fin (N + 1)) (x : Fin 2 → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxq : dInf x (gridPt N q) ≤ 1 / (N : ℝ) / 2) :
    ∃ q₀, mesaMax N Γ A g x = mesa (1 / (N : ℝ)) Γ (gridPt N q₀) (A q₀) (g q₀) x ∧
      |g q₀ 0 - g q 0| ≤ 1 / (N : ℝ) ∧ |g q₀ 1 - g q 1| ≤ 1 / (N : ℝ) := by
  obtain ⟨q₀, -, hq₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun q => mesa (1 / (N : ℝ)) Γ (gridPt N q) (A q) (g q) x)
  have hfx : mesaMax N Γ A g x = mesa (1 / (N : ℝ)) Γ (gridPt N q₀) (A q₀) (g q₀) x := hq₀
  have hnear : dInf x (gridPt N q₀) < 1 / (N : ℝ) := by
    by_contra h
    push Not at h
    have := far H q₀ x hx h
    have := F_ge H x hx
    linarith
  have hadj := adj H q₀ q x hnear hxq
  exact ⟨q₀, hfx, (le_max_left _ _).trans (H.h1 q₀ q hadj), (le_max_right _ _).trans (H.h1 q₀ q hadj)⟩

theorem le_F {N : ℕ} {Γ : ℝ} {A g} (q₀ : Fin (N + 1) × Fin (N + 1)) (y : Fin 2 → ℝ) :
    mesa (1 / (N : ℝ)) Γ (gridPt N q₀) (A q₀) (g q₀) y ≤ mesaMax N Γ A g y := by
  unfold mesaMax; exact Finset.le_sup' (fun q => mesa (1 / (N : ℝ)) Γ (gridPt N q) (A q) (g q) y) (Finset.mem_univ q₀)

theorem bullet2 {N : ℕ} {Γ : ℝ} {A g} (H : Hyp N Γ A g) (q : Fin (N + 1) × Fin (N + 1)) (x : Fin 2 → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxq : dInf x (gridPt N q) ≤ 1 / (N : ℝ) / 2)
    (hd : DifferentiableAt ℝ (mesaMax N Γ A g) x) (hq : g q 0 ≤ -(10 * (1 / (N : ℝ)))) :
    fderiv ℝ (mesaMax N Γ A g) x (Pi.single 0 1) ≤ g q 0 + 1 / (N : ℝ) := by
  obtain ⟨hl, hl1, hΓl, hΓ, h3⟩ := basics H
  obtain ⟨q₀, hfx, hgg, -⟩ := nearest H q x hx hxq
  rw [abs_le] at hgg
  have hq9 : g q₀ 0 ≤ -(9 * (1 / (N : ℝ))) := by linarith
  have hP : mesaMax N Γ A g x < mPl (1 / (N : ℝ)) Γ (gridPt N q₀) (A q₀ 3) (g q₀) x := by
    by_contra h
    push Not at h
    have hle : mesa (1 / (N : ℝ)) Γ (gridPt N q₀) (A q₀) (g q₀) x ≤ mPl (1 / (N : ℝ)) Γ (gridPt N q₀) (A q₀ 3) (g q₀) x :=
      min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))
    have heq := le_antisymm (h.trans hfx.le) hle
    have := claim_l H q₀ hq9 x hx heq
    linarith
  set δ := (mPl (1 / (N : ℝ)) Γ (gridPt N q₀) (A q₀ 3) (g q₀) x - mesaMax N Γ A g x) / Γ with hδ
  have hδp : 0 < δ := div_pos (by linarith) hΓ
  have hT := (lineDeriv x (Pi.single 0 1) hd).tendsto_slope_zero_left
  have key : fderiv ℝ (mesaMax N Γ A g) x (Pi.single 0 1) ≤ g q₀ 0 := by
    refine le_of_tendsto hT (Filter.mem_of_superset (Ioo_mem_nhdsLT (neg_neg_of_pos hδp)) (fun t ht => ?_))
    obtain ⟨htδ, ht0⟩ := ht
    show t⁻¹ • (mesaMax N Γ A g (x + (0 + t) • Pi.single 0 1) - mesaMax N Γ A g (x + (0 : ℝ) • Pi.single 0 1)) ≤ g q₀ 0
    rw [zero_add, zero_smul, add_zero, smul_eq_mul, ← div_eq_inv_mul, div_le_iff_of_neg ht0]
    have hmt : -t < δ := by linarith
    have htΓ : -t * Γ < mPl (1 / (N : ℝ)) Γ (gridPt N q₀) (A q₀ 3) (g q₀) x - mesaMax N Γ A g x := by
      rw [hδ, lt_div_iff₀ hΓ] at hmt; linarith
    have hl1 := line_l (1 / (N : ℝ)) Γ (gridPt N q₀) (A q₀) (g q₀) x t (mesaMax N Γ A g x) hΓ ht0.le hfx.le (by linarith)
    have hl2 := le_F (A := A) (g := g) (Γ := Γ) q₀ (x + t • Pi.single 0 1)
    linarith
  linarith

theorem bullet3 {N : ℕ} {Γ : ℝ} {A g} (H : Hyp N Γ A g) (q : Fin (N + 1) × Fin (N + 1)) (x : Fin 2 → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxq : dInf x (gridPt N q) ≤ 1 / (N : ℝ) / 2)
    (hd : DifferentiableAt ℝ (mesaMax N Γ A g) x) (hq : 10 * (1 / (N : ℝ)) ≤ g q 1) :
    g q 1 - 1 / (N : ℝ) ≤ fderiv ℝ (mesaMax N Γ A g) x (Pi.single 1 1) := by
  obtain ⟨hl, hl1, hΓl, hΓ, h3⟩ := basics H
  obtain ⟨q₀, hfx, -, hgg⟩ := nearest H q x hx hxq
  rw [abs_le] at hgg
  have hq9 : 9 * (1 / (N : ℝ)) ≤ g q₀ 1 := by linarith
  have hP : mesaMax N Γ A g x < mPt (1 / (N : ℝ)) Γ (gridPt N q₀) (A q₀ 2) (g q₀) x := by
    by_contra h
    push Not at h
    have hle : mesa (1 / (N : ℝ)) Γ (gridPt N q₀) (A q₀) (g q₀) x ≤ mPt (1 / (N : ℝ)) Γ (gridPt N q₀) (A q₀ 2) (g q₀) x :=
      min_le_of_right_le (min_le_of_right_le (min_le_left _ _))
    have heq := le_antisymm (h.trans hfx.le) hle
    have := claim_t H q₀ hq9 x hx heq
    linarith
  set δ := (mPt (1 / (N : ℝ)) Γ (gridPt N q₀) (A q₀ 2) (g q₀) x - mesaMax N Γ A g x) / Γ with hδ
  have hδp : 0 < δ := div_pos (by linarith) hΓ
  have hT := (lineDeriv x (Pi.single 1 1) hd).tendsto_slope_zero_right
  have key : g q₀ 1 ≤ fderiv ℝ (mesaMax N Γ A g) x (Pi.single 1 1) := by
    refine ge_of_tendsto hT (Filter.mem_of_superset (Ioo_mem_nhdsGT hδp) (fun t ht => ?_))
    obtain ⟨ht0, htδ⟩ := ht
    show g q₀ 1 ≤ t⁻¹ • (mesaMax N Γ A g (x + (0 + t) • Pi.single 1 1) - mesaMax N Γ A g (x + (0 : ℝ) • Pi.single 1 1))
    rw [zero_add, zero_smul, add_zero, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ ht0]
    have htΓ : t * Γ < mPt (1 / (N : ℝ)) Γ (gridPt N q₀) (A q₀ 2) (g q₀) x - mesaMax N Γ A g x := by
      rw [hδ, lt_div_iff₀ hΓ] at htδ; linarith
    have hl1 := line_t (1 / (N : ℝ)) Γ (gridPt N q₀) (A q₀) (g q₀) x t (mesaMax N Γ A g x) hΓ ht0.le hfx.le (by linarith)
    have hl2 := le_F (A := A) (g := g) (Γ := Γ) q₀ (x + t • Pi.single 1 1)
    linarith
  linarith

theorem bullet4 {N : ℕ} {Γ : ℝ} {A g} (H : Hyp N Γ A g) (q : Fin (N + 1) × Fin (N + 1)) (x : Fin 2 → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxq : dInf x (gridPt N q) ≤ 1 / (N : ℝ) / 2)
    (hd : DifferentiableAt ℝ (mesaMax N Γ A g) x) (hq : g q 1 ≤ -(10 * (1 / (N : ℝ)))) :
    fderiv ℝ (mesaMax N Γ A g) x (Pi.single 1 1) ≤ g q 1 + 1 / (N : ℝ) := by
  obtain ⟨hl, hl1, hΓl, hΓ, h3⟩ := basics H
  obtain ⟨q₀, hfx, -, hgg⟩ := nearest H q x hx hxq
  rw [abs_le] at hgg
  have hq9 : g q₀ 1 ≤ -(9 * (1 / (N : ℝ))) := by linarith
  have hP : mesaMax N Γ A g x < mPb (1 / (N : ℝ)) Γ (gridPt N q₀) (A q₀ 4) (g q₀) x := by
    by_contra h
    push Not at h
    have hle : mesa (1 / (N : ℝ)) Γ (gridPt N q₀) (A q₀) (g q₀) x ≤ mPb (1 / (N : ℝ)) Γ (gridPt N q₀) (A q₀ 4) (g q₀) x :=
      min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_right _ _)))
    have heq := le_antisymm (h.trans hfx.le) hle
    have := claim_b H q₀ hq9 x hx heq
    linarith
  set δ := (mPb (1 / (N : ℝ)) Γ (gridPt N q₀) (A q₀ 4) (g q₀) x - mesaMax N Γ A g x) / Γ with hδ
  have hδp : 0 < δ := div_pos (by linarith) hΓ
  have hT := (lineDeriv x (Pi.single 1 1) hd).tendsto_slope_zero_left
  have key : fderiv ℝ (mesaMax N Γ A g) x (Pi.single 1 1) ≤ g q₀ 1 := by
    refine le_of_tendsto hT (Filter.mem_of_superset (Ioo_mem_nhdsLT (neg_neg_of_pos hδp)) (fun t ht => ?_))
    obtain ⟨htδ, ht0⟩ := ht
    show t⁻¹ • (mesaMax N Γ A g (x + (0 + t) • Pi.single 1 1) - mesaMax N Γ A g (x + (0 : ℝ) • Pi.single 1 1)) ≤ g q₀ 1
    rw [zero_add, zero_smul, add_zero, smul_eq_mul, ← div_eq_inv_mul, div_le_iff_of_neg ht0]
    have hmt : -t < δ := by linarith
    have htΓ : -t * Γ < mPb (1 / (N : ℝ)) Γ (gridPt N q₀) (A q₀ 4) (g q₀) x - mesaMax N Γ A g x := by
      rw [hδ, lt_div_iff₀ hΓ] at hmt; linarith
    have hl1 := line_b (1 / (N : ℝ)) Γ (gridPt N q₀) (A q₀) (g q₀) x t (mesaMax N Γ A g x) hΓ ht0.le hfx.le (by linarith)
    have hl2 := le_F (A := A) (g := g) (Γ := Γ) q₀ (x + t • Pi.single 1 1)
    linarith
  linarith

theorem lineDerivφ (φ : (Fin 2 → ℝ) → ℝ) (x e : Fin 2 → ℝ) (hd : DifferentiableAt ℝ φ x) :
    HasDerivAt (fun t : ℝ => φ (x + t • e)) (fderiv ℝ φ x e) 0 := by
  have hlin : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    have := ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    rw [one_smul] at this
    exact this
  have h2 : HasFDerivAt φ (fderiv ℝ φ x) ((fun t : ℝ => x + t • e) 0) := by
    simp only [zero_smul, add_zero]; exact hd.hasFDerivAt
  exact h2.comp_hasDerivAt (0 : ℝ) hlin

theorem shift_le (ℓ Γ : ℝ) (p : Fin 2 → ℝ) (A : Fin 5 → ℝ) (g x : Fin 2 → ℝ) (t : ℝ) (j : Fin 2)
    (hΓ : 0 < Γ) (hg : ∀ i, |g i| ≤ 1) :
    mesa ℓ Γ p A g (x + t • Pi.single j 1) ≤ mesa ℓ Γ p A g x + |t| * (Γ + 1) := by
  have b0 : |t * g 0| ≤ |t| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg t) (hg 0)
  have b1 : |t * g 1| ≤ |t| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg t) (hg 1)
  have bΓ : |t * Γ| = |t| * Γ := by rw [abs_mul, abs_of_pos hΓ]
  rw [abs_le] at b0 b1
  have c0 := neg_abs_le (t * Γ)
  have c1 := le_abs_self (t * Γ)
  have ht := abs_nonneg t
  rw [← sub_le_iff_le_add]
  simp only [mesa]
  fin_cases j
  · have e0 : (x + t • (Pi.single 0 1 : Fin 2 → ℝ)) 0 = x 0 + t := by simp
    have e1 : (x + t • (Pi.single 0 1 : Fin 2 → ℝ)) 1 = x 1 := by simp
    simp only [Fin.zero_eta, Fin.isValue]
    refine le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ ?_)))
    · refine (sub_le_sub_right (min_le_left _ _) _).trans ?_
      unfold mPc; rw [e0, e1]; nlinarith
    · refine (sub_le_sub_right (min_le_of_right_le (min_le_left _ _)) _).trans ?_
      unfold mPr; rw [e0, e1]; nlinarith
    · refine (sub_le_sub_right (min_le_of_right_le (min_le_of_right_le (min_le_left _ _))) _).trans ?_
      unfold mPt; rw [e0, e1]; nlinarith
    · refine (sub_le_sub_right (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))) _).trans ?_
      unfold mPl; rw [e0, e1]; nlinarith
    · refine (sub_le_sub_right (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_right _ _)))) _).trans ?_
      unfold mPb; rw [e0, e1]; nlinarith
  · have e0 : (x + t • (Pi.single 1 1 : Fin 2 → ℝ)) 0 = x 0 := by simp
    have e1 : (x + t • (Pi.single 1 1 : Fin 2 → ℝ)) 1 = x 1 + t := by simp
    simp only [Fin.mk_one, Fin.isValue]
    refine le_min ?_ (le_min ?_ (le_min ?_ (le_min ?_ ?_)))
    · refine (sub_le_sub_right (min_le_left _ _) _).trans ?_
      unfold mPc; rw [e0, e1]; nlinarith
    · refine (sub_le_sub_right (min_le_of_right_le (min_le_left _ _)) _).trans ?_
      unfold mPr; rw [e0, e1]; nlinarith
    · refine (sub_le_sub_right (min_le_of_right_le (min_le_of_right_le (min_le_left _ _))) _).trans ?_
      unfold mPt; rw [e0, e1]; nlinarith
    · refine (sub_le_sub_right (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))) _).trans ?_
      unfold mPl; rw [e0, e1]; nlinarith
    · refine (sub_le_sub_right (min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_right _ _)))) _).trans ?_
      unfold mPb; rw [e0, e1]; nlinarith

theorem act_r (ℓ Γ : ℝ) (p : Fin 2 → ℝ) (A : Fin 5 → ℝ) (g x : Fin 2 → ℝ) (t : ℝ) (hΓ : 0 < Γ) (ht : t ≤ 0)
    (hpr : mesa ℓ Γ p A g x < mPr ℓ Γ p (A 1) g x) :
    mesa ℓ Γ p A g (x + t • Pi.single 0 1) ≤ mesa ℓ Γ p A g x + t * g 0 := by
  have e0 : (x + t • (Pi.single 0 1 : Fin 2 → ℝ)) 0 = x 0 + t := by simp
  have e1 : (x + t • (Pi.single 0 1 : Fin 2 → ℝ)) 1 = x 1 := by simp
  have c1 : mesa ℓ Γ p A g (x + t • Pi.single 0 1) ≤ mPc p (A 0) g (x + t • Pi.single 0 1) := min_le_left _ _
  have c3 : mesa ℓ Γ p A g (x + t • Pi.single 0 1) ≤ mPt ℓ Γ p (A 2) g (x + t • Pi.single 0 1) :=
    min_le_of_right_le (min_le_of_right_le (min_le_left _ _))
  have c4 : mesa ℓ Γ p A g (x + t • Pi.single 0 1) ≤ mPl ℓ Γ p (A 3) g (x + t • Pi.single 0 1) :=
    min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))
  have c5 : mesa ℓ Γ p A g (x + t • Pi.single 0 1) ≤ mPb ℓ Γ p (A 4) g (x + t • Pi.single 0 1) :=
    min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_right _ _)))
  have hx : mesa ℓ Γ p A g x = min (mPr ℓ Γ p (A 1) g x) (min (mPc p (A 0) g x)
      (min (mPt ℓ Γ p (A 2) g x) (min (mPl ℓ Γ p (A 3) g x) (mPb ℓ Γ p (A 4) g x)))) := min_left_comm _ _ _
  rw [hx] at hpr ⊢
  have hm := (min_lt_iff.mp hpr).resolve_left (lt_irrefl _)
  rw [min_eq_right hm.le]
  have := mul_nonpos_of_nonpos_of_nonneg ht hΓ.le
  unfold mPc at c1
  unfold mPt at c3
  unfold mPl at c4
  unfold mPb at c5
  rw [e0, e1] at c1 c3 c4 c5
  rw [← sub_le_iff_le_add]
  unfold mPc mPt mPl mPb
  refine le_min ?_ (le_min ?_ (le_min ?_ ?_)) <;> linarith

theorem inside1 {N : ℕ} {Γ : ℝ} {A g} (H : Hyp N Γ A g) (q : Fin (N + 1) × Fin (N + 1)) (x : Fin 2 → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxq : dInf x (gridPt N q) ≤ 1 / (N : ℝ) / 2) (hx0 : 0 < x 0)
    (φ : (Fin 2 → ℝ) → ℝ) (hφ : ∀ y : Fin 2 → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) → φ y = mesaMax N Γ A g y)
    (hd : DifferentiableAt ℝ φ x) (hq : 10 * (1 / (N : ℝ)) ≤ g q 0) :
    g q 0 - 1 / (N : ℝ) ≤ fderiv ℝ φ x (Pi.single 0 1) := by
  obtain ⟨hl, hl1, hΓl, hΓ, h3⟩ := basics H
  set F := mesaMax N Γ A g with hF
  have hgb : ∀ q' i, |g q' i| ≤ 1 := fun q' i => abs_le.mpr ⟨by linarith [(H.hg q' i).1], by linarith [(H.hg q' i).2]⟩
  set r : Fin (N + 1) × Fin (N + 1) → ℝ := fun q' =>
    if mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x < F x then
      F x - mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x else 1 with hr
  have hrpos : ∀ q', 0 < r q' := by
    intro q'; simp only [hr]; split_ifs with h
    · linarith
    · exact one_pos
  set η := Finset.univ.inf' Finset.univ_nonempty r with hη
  have hηpos : 0 < η := (Finset.lt_inf'_iff _).mpr (fun q' _ => hrpos q')
  set t₀ := min (η / (Γ + 2)) (x 0) with ht₀
  have ht₀pos : 0 < t₀ := lt_min (div_pos hηpos (by linarith)) hx0
  have bound : ∀ t, -t₀ < t → t ≤ 0 → F (x + t • Pi.single 0 1) ≤ F x + t * (g q 0 - 1 / (N : ℝ)) := by
    intro t ht1 ht2
    show mesaMax N Γ A g (x + t • Pi.single 0 1) ≤ _
    unfold mesaMax
    refine Finset.sup'_le _ _ (fun q' _ => ?_)
    have hle : mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x ≤ F x := le_F q' x
    by_cases hlt : mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x < F x
    · have hrq : η ≤ r q' := Finset.inf'_le _ (Finset.mem_univ q')
      have hrq' : r q' = F x - mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x := by simp only [hr, if_pos hlt]
      have hs := shift_le (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x t 0 hΓ (hgb q')
      rw [abs_of_nonpos ht2] at hs
      have h1 : -t < η / (Γ + 2) := lt_of_lt_of_le (by linarith) (min_le_left _ _)
      rw [lt_div_iff₀ (by linarith)] at h1
      have h2 : g q 0 - 1 / (N : ℝ) ≤ 1 := by linarith [(H.hg q 0).2]
      have h3' := mul_le_mul_of_nonpos_left h2 ht2
      nlinarith
    · have heq : mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x = F x := le_antisymm hle (not_lt.mp hlt)
      have hnear : dInf x (gridPt N q') < 1 / (N : ℝ) := by
        by_contra h
        push Not at h
        have := far H q' x hx h
        have := F_ge H x hx
        linarith
      have hadj := adj H q' q x hnear hxq
      have hgg : |g q' 0 - g q 0| ≤ 1 / (N : ℝ) := (le_max_left _ _).trans (H.h1 q' q hadj)
      rw [abs_le] at hgg
      have hq9 : 9 * (1 / (N : ℝ)) ≤ g q' 0 := by linarith
      have hP : mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x < mPr (1 / (N : ℝ)) Γ (gridPt N q') (A q' 1) (g q') x := by
        by_contra h
        push Not at h
        have hle2 : mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x ≤ mPr (1 / (N : ℝ)) Γ (gridPt N q') (A q' 1) (g q') x :=
          min_le_of_right_le (min_le_left _ _)
        have := claim H q' hq9 x hx (le_antisymm hle2 h).symm
        linarith
      have ha := act_r (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x t hΓ ht2 hP
      have h4 := mul_le_mul_of_nonpos_left (show g q 0 - 1 / (N : ℝ) ≤ g q' 0 by linarith) ht2
      linarith
  have hT := (lineDerivφ φ x (Pi.single 0 1) hd).tendsto_slope_zero_left
  refine ge_of_tendsto hT (Filter.mem_of_superset (Ioo_mem_nhdsLT (neg_neg_of_pos ht₀pos)) (fun t ht => ?_))
  obtain ⟨ht1, ht2⟩ := ht
  show g q 0 - 1 / (N : ℝ) ≤ t⁻¹ • (φ (x + (0 + t) • Pi.single 0 1) - φ (x + (0 : ℝ) • Pi.single 0 1))
  rw [zero_add, zero_smul, add_zero, smul_eq_mul, ← div_eq_inv_mul, le_div_iff_of_neg ht2]
  have hin : ∀ i, 0 ≤ (x + t • (Pi.single 0 1 : Fin 2 → ℝ)) i ∧ (x + t • (Pi.single 0 1 : Fin 2 → ℝ)) i ≤ 1 := by
    intro i
    have hxt : -x 0 < t := lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht1
    fin_cases i
    · simp; constructor <;> linarith [(hx 0).2]
    · simp; exact hx 1
  rw [hφ _ hin, hφ x hx]
  have := bound t ht1 ht2.le
  linarith


theorem mesa_choice (ℓ Γ : ℝ) (p : Fin 2 → ℝ) (A : Fin 5 → ℝ) (g x : Fin 2 → ℝ) :
    mesa ℓ Γ p A g x = mPc p (A 0) g x ∨ mesa ℓ Γ p A g x = mPr ℓ Γ p (A 1) g x ∨
    mesa ℓ Γ p A g x = mPt ℓ Γ p (A 2) g x ∨ mesa ℓ Γ p A g x = mPl ℓ Γ p (A 3) g x ∨
    mesa ℓ Γ p A g x = mPb ℓ Γ p (A 4) g x := by
  unfold mesa
  rcases min_choice (mPc p (A 0) g x) (min (mPr ℓ Γ p (A 1) g x) (min (mPt ℓ Γ p (A 2) g x)
      (min (mPl ℓ Γ p (A 3) g x) (mPb ℓ Γ p (A 4) g x)))) with h | h
  · exact Or.inl h
  rw [h]
  rcases min_choice (mPr ℓ Γ p (A 1) g x) (min (mPt ℓ Γ p (A 2) g x)
      (min (mPl ℓ Γ p (A 3) g x) (mPb ℓ Γ p (A 4) g x))) with h | h
  · exact Or.inr (Or.inl h)
  rw [h]
  rcases min_choice (mPt ℓ Γ p (A 2) g x) (min (mPl ℓ Γ p (A 3) g x) (mPb ℓ Γ p (A 4) g x)) with h | h
  · exact Or.inr (Or.inr (Or.inl h))
  rw [h]
  rcases min_choice (mPl ℓ Γ p (A 3) g x) (mPb ℓ Γ p (A 4) g x) with h | h
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

theorem mesa_le5 (ℓ Γ : ℝ) (p : Fin 2 → ℝ) (A : Fin 5 → ℝ) (g y : Fin 2 → ℝ) :
    mesa ℓ Γ p A g y ≤ mPc p (A 0) g y ∧ mesa ℓ Γ p A g y ≤ mPr ℓ Γ p (A 1) g y ∧
    mesa ℓ Γ p A g y ≤ mPt ℓ Γ p (A 2) g y ∧ mesa ℓ Γ p A g y ≤ mPl ℓ Γ p (A 3) g y ∧
    mesa ℓ Γ p A g y ≤ mPb ℓ Γ p (A 4) g y :=
  ⟨min_le_left _ _, min_le_of_right_le (min_le_left _ _), min_le_of_right_le (min_le_of_right_le (min_le_left _ _)),
    min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _))),
    min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_right _ _)))⟩

theorem act_l (ℓ Γ : ℝ) (p : Fin 2 → ℝ) (A : Fin 5 → ℝ) (g x : Fin 2 → ℝ) (t : ℝ) (hΓ : 0 < Γ) (ht : 0 ≤ t)
    (hpr : mesa ℓ Γ p A g x < mPl ℓ Γ p (A 3) g x) :
    mesa ℓ Γ p A g (x + t • Pi.single 0 1) ≤ mesa ℓ Γ p A g x + t * g 0 := by
  have e0 : (x + t • (Pi.single 0 1 : Fin 2 → ℝ)) 0 = x 0 + t := by simp
  have e1 : (x + t • (Pi.single 0 1 : Fin 2 → ℝ)) 1 = x 1 := by simp
  obtain ⟨c1, c2, c3, c4, c5⟩ := mesa_le5 ℓ Γ p A g (x + t • Pi.single 0 1)
  unfold mPc at c1; unfold mPr at c2; unfold mPt at c3; unfold mPl at c4; unfold mPb at c5
  rw [e0, e1] at c1 c2 c3 c4 c5
  have := mul_nonneg ht hΓ.le
  rcases mesa_choice ℓ Γ p A g x with h | h | h | h | h <;> rw [h] at hpr ⊢
  · unfold mPc; linarith
  · unfold mPr; linarith
  · unfold mPt; linarith
  · exact absurd hpr (lt_irrefl _)
  · unfold mPb; linarith

theorem act_t (ℓ Γ : ℝ) (p : Fin 2 → ℝ) (A : Fin 5 → ℝ) (g x : Fin 2 → ℝ) (t : ℝ) (hΓ : 0 < Γ) (ht : t ≤ 0)
    (hpr : mesa ℓ Γ p A g x < mPt ℓ Γ p (A 2) g x) :
    mesa ℓ Γ p A g (x + t • Pi.single 1 1) ≤ mesa ℓ Γ p A g x + t * g 1 := by
  have e0 : (x + t • (Pi.single 1 1 : Fin 2 → ℝ)) 0 = x 0 := by simp
  have e1 : (x + t • (Pi.single 1 1 : Fin 2 → ℝ)) 1 = x 1 + t := by simp
  obtain ⟨c1, c2, c3, c4, c5⟩ := mesa_le5 ℓ Γ p A g (x + t • Pi.single 1 1)
  unfold mPc at c1; unfold mPr at c2; unfold mPt at c3; unfold mPl at c4; unfold mPb at c5
  rw [e0, e1] at c1 c2 c3 c4 c5
  have := mul_nonpos_of_nonpos_of_nonneg ht hΓ.le
  rcases mesa_choice ℓ Γ p A g x with h | h | h | h | h <;> rw [h] at hpr ⊢
  · unfold mPc; linarith
  · unfold mPr; linarith
  · exact absurd hpr (lt_irrefl _)
  · unfold mPl; linarith
  · unfold mPb; linarith

theorem act_b (ℓ Γ : ℝ) (p : Fin 2 → ℝ) (A : Fin 5 → ℝ) (g x : Fin 2 → ℝ) (t : ℝ) (hΓ : 0 < Γ) (ht : 0 ≤ t)
    (hpr : mesa ℓ Γ p A g x < mPb ℓ Γ p (A 4) g x) :
    mesa ℓ Γ p A g (x + t • Pi.single 1 1) ≤ mesa ℓ Γ p A g x + t * g 1 := by
  have e0 : (x + t • (Pi.single 1 1 : Fin 2 → ℝ)) 0 = x 0 := by simp
  have e1 : (x + t • (Pi.single 1 1 : Fin 2 → ℝ)) 1 = x 1 + t := by simp
  obtain ⟨c1, c2, c3, c4, c5⟩ := mesa_le5 ℓ Γ p A g (x + t • Pi.single 1 1)
  unfold mPc at c1; unfold mPr at c2; unfold mPt at c3; unfold mPl at c4; unfold mPb at c5
  rw [e0, e1] at c1 c2 c3 c4 c5
  have := mul_nonneg ht hΓ.le
  rcases mesa_choice ℓ Γ p A g x with h | h | h | h | h <;> rw [h] at hpr ⊢
  · unfold mPc; linarith
  · unfold mPr; linarith
  · unfold mPt; linarith
  · unfold mPl; linarith
  · exact absurd hpr (lt_irrefl _)

theorem inside2 {N : ℕ} {Γ : ℝ} {A g} (H : Hyp N Γ A g) (q : Fin (N + 1) × Fin (N + 1)) (x : Fin 2 → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxq : dInf x (gridPt N q) ≤ 1 / (N : ℝ) / 2) (hx0 : x 0 < 1)
    (φ : (Fin 2 → ℝ) → ℝ) (hφ : ∀ y : Fin 2 → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) → φ y = mesaMax N Γ A g y)
    (hd : DifferentiableAt ℝ φ x) (hq : g q 0 ≤ -(10 * (1 / (N : ℝ)))) :
    fderiv ℝ φ x (Pi.single 0 1) ≤ g q 0 + 1 / (N : ℝ) := by
  obtain ⟨hl, hl1, hΓl, hΓ, h3⟩ := basics H
  set F := mesaMax N Γ A g with hF
  have hgb : ∀ q' i, |g q' i| ≤ 1 := fun q' i => abs_le.mpr ⟨by linarith [(H.hg q' i).1], by linarith [(H.hg q' i).2]⟩
  set r : Fin (N + 1) × Fin (N + 1) → ℝ := fun q' =>
    if mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x < F x then
      F x - mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x else 1 with hr
  have hrpos : ∀ q', 0 < r q' := by
    intro q'; simp only [hr]; split_ifs with h
    · linarith
    · exact one_pos
  set η := Finset.univ.inf' Finset.univ_nonempty r with hη
  have hηpos : 0 < η := (Finset.lt_inf'_iff _).mpr (fun q' _ => hrpos q')
  set t₀ := min (η / (Γ + 2)) (1 - x 0) with ht₀
  have ht₀pos : 0 < t₀ := lt_min (div_pos hηpos (by linarith)) (by linarith)
  have bound : ∀ t, 0 ≤ t → t < t₀ → F (x + t • Pi.single 0 1) ≤ F x + t * (g q 0 + 1 / (N : ℝ)) := by
    intro t ht2 ht1
    show mesaMax N Γ A g (x + t • Pi.single 0 1) ≤ _
    unfold mesaMax
    refine Finset.sup'_le _ _ (fun q' _ => ?_)
    have hle : mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x ≤ F x := le_F q' x
    by_cases hlt : mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x < F x
    · have hrq : η ≤ r q' := Finset.inf'_le _ (Finset.mem_univ q')
      have hrq' : r q' = F x - mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x := by simp only [hr, if_pos hlt]
      have hs := shift_le (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x t 0 hΓ (hgb q')
      rw [abs_of_nonneg ht2] at hs
      have h1 : t < η / (Γ + 2) := lt_of_lt_of_le ht1 (min_le_left _ _)
      rw [lt_div_iff₀ (by linarith)] at h1
      have h2 : -1 ≤ g q 0 + 1 / (N : ℝ) := by linarith [(H.hg q 0).1]
      have h3' := mul_le_mul_of_nonneg_left h2 ht2
      nlinarith
    · have heq : mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x = F x := le_antisymm hle (not_lt.mp hlt)
      have hnear : dInf x (gridPt N q') < 1 / (N : ℝ) := by
        by_contra h
        push Not at h
        have := far H q' x hx h
        have := F_ge H x hx
        linarith
      have hadj := adj H q' q x hnear hxq
      have hgg : |g q' 0 - g q 0| ≤ 1 / (N : ℝ) := (le_max_left _ _).trans (H.h1 q' q hadj)
      rw [abs_le] at hgg
      have hq9 : g q' 0 ≤ -(9 * (1 / (N : ℝ))) := by linarith
      have hP : mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x < mPl (1 / (N : ℝ)) Γ (gridPt N q') (A q' 3) (g q') x := by
        by_contra h
        push Not at h
        have hle2 : mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x ≤ mPl (1 / (N : ℝ)) Γ (gridPt N q') (A q' 3) (g q') x :=
          min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_left _ _)))
        have := claim_l H q' hq9 x hx (le_antisymm hle2 h).symm
        linarith
      have ha := act_l (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x t hΓ ht2 hP
      have h4 := mul_le_mul_of_nonneg_left (show g q' 0 ≤ g q 0 + 1 / (N : ℝ) by linarith) ht2
      linarith
  have hT := (lineDerivφ φ x (Pi.single 0 1) hd).tendsto_slope_zero_right
  refine le_of_tendsto hT (Filter.mem_of_superset (Ioo_mem_nhdsGT ht₀pos) (fun t ht => ?_))
  obtain ⟨ht2, ht1⟩ := ht
  show t⁻¹ • (φ (x + (0 + t) • Pi.single 0 1) - φ (x + (0 : ℝ) • Pi.single 0 1)) ≤ g q 0 + 1 / (N : ℝ)
  rw [zero_add, zero_smul, add_zero, smul_eq_mul, ← div_eq_inv_mul, div_le_iff₀ ht2]
  have hin : ∀ i, 0 ≤ (x + t • (Pi.single 0 1 : Fin 2 → ℝ)) i ∧ (x + t • (Pi.single 0 1 : Fin 2 → ℝ)) i ≤ 1 := by
    intro i
    have hxt : t < 1 - x 0 := lt_of_lt_of_le ht1 (min_le_right _ _)
    fin_cases i
    · simp; constructor <;> linarith [(hx 0).1]
    · simp; exact hx 1
  rw [hφ _ hin, hφ x hx]
  have := bound t ht2.le ht1
  linarith

theorem inside3 {N : ℕ} {Γ : ℝ} {A g} (H : Hyp N Γ A g) (q : Fin (N + 1) × Fin (N + 1)) (x : Fin 2 → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxq : dInf x (gridPt N q) ≤ 1 / (N : ℝ) / 2) (hx0 : 0 < x 1)
    (φ : (Fin 2 → ℝ) → ℝ) (hφ : ∀ y : Fin 2 → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) → φ y = mesaMax N Γ A g y)
    (hd : DifferentiableAt ℝ φ x) (hq : 10 * (1 / (N : ℝ)) ≤ g q 1) :
    g q 1 - 1 / (N : ℝ) ≤ fderiv ℝ φ x (Pi.single 1 1) := by
  obtain ⟨hl, hl1, hΓl, hΓ, h3⟩ := basics H
  set F := mesaMax N Γ A g with hF
  have hgb : ∀ q' i, |g q' i| ≤ 1 := fun q' i => abs_le.mpr ⟨by linarith [(H.hg q' i).1], by linarith [(H.hg q' i).2]⟩
  set r : Fin (N + 1) × Fin (N + 1) → ℝ := fun q' =>
    if mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x < F x then
      F x - mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x else 1 with hr
  have hrpos : ∀ q', 0 < r q' := by
    intro q'; simp only [hr]; split_ifs with h
    · linarith
    · exact one_pos
  set η := Finset.univ.inf' Finset.univ_nonempty r with hη
  have hηpos : 0 < η := (Finset.lt_inf'_iff _).mpr (fun q' _ => hrpos q')
  set t₀ := min (η / (Γ + 2)) (x 1) with ht₀
  have ht₀pos : 0 < t₀ := lt_min (div_pos hηpos (by linarith)) hx0
  have bound : ∀ t, -t₀ < t → t ≤ 0 → F (x + t • Pi.single 1 1) ≤ F x + t * (g q 1 - 1 / (N : ℝ)) := by
    intro t ht1 ht2
    show mesaMax N Γ A g (x + t • Pi.single 1 1) ≤ _
    unfold mesaMax
    refine Finset.sup'_le _ _ (fun q' _ => ?_)
    have hle : mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x ≤ F x := le_F q' x
    by_cases hlt : mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x < F x
    · have hrq : η ≤ r q' := Finset.inf'_le _ (Finset.mem_univ q')
      have hrq' : r q' = F x - mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x := by simp only [hr, if_pos hlt]
      have hs := shift_le (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x t 1 hΓ (hgb q')
      rw [abs_of_nonpos ht2] at hs
      have h1 : -t < η / (Γ + 2) := lt_of_lt_of_le (by linarith) (min_le_left _ _)
      rw [lt_div_iff₀ (by linarith)] at h1
      have h2 : g q 1 - 1 / (N : ℝ) ≤ 1 := by linarith [(H.hg q 1).2]
      have h3' := mul_le_mul_of_nonpos_left h2 ht2
      nlinarith
    · have heq : mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x = F x := le_antisymm hle (not_lt.mp hlt)
      have hnear : dInf x (gridPt N q') < 1 / (N : ℝ) := by
        by_contra h
        push Not at h
        have := far H q' x hx h
        have := F_ge H x hx
        linarith
      have hadj := adj H q' q x hnear hxq
      have hgg : |g q' 1 - g q 1| ≤ 1 / (N : ℝ) := (le_max_right _ _).trans (H.h1 q' q hadj)
      rw [abs_le] at hgg
      have hq9 : 9 * (1 / (N : ℝ)) ≤ g q' 1 := by linarith
      have hP : mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x < mPt (1 / (N : ℝ)) Γ (gridPt N q') (A q' 2) (g q') x := by
        by_contra h
        push Not at h
        have hle2 : mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x ≤ mPt (1 / (N : ℝ)) Γ (gridPt N q') (A q' 2) (g q') x :=
          min_le_of_right_le (min_le_of_right_le (min_le_left _ _))
        have := claim_t H q' hq9 x hx (le_antisymm hle2 h).symm
        linarith
      have ha := act_t (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x t hΓ ht2 hP
      have h4 := mul_le_mul_of_nonpos_left (show g q 1 - 1 / (N : ℝ) ≤ g q' 1 by linarith) ht2
      linarith
  have hT := (lineDerivφ φ x (Pi.single 1 1) hd).tendsto_slope_zero_left
  refine ge_of_tendsto hT (Filter.mem_of_superset (Ioo_mem_nhdsLT (neg_neg_of_pos ht₀pos)) (fun t ht => ?_))
  obtain ⟨ht1, ht2⟩ := ht
  show g q 1 - 1 / (N : ℝ) ≤ t⁻¹ • (φ (x + (0 + t) • Pi.single 1 1) - φ (x + (0 : ℝ) • Pi.single 1 1))
  rw [zero_add, zero_smul, add_zero, smul_eq_mul, ← div_eq_inv_mul, le_div_iff_of_neg ht2]
  have hin : ∀ i, 0 ≤ (x + t • (Pi.single 1 1 : Fin 2 → ℝ)) i ∧ (x + t • (Pi.single 1 1 : Fin 2 → ℝ)) i ≤ 1 := by
    intro i
    have hxt : -x 1 < t := lt_of_le_of_lt (neg_le_neg (min_le_right _ _)) ht1
    fin_cases i
    · simp; exact hx 0
    · simp; constructor <;> linarith [(hx 1).2]
  rw [hφ _ hin, hφ x hx]
  have := bound t ht1 ht2.le
  linarith

theorem inside4 {N : ℕ} {Γ : ℝ} {A g} (H : Hyp N Γ A g) (q : Fin (N + 1) × Fin (N + 1)) (x : Fin 2 → ℝ)
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hxq : dInf x (gridPt N q) ≤ 1 / (N : ℝ) / 2) (hx0 : x 1 < 1)
    (φ : (Fin 2 → ℝ) → ℝ) (hφ : ∀ y : Fin 2 → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) → φ y = mesaMax N Γ A g y)
    (hd : DifferentiableAt ℝ φ x) (hq : g q 1 ≤ -(10 * (1 / (N : ℝ)))) :
    fderiv ℝ φ x (Pi.single 1 1) ≤ g q 1 + 1 / (N : ℝ) := by
  obtain ⟨hl, hl1, hΓl, hΓ, h3⟩ := basics H
  set F := mesaMax N Γ A g with hF
  have hgb : ∀ q' i, |g q' i| ≤ 1 := fun q' i => abs_le.mpr ⟨by linarith [(H.hg q' i).1], by linarith [(H.hg q' i).2]⟩
  set r : Fin (N + 1) × Fin (N + 1) → ℝ := fun q' =>
    if mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x < F x then
      F x - mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x else 1 with hr
  have hrpos : ∀ q', 0 < r q' := by
    intro q'; simp only [hr]; split_ifs with h
    · linarith
    · exact one_pos
  set η := Finset.univ.inf' Finset.univ_nonempty r with hη
  have hηpos : 0 < η := (Finset.lt_inf'_iff _).mpr (fun q' _ => hrpos q')
  set t₀ := min (η / (Γ + 2)) (1 - x 1) with ht₀
  have ht₀pos : 0 < t₀ := lt_min (div_pos hηpos (by linarith)) (by linarith)
  have bound : ∀ t, 0 ≤ t → t < t₀ → F (x + t • Pi.single 1 1) ≤ F x + t * (g q 1 + 1 / (N : ℝ)) := by
    intro t ht2 ht1
    show mesaMax N Γ A g (x + t • Pi.single 1 1) ≤ _
    unfold mesaMax
    refine Finset.sup'_le _ _ (fun q' _ => ?_)
    have hle : mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x ≤ F x := le_F q' x
    by_cases hlt : mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x < F x
    · have hrq : η ≤ r q' := Finset.inf'_le _ (Finset.mem_univ q')
      have hrq' : r q' = F x - mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x := by simp only [hr, if_pos hlt]
      have hs := shift_le (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x t 1 hΓ (hgb q')
      rw [abs_of_nonneg ht2] at hs
      have h1 : t < η / (Γ + 2) := lt_of_lt_of_le ht1 (min_le_left _ _)
      rw [lt_div_iff₀ (by linarith)] at h1
      have h2 : -1 ≤ g q 1 + 1 / (N : ℝ) := by linarith [(H.hg q 1).1]
      have h3' := mul_le_mul_of_nonneg_left h2 ht2
      nlinarith
    · have heq : mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x = F x := le_antisymm hle (not_lt.mp hlt)
      have hnear : dInf x (gridPt N q') < 1 / (N : ℝ) := by
        by_contra h
        push Not at h
        have := far H q' x hx h
        have := F_ge H x hx
        linarith
      have hadj := adj H q' q x hnear hxq
      have hgg : |g q' 1 - g q 1| ≤ 1 / (N : ℝ) := (le_max_right _ _).trans (H.h1 q' q hadj)
      rw [abs_le] at hgg
      have hq9 : g q' 1 ≤ -(9 * (1 / (N : ℝ))) := by linarith
      have hP : mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x < mPb (1 / (N : ℝ)) Γ (gridPt N q') (A q' 4) (g q') x := by
        by_contra h
        push Not at h
        have hle2 : mesa (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x ≤ mPb (1 / (N : ℝ)) Γ (gridPt N q') (A q' 4) (g q') x :=
          min_le_of_right_le (min_le_of_right_le (min_le_of_right_le (min_le_right _ _)))
        have := claim_b H q' hq9 x hx (le_antisymm hle2 h).symm
        linarith
      have ha := act_b (1 / (N : ℝ)) Γ (gridPt N q') (A q') (g q') x t hΓ ht2 hP
      have h4 := mul_le_mul_of_nonneg_left (show g q' 1 ≤ g q 1 + 1 / (N : ℝ) by linarith) ht2
      linarith
  have hT := (lineDerivφ φ x (Pi.single 1 1) hd).tendsto_slope_zero_right
  refine le_of_tendsto hT (Filter.mem_of_superset (Ioo_mem_nhdsGT ht₀pos) (fun t ht => ?_))
  obtain ⟨ht2, ht1⟩ := ht
  show t⁻¹ • (φ (x + (0 + t) • Pi.single 1 1) - φ (x + (0 : ℝ) • Pi.single 1 1)) ≤ g q 1 + 1 / (N : ℝ)
  rw [zero_add, zero_smul, add_zero, smul_eq_mul, ← div_eq_inv_mul, div_le_iff₀ ht2]
  have hin : ∀ i, 0 ≤ (x + t • (Pi.single 1 1 : Fin 2 → ℝ)) i ∧ (x + t • (Pi.single 1 1 : Fin 2 → ℝ)) i ≤ 1 := by
    intro i
    have hxt : t < 1 - x 1 := lt_of_lt_of_le ht1 (min_le_right _ _)
    fin_cases i
    · simp; exact hx 0
    · simp; constructor <;> linarith [(hx 1).1]
  rw [hφ _ hin, hφ x hx]
  have := bound t ht2.le ht1
  linarith


theorem near_pt (N : ℕ) (hN : 0 < N) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    ∃ i : Fin (N + 1), |t - ((i : ℕ) : ℝ) / N| ≤ 1 / (N : ℝ) / 2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set k := ⌊t * N + 1 / 2⌋₊ with hk
  have hk1 : (k : ℝ) ≤ t * N + 1 / 2 := Nat.floor_le (by positivity)
  have hk2 : t * N + 1 / 2 < k + 1 := Nat.lt_floor_add_one _
  have hkN : k < N + 1 := by
    have : (k : ℝ) < N + 1 := by nlinarith
    exact_mod_cast this
  refine ⟨⟨k, hkN⟩, ?_⟩
  show |t - (k : ℝ) / N| ≤ _
  rw [abs_le]
  constructor
  · rw [show t - (k : ℝ) / N = (t * N - k) / N by field_simp]
    rw [show -(1 / (N : ℝ) / 2) = (-(1 / 2)) / N by ring]
    exact div_le_div_of_nonneg_right (by linarith) hN'.le
  · rw [show t - (k : ℝ) / N = (t * N - k) / N by field_simp]
    rw [show (1 / (N : ℝ) / 2) = (1 / 2) / N by ring]
    exact div_le_div_of_nonneg_right (by linarith) hN'.le

theorem prodab (a b s t : ℝ) (ha : |a| ≤ s) (hb : |b| ≤ t) : |a * b| ≤ s * t := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg a).trans ha)

theorem coord_le_norm2 (v : Fin 2 → ℝ) (i : Fin 2) : |v i| ≤ FGHS22.norm2 v := by
  unfold FGHS22.norm2
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

theorem norm2_le_sum (v : Fin 2 → ℝ) : FGHS22.norm2 v ≤ |v 0| + |v 1| := by
  unfold FGHS22.norm2
  rw [show |v 0| + |v 1| = Real.sqrt ((|v 0| + |v 1|) ^ 2) by
    rw [Real.sqrt_sq (by positivity)]]
  apply Real.sqrt_le_sqrt
  have := mul_nonneg (abs_nonneg (v 0)) (abs_nonneg (v 1))
  nlinarith [sq_abs (v 0), sq_abs (v 1)]

theorem norm2_sq (v : Fin 2 → ℝ) : FGHS22.norm2 v ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  unfold FGHS22.norm2; rw [Real.sq_sqrt (by positivity)]

end MS44

open MS44 in
theorem solution (N : ℕ) (hN : 0 < N) (Γ : ℝ) (hΓ : 12 / (1 / (N : ℝ)) ≤ Γ) (ε L : ℝ) (hε : 0 < ε)
    (hℓε : 1 / (N : ℝ) ≤ ε / 100) (hL0 : 0 ≤ L) (hL : L ≤ 1 / 100)
    (h : (Fin 2 → ℝ) → ℝ) (dh : (Fin 2 → ℝ) → Fin 2 → ℝ)
    (hLip : ∀ x y : Fin 2 → ℝ, InCube x → InCube y → FGHS22.norm2 (dh x - dh y) ≤ L * FGHS22.norm2 (x - y))
    (hTay : ∀ x y : Fin 2 → ℝ, InCube x → InCube y →
      |h y - h x - ∑ i, dh x i * (y i - x i)| ≤ L / 2 * FGHS22.norm2 (y - x) ^ 2)
    (a : Fin (N + 1) × Fin (N + 1) → ℝ) (g : Fin (N + 1) × Fin (N + 1) → Fin 2 → ℝ)
    (ha : ∀ q, 0.45 ≤ a q ∧ a q ≤ 0.55) (hg : ∀ q i, -0.01 ≤ g q i ∧ g q i ≤ 0.01)
    (haa : ∀ q, |a q - h (gridPt N q)| ≤ (1 / (N : ℝ)) ^ 2 / 100)
    (hga : ∀ q i, |2 * g q i - dh (gridPt N q) i| ≤ 1 / (N : ℝ) / 100)
    (ι : Type) (φ : ι → (Fin 2 → ℝ) → ℝ)
    (hφ : ∀ k, ∃ A : Fin (N + 1) × Fin (N + 1) → Fin 5 → ℝ,
      (∀ q i, |A q i - a q| ≤ (1 / (N : ℝ)) ^ 2 / 100) ∧ ∀ x, InCube x → φ k x = mesaMax N Γ A g x)
    (x : Fin 2 → ℝ) (u : Fin 2 → ℝ)
    (hu : u ∈ convexHull ℝ {v | ∃ k, DifferentiableAt ℝ (φ k) x ∧ v = fun j => fderiv ℝ (φ k) x (Pi.single j 1)})
    (hb : BoxSigns u x (ε / 3)) :
    BoxSigns (dh x) x ε := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  set ℓ := 1 / (N : ℝ) with hℓ
  have hl : 0 < ℓ := by positivity
  have hl1 : ℓ ≤ 1 := by rw [hℓ, div_le_one hN']; exact_mod_cast hN
  have hll : ℓ * ℓ ≤ ℓ := by nlinarith
  have hΓ6 : 6 / ℓ ≤ Γ := le_trans (div_le_div_of_nonneg_right (by norm_num) hl.le) hΓ
  have gm := grid_mem N hN
  have hcube : ∀ q, InCube (gridPt N q) := fun q i => gm q i
  have hH : ∀ A : Fin (N + 1) × Fin (N + 1) → Fin 5 → ℝ, (∀ q i, |A q i - a q| ≤ ℓ ^ 2 / 100) → Hyp N Γ A g := by
    intro A hA
    refine ⟨hN, hΓ6, fun q i => ?_, hg, fun q q' hqq => ?_, fun q q' hqq i j => ?_⟩
    · have := abs_le.mp (hA q i)
      have := ha q
      constructor <;> nlinarith
    · have hpp : FGHS22.norm2 (gridPt N q - gridPt N q') ≤ 2 * ℓ := by
        refine (norm2_le_sum _).trans ?_
        simp only [Pi.sub_apply]
        have := (le_max_left _ _).trans hqq
        have := (le_max_right _ _).trans hqq
        linarith
      have hL2 := hLip _ _ (hcube q) (hcube q')
      have hc : ∀ i, |dh (gridPt N q) i - dh (gridPt N q') i| ≤ L * (2 * ℓ) := fun i =>
        ((coord_le_norm2 _ i).trans hL2).trans (mul_le_mul_of_nonneg_left hpp hL0)
      have hLl : L * (2 * ℓ) ≤ 1 / 100 * (2 * ℓ) := mul_le_mul_of_nonneg_right hL (by positivity)
      unfold dInf
      refine max_le ?_ ?_
      · have e1 := abs_le.mp (hga q 0)
        have e2 := abs_le.mp (hga q' 0)
        have e3 := abs_le.mp (hc 0)
        rw [abs_le]; constructor <;> linarith
      · have e1 := abs_le.mp (hga q 1)
        have e2 := abs_le.mp (hga q' 1)
        have e3 := abs_le.mp (hc 1)
        rw [abs_le]; constructor <;> linarith
    · have hd0 : |gridPt N q' 0 - gridPt N q 0| ≤ ℓ := by
        rw [abs_sub_comm]; exact (le_max_left _ _).trans hqq
      have hd1 : |gridPt N q' 1 - gridPt N q 1| ≤ ℓ := by
        rw [abs_sub_comm]; exact (le_max_right _ _).trans hqq
      have hT := hTay _ _ (hcube q) (hcube q')
      rw [norm2_sq, Fin.sum_univ_two] at hT
      simp only [Pi.sub_apply] at hT
      have s0 := prodab _ _ _ _ hd0 hd0
      have s1 := prodab _ _ _ _ hd1 hd1
      rw [abs_mul_self] at s0 s1
      have hLs : L / 2 * ((gridPt N q' 0 - gridPt N q 0) ^ 2 + (gridPt N q' 1 - gridPt N q 1) ^ 2) ≤
          1 / 200 * (2 * (ℓ * ℓ)) := by
        have := mul_le_mul hL (show (gridPt N q' 0 - gridPt N q 0) ^ 2 + (gridPt N q' 1 - gridPt N q 1) ^ 2 ≤
          2 * (ℓ * ℓ) by nlinarith) (by positivity) (by norm_num)
        linarith
      have p0 := prodab _ _ _ _ (hga q 0) hd0
      have p1 := prodab _ _ _ _ (hga q 1) hd1
      have b1 := abs_le.mp (hA q' i)
      have b2 := abs_le.mp (hA q j)
      have b3 := abs_le.mp (haa q')
      have b4 := abs_le.mp (haa q)
      have b5 := abs_le.mp hT
      have b6 := abs_le.mp p0
      have b7 := abs_le.mp p1
      rw [Fin.sum_univ_two, abs_le]
      have hsq : ℓ ^ 2 = ℓ * ℓ := sq ℓ
      have hsq0 : 0 ≤ ℓ * ℓ := by positivity
      constructor <;> linarith
  obtain ⟨hxc, hxs⟩ := hb
  have near : ∃ q, dInf x (gridPt N q) ≤ ℓ / 2 := by
    obtain ⟨i, hi⟩ := near_pt N hN (x 0) (hxc 0).1 (hxc 0).2
    obtain ⟨j, hj⟩ := near_pt N hN (x 1) (hxc 1).1 (hxc 1).2
    exact ⟨(i, j), max_le hi hj⟩
  obtain ⟨q, hq⟩ := near
  have hgx : ∀ i, |2 * g q i - dh x i| ≤ ℓ := by
    intro i
    have hpx : FGHS22.norm2 (gridPt N q - x) ≤ ℓ := by
      refine (norm2_le_sum _).trans ?_
      simp only [Pi.sub_apply]
      rw [abs_sub_comm (gridPt N q 0), abs_sub_comm (gridPt N q 1)]
      have := (le_max_left _ _).trans hq
      have := (le_max_right _ _).trans hq
      linarith
    have h1 := ((coord_le_norm2 _ i).trans (hLip _ _ (hcube q) hxc)).trans (mul_le_mul_of_nonneg_left hpx hL0)
    simp only [Pi.sub_apply] at h1
    have h2 := abs_le.mp (hga q i)
    have h3 := abs_le.mp h1
    have hLl : L * ℓ ≤ 1 / 100 * ℓ := mul_le_mul_of_nonneg_right hL hl.le
    rw [abs_le]; constructor <;> linarith
  have hull : ∀ (P : (Fin 2 → ℝ) → Prop) (c : ℝ) (i : Fin 2),
      (∀ v, P v ↔ c < v i) → (∀ k, DifferentiableAt ℝ (φ k) x → c < fderiv ℝ (φ k) x (Pi.single i 1)) → c < u i := by
    intro P c i _ hk
    have hconv : Convex ℝ {v : Fin 2 → ℝ | c < v i} :=
      convex_halfSpace_gt (f := fun v : Fin 2 → ℝ => v i) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ c
    have hsub : {v | ∃ k, DifferentiableAt ℝ (φ k) x ∧ v = fun j => fderiv ℝ (φ k) x (Pi.single j 1)} ⊆
        {v : Fin 2 → ℝ | c < v i} := by
      rintro v ⟨k, hk1, rfl⟩
      exact hk k hk1
    exact convexHull_min hsub hconv hu
  have hull' : ∀ (c : ℝ) (i : Fin 2),
      (∀ k, DifferentiableAt ℝ (φ k) x → fderiv ℝ (φ k) x (Pi.single i 1) < c) → u i < c := by
    intro c i hk
    have hconv : Convex ℝ {v : Fin 2 → ℝ | v i < c} :=
      convex_halfSpace_lt (f := fun v : Fin 2 → ℝ => v i) ⟨fun _ _ => rfl, fun _ _ => rfl⟩ c
    have hsub : {v | ∃ k, DifferentiableAt ℝ (φ k) x ∧ v = fun j => fderiv ℝ (φ k) x (Pi.single j 1)} ⊆
        {v : Fin 2 → ℝ | v i < c} := by
      rintro v ⟨k, hk1, rfl⟩
      exact hk k hk1
    exact convexHull_min hsub hconv hu
  refine ⟨hxc, fun i => ⟨fun hxi => ?_, fun hxi => ?_⟩⟩
  · by_contra hcon
    push Not at hcon
    have hgi := abs_le.mp (hgx i)
    have hg10 : 10 * ℓ ≤ g q i := by linarith
    have key : ε / 3 < u i := by
      refine hull (fun v => ε / 3 < v i) (ε / 3) i (fun v => Iff.rfl) (fun k hdk => ?_)
      obtain ⟨A, hA, hφk⟩ := hφ k
      have H := hH A hA
      rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
      · have := inside1 H q x hxc hq hxi (φ k) hφk hdk hg10
        linarith
      · have := inside3 H q x hxc hq hxi (φ k) hφk hdk hg10
        linarith
    linarith [(hxs i).1 hxi]
  · by_contra hcon
    push Not at hcon
    have hgi := abs_le.mp (hgx i)
    have hg10 : g q i ≤ -(10 * ℓ) := by linarith
    have key : u i < -(ε / 3) := by
      refine hull' (-(ε / 3)) i (fun k hdk => ?_)
      obtain ⟨A, hA, hφk⟩ := hφ k
      have H := hH A hA
      rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
      · have := inside2 H q x hxc hq hxi (φ k) hφk hdk hg10
        linarith
      · have := inside4 H q x hxc hq hxi (φ k) hφk hdk hg10
        linarith
    linarith [(hxs i).2 hxi]
