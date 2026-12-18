-- Prove2me | solution 2 for QMA2ClassicalSep.Main.bgh_lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:06:53.598725+00:00
-- url     : https://prove2.me/submissions/6fbcd4b7-4ae2-4652-aef9-ab57e721ed27

import Mathlib
import Definitions.hex_65.hex_ce.Def_QMA2ClassicalSep_Main_HardDist

open Equiv

namespace BGH41

variable {N : ℕ}

abbrev Ix (N : ℕ) := (Fin N × Fin N) × (Fin N × Fin N)

def sp (p : Ix N) : Fin 4 → Fin N := ![p.1.1, p.1.2, p.2.1, p.2.2]

def un (x : Fin 4 → Fin N) : Ix N := ((x 0, x 1), (x 2, x 3))

lemma sp_un (x : Fin 4 → Fin N) : sp (un x) = x := by
  funext k; fin_cases k <;> rfl

lemma un_sp (p : Ix N) : un (sp p) = p := rfl

def spE (N : ℕ) : Ix N ≃ (Fin 4 → Fin N) where
  toFun := sp
  invFun := un
  left_inv := un_sp
  right_inv := sp_un

lemma sum4 {M : Type*} [AddCommMonoid M] (F : (Fin 4 → Fin N) → M) :
    ∑ x, F x = ∑ x0, ∑ x1, ∑ x2, ∑ x3, F ![x0, x1, x2, x3] := by
  rw [← (spE N).sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

def permE (κ : Perm (Fin 4)) : (Fin 4 → Fin N) ≃ (Fin 4 → Fin N) where
  toFun := fun x => x ∘ κ
  invFun := fun x => x ∘ κ.symm
  left_inv := fun x => by funext i; simp
  right_inv := fun x => by funext i; simp

lemma sum_perm {M : Type*} [AddCommMonoid M] (κ : Perm (Fin 4)) (F : (Fin 4 → Fin N) → M) :
    ∑ x, F (x ∘ κ) = ∑ x, F x :=
  (permE κ).sum_comp F

noncomputable def sg (π : Perm (Fin 4)) : ℂ := ((Perm.sign π : ℤ) : ℂ)

lemma sg_mul (π σ : Perm (Fin 4)) : sg (π * σ) = sg π * sg σ := by
  simp [sg, Perm.sign_mul]

lemma sg_sq (σ : Perm (Fin 4)) : sg σ * sg σ = 1 := by
  unfold sg
  rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h]

lemma sg_inv (σ : Perm (Fin 4)) : sg σ⁻¹ = sg σ := by
  simp [sg, Perm.sign_inv]

noncomputable def G (u w : (Fin 4 → Fin N) → ℂ) (π : Perm (Fin 4)) : ℂ :=
  ∑ x, star (u x) * w (x ∘ π)

noncomputable def T (u w : (Fin 4 → Fin N) → ℂ) : ℂ :=
  ∑ π : Perm (Fin 4), sg π * G u w π

lemma T_right (u w : (Fin 4 → Fin N) → ℂ) (σ : Perm (Fin 4)) :
    T u (fun x => w (x ∘ σ)) = sg σ * T u w := by
  unfold T
  have key : ∀ π : Perm (Fin 4), sg π * G u (fun x => w (x ∘ σ)) π
      = (fun ρ : Perm (Fin 4) => sg (ρ * σ⁻¹) * G u w ρ) (π * σ) := by
    intro π
    simp only [mul_inv_cancel_right]
    rfl
  rw [Finset.sum_congr rfl (fun π _ => key π)]
  rw [Fintype.sum_equiv (Equiv.mulRight σ) (fun π => (fun ρ => sg (ρ * σ⁻¹) * G u w ρ) (π * σ))
    (fun ρ => sg (ρ * σ⁻¹) * G u w ρ) (fun π => rfl)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [sg_mul, sg_inv]
  ring

lemma T_left (u w : (Fin 4 → Fin N) → ℂ) (σ : Perm (Fin 4)) :
    T (fun x => u (x ∘ σ)) w = sg σ * T u w := by
  unfold T
  have hG : ∀ π : Perm (Fin 4), G (fun x => u (x ∘ σ)) w π = G u w (σ⁻¹ * π) := by
    intro π
    unfold G
    rw [← sum_perm σ⁻¹]
    apply Finset.sum_congr rfl
    intro x _
    have e1 : (x ∘ ⇑σ⁻¹) ∘ ⇑σ = x := by funext i; simp
    have e2 : (x ∘ ⇑σ⁻¹) ∘ ⇑π = x ∘ ⇑(σ⁻¹ * π) := by funext i; simp
    show star (u ((x ∘ ⇑σ⁻¹) ∘ ⇑σ)) * w ((x ∘ ⇑σ⁻¹) ∘ ⇑π) = _
    rw [e1, e2]
  have key : ∀ π : Perm (Fin 4), sg π * G (fun x => u (x ∘ σ)) w π
      = (fun ρ : Perm (Fin 4) => sg (σ * ρ) * G u w ρ) (σ⁻¹ * π) := by
    intro π
    simp only [hG, mul_inv_cancel_left]
  rw [Finset.sum_congr rfl (fun π _ => key π)]
  rw [Fintype.sum_equiv (Equiv.mulLeft σ⁻¹) (fun π => (fun ρ => sg (σ * ρ) * G u w ρ) (σ⁻¹ * π))
    (fun ρ => sg (σ * ρ) * G u w ρ) (fun π => rfl)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ρ _
  rw [sg_mul]
  ring


lemma T_lin_left (u1 u2 w : (Fin 4 → Fin N) → ℂ) :
    T (fun x => (u1 x - u2 x) / 2) w = (T u1 w - T u2 w) / 2 := by
  unfold T G
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro π _
  rw [← mul_sub, mul_div_assoc, ← Finset.sum_sub_distrib, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [star_div₀, star_sub]
  simp only [star_ofNat]
  ring

lemma T_lin_right (u w1 w2 : (Fin 4 → Fin N) → ℂ) :
    T u (fun x => (w1 x - w2 x) / 2) = (T u w1 - T u w2) / 2 := by
  unfold T G
  rw [← Finset.sum_sub_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro π _
  rw [← mul_sub, mul_div_assoc, ← Finset.sum_sub_distrib, Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  ring

lemma T_anti_left (u w : (Fin 4 → Fin N) → ℂ) (σ : Perm (Fin 4)) (hσ : sg σ = -1) :
    T (fun x => (u x - u (x ∘ σ)) / 2) w = T u w := by
  rw [T_lin_left u (fun x => u (x ∘ σ)) w, T_left, hσ]
  ring

lemma T_anti_right (u w : (Fin 4 → Fin N) → ℂ) (σ : Perm (Fin 4)) (hσ : sg σ = -1) :
    T u (fun x => (w x - w (x ∘ σ)) / 2) = T u w := by
  rw [T_lin_right u w (fun x => w (x ∘ σ)), T_right, hσ]
  ring

def reps : Fin 6 → Perm (Fin 4) :=
  ![1, swap 0 2, swap 0 3, swap 1 2, swap 1 3, swap 0 2 * swap 1 3]

def hs : Fin 4 → Perm (Fin 4) :=
  ![1, swap 0 1, swap 2 3, swap 0 1 * swap 2 3]

set_option maxRecDepth 10000 in
lemma phi_inj : Function.Injective (fun p : Fin 6 × Fin 4 => reps p.1 * hs p.2) := by
  decide

lemma phi_bij : Function.Bijective (fun p : Fin 6 × Fin 4 => reps p.1 * hs p.2) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨phi_inj, ?_⟩
  simp [Fintype.card_perm]
  decide

lemma sg_swap {i j : Fin 4} (h : i ≠ j) : sg (swap i j) = -1 := by
  simp [sg, Perm.sign_swap h]

lemma coset (w : (Fin 4 → Fin N) → ℂ) (h01 : ∀ x, w (x ∘ swap 0 1) = - w x)
    (h23 : ∀ x, w (x ∘ swap 2 3) = - w x) :
    T w w = 4 * ∑ g : Fin 6, sg (reps g) * G w w (reps g) := by
  have hh : ∀ (h : Fin 4) (x : Fin 4 → Fin N), w (x ∘ hs h) = sg (hs h) * w x := by
    intro h x
    fin_cases h
    · simp [hs, sg]
    · simp only [hs]
      show w (x ∘ ⇑(swap (0 : Fin 4) 1)) = sg (swap 0 1) * w x
      rw [h01, sg_swap (by decide)]; ring
    · simp only [hs]
      show w (x ∘ ⇑(swap (2 : Fin 4) 3)) = sg (swap 2 3) * w x
      rw [h23, sg_swap (by decide)]; ring
    · simp only [hs]
      show w (x ∘ ⇑((swap (0 : Fin 4) 1 * swap 2 3 : Perm (Fin 4)))) = sg (swap 0 1 * swap 2 3) * w x
      have : x ∘ ⇑((swap (0 : Fin 4) 1 * swap 2 3 : Perm (Fin 4))) =
          (x ∘ ⇑(swap (0 : Fin 4) 1)) ∘ ⇑(swap (2 : Fin 4) 3) := by
        funext i; simp
      rw [this, h23, h01, sg_mul, sg_swap (by decide), sg_swap (by decide)]; ring
  have hG : ∀ (g : Fin 6) (h : Fin 4),
      sg (reps g * hs h) * G w w (reps g * hs h) = sg (reps g) * G w w (reps g) := by
    intro g h
    have : G w w (reps g * hs h) = sg (hs h) * G w w (reps g) := by
      unfold G
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      have e : x ∘ ⇑(reps g * hs h) = (x ∘ ⇑(reps g)) ∘ ⇑(hs h) := by funext i; simp
      rw [e, hh]; ring
    rw [this, sg_mul]
    have := sg_sq (hs h)
    linear_combination (sg (reps g) * G w w (reps g)) * this
  unfold T
  rw [← phi_bij.sum_comp (fun π => sg π * G w w π)]
  rw [Fintype.sum_prod_type]
  simp only [hG]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro g _
  simp [Finset.sum_const]


def W (f g : Fin N × Fin N → ℂ) (x : Fin 4 → Fin N) : ℂ := f (x 0, x 1) * g (x 2, x 3)

lemma reorder (κv : Fin 4 → Fin 4) (hκ : Function.Bijective κv) (F : (Fin 4 → Fin N) → ℂ) :
    ∑ x, F x = ∑ y0, ∑ y1, ∑ y2, ∑ y3, F (![y0, y1, y2, y3] ∘ κv) := by
  rw [← sum_perm (Equiv.ofBijective κv hκ) F, sum4]
  rfl

lemma sos_nonneg (K : Fin N → Fin N → Fin N → ℂ) :
    0 ≤ (∑ o1, ∑ o2, ∑ i, ∑ j, K o1 o2 i * star (K o1 o2 j)).re := by
  have h : ∀ o1 o2, ∑ i, ∑ j, K o1 o2 i * star (K o1 o2 j) =
      (∑ i, K o1 o2 i) * star (∑ j, K o1 o2 j) := by
    intro o1 o2
    rw [star_sum, Finset.sum_mul_sum]
  simp only [h, Complex.re_sum]
  apply Finset.sum_nonneg; intro o1 _
  apply Finset.sum_nonneg; intro o2 _
  rw [Complex.star_def, Complex.mul_conj]
  simp [Complex.normSq_nonneg]

lemma cross02 (f g : Fin N × Fin N → ℂ) : 0 ≤ (G (W f g) (W f g) (swap 0 2)).re := by
  unfold G
  rw [reorder ![2, 0, 3, 1] (by decide)]
  have e : ∀ y0 y1 y2 y3 : Fin N,
      star (W f g (![y0, y1, y2, y3] ∘ ![2, 0, 3, 1])) *
        W f g ((![y0, y1, y2, y3] ∘ ![2, 0, 3, 1]) ∘ ⇑(swap (0 : Fin 4) 2)) =
      (star (f (y2, y0)) * g (y2, y1)) * star (star (f (y3, y0)) * g (y3, y1)) := by
    intro y0 y1 y2 y3
    simp [W, swap_apply_def]
    ring
  simp only [e]
  exact sos_nonneg (fun o1 o2 i => star (f (i, o1)) * g (i, o2))


lemma cross03 (f g : Fin N × Fin N → ℂ) : 0 ≤ (G (W f g) (W f g) (swap 0 3)).re := by
  unfold G
  rw [reorder ![2, 0, 1, 3] (by decide)]
  have e : ∀ y0 y1 y2 y3 : Fin N,
      star (W f g (![y0, y1, y2, y3] ∘ ![2, 0, 1, 3])) *
        W f g ((![y0, y1, y2, y3] ∘ ![2, 0, 1, 3]) ∘ ⇑(swap (0 : Fin 4) 3)) =
      (star (f (y2, y0)) * g (y1, y2)) * star (star (f (y3, y0)) * g (y1, y3)) := by
    intro y0 y1 y2 y3
    simp [W, swap_apply_def]
    ring
  simp only [e]
  exact sos_nonneg (fun o1 o2 i => star (f (i, o1)) * g (o2, i))

lemma cross12 (f g : Fin N × Fin N → ℂ) : 0 ≤ (G (W f g) (W f g) (swap 1 2)).re := by
  unfold G
  rw [reorder ![0, 2, 3, 1] (by decide)]
  have e : ∀ y0 y1 y2 y3 : Fin N,
      star (W f g (![y0, y1, y2, y3] ∘ ![0, 2, 3, 1])) *
        W f g ((![y0, y1, y2, y3] ∘ ![0, 2, 3, 1]) ∘ ⇑(swap (1 : Fin 4) 2)) =
      (star (f (y0, y2)) * g (y2, y1)) * star (star (f (y0, y3)) * g (y3, y1)) := by
    intro y0 y1 y2 y3
    simp [W, swap_apply_def]
    ring
  simp only [e]
  exact sos_nonneg (fun o1 o2 i => star (f (o1, i)) * g (i, o2))

lemma cross13 (f g : Fin N × Fin N → ℂ) : 0 ≤ (G (W f g) (W f g) (swap 1 3)).re := by
  unfold G
  rw [reorder ![0, 2, 1, 3] (by decide)]
  have e : ∀ y0 y1 y2 y3 : Fin N,
      star (W f g (![y0, y1, y2, y3] ∘ ![0, 2, 1, 3])) *
        W f g ((![y0, y1, y2, y3] ∘ ![0, 2, 1, 3]) ∘ ⇑(swap (1 : Fin 4) 3)) =
      (star (f (y0, y2)) * g (y1, y2)) * star (star (f (y0, y3)) * g (y1, y3)) := by
    intro y0 y1 y2 y3
    simp [W, swap_apply_def]
    ring
  simp only [e]
  exact sos_nonneg (fun o1 o2 i => star (f (o1, i)) * g (o2, i))

lemma G_le (w : (Fin 4 → Fin N) → ℂ) (π : Perm (Fin 4)) :
    (G w w π).re ≤ ∑ x, Complex.normSq (w x) := by
  unfold G
  rw [Complex.re_sum]
  have h1 : ∀ x, (star (w x) * w (x ∘ π)).re ≤
      (Complex.normSq (w x) + Complex.normSq (w (x ∘ π))) / 2 := by
    intro x
    have := Complex.normSq_nonneg (w x - w (x ∘ π))
    rw [Complex.normSq_sub] at this
    have e : (star (w x) * w (x ∘ π)).re = (w x * (starRingEnd ℂ) (w (x ∘ π))).re := by
      rw [Complex.star_def]
      simp [Complex.mul_re]
    rw [e]
    linarith
  calc ∑ x, (star (w x) * w (x ∘ π)).re
      ≤ ∑ x, (Complex.normSq (w x) + Complex.normSq (w (x ∘ π))) / 2 :=
        Finset.sum_le_sum (fun x _ => h1 x)
    _ = ∑ x, Complex.normSq (w x) := by
        rw [← Finset.sum_div, Finset.sum_add_distrib,
          sum_perm π (fun x => Complex.normSq (w x))]
        ring

lemma G_one (w : (Fin 4 → Fin N) → ℂ) :
    (G w w 1).re = ∑ x, Complex.normSq (w x) := by
  unfold G
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Perm.coe_one, Function.comp_id]
  rw [Complex.star_def, mul_comm, Complex.mul_conj]
  simp


noncomputable def asym (f : Fin N × Fin N → ℂ) : Fin N × Fin N → ℂ := fun q => (f q - f q.swap) / 2

lemma asym_swap (f : Fin N × Fin N → ℂ) (q : Fin N × Fin N) : asym f q.swap = - asym f q := by
  simp only [asym, Prod.swap_swap]; ring

lemma normSq_asym_le (f : Fin N × Fin N → ℂ) (hf : ∑ q, Complex.normSq (f q) = 1) :
    ∑ q, Complex.normSq (asym f q) ≤ 1 := by
  have h1 : ∀ q, Complex.normSq (asym f q) ≤
      (Complex.normSq (f q) + Complex.normSq (f q.swap)) / 2 := by
    intro q
    have hp := Complex.normSq_add (f q) (f q.swap)
    have hm := Complex.normSq_sub (f q) (f q.swap)
    have h0 := Complex.normSq_nonneg (f q + f q.swap)
    have e : Complex.normSq (asym f q) = Complex.normSq (f q - f q.swap) / 4 := by
      simp only [asym, Complex.normSq_div]
      norm_num
    rw [e]
    linarith
  have hs : ∑ q : Fin N × Fin N, Complex.normSq (f q.swap) = 1 := by
    rw [← hf]
    exact Equiv.sum_comp (Equiv.prodComm (Fin N) (Fin N)) (fun q => Complex.normSq (f q))
  calc ∑ q, Complex.normSq (asym f q)
      ≤ ∑ q, (Complex.normSq (f q) + Complex.normSq (f q.swap)) / 2 :=
        Finset.sum_le_sum (fun q _ => h1 q)
    _ = 1 := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, hf, hs]; norm_num

lemma normSq_W (f g : Fin N × Fin N → ℂ) :
    ∑ x, Complex.normSq (W f g x) =
      (∑ q, Complex.normSq (f q)) * (∑ q, Complex.normSq (g q)) := by
  rw [sum4, Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x0 _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x1 _
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x2 _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x3 _
  simp only [W, Complex.normSq_mul]
  rfl

lemma W_comp01 (f g : Fin N × Fin N → ℂ) (x : Fin 4 → Fin N) :
    W f g (x ∘ swap 0 1) = f (x 1, x 0) * g (x 2, x 3) := by
  simp [W, swap_apply_def]

lemma W_comp23 (f g : Fin N × Fin N → ℂ) (x : Fin 4 → Fin N) :
    W f g (x ∘ swap 2 3) = f (x 0, x 1) * g (x 3, x 2) := by
  simp [W, swap_apply_def]

lemma W_asym_left (f g : Fin N × Fin N → ℂ) :
    W (asym f) g = fun x => (W f g x - W f g (x ∘ swap 0 1)) / 2 := by
  funext x
  rw [W_comp01]
  simp only [W, asym, Prod.swap_prod_mk]
  ring

lemma W_asym_right (f g : Fin N × Fin N → ℂ) :
    W f (asym g) = fun x => (W f g x - W f g (x ∘ swap 2 3)) / 2 := by
  funext x
  rw [W_comp23]
  simp only [W, asym, Prod.swap_prod_mk]
  ring

lemma W_swap01 (f g : Fin N × Fin N → ℂ) (hf : ∀ q, f q.swap = - f q) (x : Fin 4 → Fin N) :
    W f g (x ∘ swap 0 1) = - W f g x := by
  rw [W_comp01]
  have := hf (x 0, x 1)
  simp only [Prod.swap_prod_mk] at this
  rw [this]; simp only [W]; ring

lemma W_swap23 (f g : Fin N × Fin N → ℂ) (hg : ∀ q, g q.swap = - g q) (x : Fin 4 → Fin N) :
    W f g (x ∘ swap 2 3) = - W f g x := by
  rw [W_comp23]
  have := hg (x 2, x 3)
  simp only [Prod.swap_prod_mk] at this
  rw [this]; simp only [W]; ring

lemma T_expand (w : (Fin 4 → Fin N) → ℂ) (h01 : ∀ x, w (x ∘ swap 0 1) = - w x)
    (h23 : ∀ x, w (x ∘ swap 2 3) = - w x) :
    T w w = 4 * (G w w 1 - G w w (swap 0 2) - G w w (swap 0 3) - G w w (swap 1 2)
      - G w w (swap 1 3) + G w w (swap 0 2 * swap 1 3)) := by
  rw [coset w h01 h23, Fin.sum_univ_six]
  have r0 : reps 0 = 1 := rfl
  have r1 : reps 1 = swap 0 2 := rfl
  have r2 : reps 2 = swap 0 3 := rfl
  have r3 : reps 3 = swap 1 2 := rfl
  have r4 : reps 4 = swap 1 3 := rfl
  have r5 : reps 5 = swap 0 2 * swap 1 3 := rfl
  rw [r0, r1, r2, r3, r4, r5, sg_mul, sg_swap (by decide), sg_swap (by decide),
    sg_swap (by decide), sg_swap (by decide)]
  have hone : sg (1 : Perm (Fin 4)) = 1 := by simp [sg]
  rw [hone]
  ring

lemma core (α β : Fin N × Fin N → ℂ) (hα : ∑ q, Complex.normSq (α q) = 1)
    (hβ : ∑ q, Complex.normSq (β q) = 1) : (T (W α β) (W α β)).re ≤ 8 := by
  have hs01 : sg (swap (0 : Fin 4) 1) = -1 := sg_swap (by decide)
  have hs23 : sg (swap (2 : Fin 4) 3) = -1 := sg_swap (by decide)
  have step1 : T (W α β) (W α β) = T (W (asym α) (asym β)) (W (asym α) (asym β)) := by
    have e1 : T (W (asym α) β) (W α β) = T (W α β) (W α β) := by
      have := T_anti_left (W α β) (W α β) (swap 0 1) hs01
      rw [← W_asym_left α β] at this
      exact this
    have e2 : T (W (asym α) (asym β)) (W α β) = T (W (asym α) β) (W α β) := by
      have := T_anti_left (W (asym α) β) (W α β) (swap 2 3) hs23
      rw [← W_asym_right (asym α) β] at this
      exact this
    have e3 : T (W (asym α) (asym β)) (W (asym α) β) = T (W (asym α) (asym β)) (W α β) := by
      have := T_anti_right (W (asym α) (asym β)) (W α β) (swap 0 1) hs01
      rw [← W_asym_left α β] at this
      exact this
    have e4 : T (W (asym α) (asym β)) (W (asym α) (asym β)) =
        T (W (asym α) (asym β)) (W (asym α) β) := by
      have := T_anti_right (W (asym α) (asym β)) (W (asym α) β) (swap 2 3) hs23
      rw [← W_asym_right (asym α) β] at this
      exact this
    rw [e4, e3, e2, e1]
  have h01 := W_swap01 (asym α) (asym β) (asym_swap α)
  have h23 := W_swap23 (asym α) (asym β) (asym_swap β)
  rw [step1, T_expand _ h01 h23]
  have c02 := cross02 (asym α) (asym β)
  have c03 := cross03 (asym α) (asym β)
  have c12 := cross12 (asym α) (asym β)
  have c13 := cross13 (asym α) (asym β)
  have g1 := G_one (W (asym α) (asym β))
  have g5 := G_le (W (asym α) (asym β)) (swap 0 2 * swap 1 3)
  have hS := normSq_W (asym α) (asym β)
  have hNa := normSq_asym_le α hα
  have hNb := normSq_asym_le β hβ
  have hNb0 : 0 ≤ ∑ q, Complex.normSq (asym β q) :=
    Finset.sum_nonneg (fun q _ => Complex.normSq_nonneg _)
  have hprod : (∑ q, Complex.normSq (asym α q)) * (∑ q, Complex.normSq (asym β q)) ≤ 1 := by
    calc (∑ q, Complex.normSq (asym α q)) * (∑ q, Complex.normSq (asym β q)) ≤ 1 * 1 :=
          mul_le_mul hNa hNb hNb0 zero_le_one
      _ = 1 := by norm_num
  have hre : ∀ z : ℂ, ((4 : ℂ) * z).re = 4 * z.re := by
    intro z; simp [Complex.mul_re]
  rw [hre]
  simp only [Complex.add_re, Complex.sub_re]
  linarith


noncomputable def PiA (N : ℕ) : Matrix (Ix N) (Ix N) ℂ := fun p p' =>
  (1 / 24 : ℂ) * ∑ π : Perm (Fin 4), sg π * (if sp p ∘ ⇑π = sp p' then 1 else 0)

lemma pick (v : Ix N → ℂ) (y : Fin 4 → Fin N) :
    ∑ p' : Ix N, (if y = sp p' then (1 : ℂ) else 0) * v p' = v (un y) := by
  have h : ∀ p' : Ix N, (if y = sp p' then (1 : ℂ) else 0) * v p' =
      if p' = un y then v p' else 0 := by
    intro p'
    by_cases h1 : p' = un y
    · subst h1; rw [sp_un]; simp
    · have h2 : y ≠ sp p' := by
        intro h2; apply h1; rw [h2, un_sp]
      simp [h1, h2]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma quad_PiA (α β : Fin N × Fin N → ℂ) :
    star (fun i : Ix N => α i.1 * β i.2) ⬝ᵥ (PiA N).mulVec (fun i : Ix N => α i.1 * β i.2) =
      T (W α β) (W α β) / 24 := by
  set v : Ix N → ℂ := fun i => α i.1 * β i.2 with hv
  have hrow : ∀ p : Ix N, (PiA N).mulVec v p =
      (1 / 24 : ℂ) * ∑ π : Perm (Fin 4), sg π * v (un (sp p ∘ ⇑π)) := by
    intro p
    simp only [Matrix.mulVec, dotProduct, PiA]
    calc ∑ p' : Ix N, (1 / 24 : ℂ) * (∑ π : Perm (Fin 4),
            sg π * (if sp p ∘ ⇑π = sp p' then 1 else 0)) * v p'
        = (1 / 24 : ℂ) * ∑ π : Perm (Fin 4), sg π *
            ∑ p' : Ix N, (if sp p ∘ ⇑π = sp p' then 1 else 0) * v p' := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro π _
          apply Finset.sum_congr rfl; intro p' _
          ring
      _ = (1 / 24 : ℂ) * ∑ π : Perm (Fin 4), sg π * v (un (sp p ∘ ⇑π)) := by
          simp only [pick]
  have hW : ∀ x : Fin 4 → Fin N, v (un x) = W α β x := fun x => rfl
  simp only [dotProduct, Pi.star_apply, hrow]
  rw [← (spE N).symm.sum_comp]
  have e : ∀ x : Fin 4 → Fin N, (spE N).symm x = un x := fun x => rfl
  simp only [e, sp_un, hW]
  unfold T G
  rw [Finset.sum_div]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro π _
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl; intro x _
  ring


def invP (σ : Perm (Fin 4)) : ℕ :=
  (Finset.univ.filter (fun ij : Fin 4 × Fin 4 => ij.1 < ij.2 ∧ σ ij.2 < σ ij.1)).card

set_option maxRecDepth 100000 in
lemma invP_mul : ∀ ρ π : Perm (Fin 4),
    ((-1 : ℤ) ^ invP (ρ * π)) = (Perm.sign π : ℤ) * (-1 : ℤ) ^ invP ρ := by
  decide

lemma card_lt_of_lt {g : Fin 4 → ℕ} {i j : Fin 4} (h : g i < g j) :
    (Finset.univ.filter fun k => g k < g i).card < (Finset.univ.filter fun k => g k < g j).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨i, by simp [h], by simp⟩
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    omega

lemma rank_lt {g : Fin 4 → ℕ} (hg : Function.Injective g) (i j : Fin 4) :
    g i < g j ↔ (Finset.univ.filter fun k => g k < g i).card <
      (Finset.univ.filter fun k => g k < g j).card := by
  constructor
  · exact card_lt_of_lt
  · intro h
    rcases lt_trichotomy (g i) (g j) with h1 | h1 | h1
    · exact h1
    · have := hg h1; subst this; omega
    · have := card_lt_of_lt h1; omega

lemma rank_bound (g : Fin 4 → ℕ) (i : Fin 4) :
    (Finset.univ.filter fun k => g k < g i).card < 4 := by
  have hss : (Finset.univ.filter fun k => g k < g i) ⊂ Finset.univ := by
    rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
    exact ⟨i, Finset.mem_univ _, by simp⟩
  have := Finset.card_lt_card hss
  simpa using this

def rk (g : Fin 4 → ℕ) (i : Fin 4) : Fin 4 := ⟨_, rank_bound g i⟩

lemma rk_lt {g : Fin 4 → ℕ} (hg : Function.Injective g) (i j : Fin 4) :
    g i < g j ↔ rk g i < rk g j := by
  rw [rank_lt hg]
  rfl

lemma rk_inj {g : Fin 4 → ℕ} (hg : Function.Injective g) : Function.Injective (rk g) := by
  intro i j h
  by_contra hne
  rcases lt_trichotomy (g i) (g j) with h1 | h1 | h1
  · have := (rk_lt hg i j).1 h1; rw [h] at this; exact lt_irrefl _ this
  · exact hne (hg h1)
  · have := (rk_lt hg j i).1 h1; rw [h] at this; exact lt_irrefl _ this

noncomputable def rkP {g : Fin 4 → ℕ} (hg : Function.Injective g) : Perm (Fin 4) :=
  Equiv.ofBijective (rk g) (Finite.injective_iff_bijective.1 (rk_inj hg))

lemma inv_eq {g : Fin 4 → ℕ} (hg : Function.Injective g) (π : Perm (Fin 4)) :
    QMA2ClassicalSep.Main.inversions (g ∘ ⇑π) = invP (rkP hg * π) := by
  unfold QMA2ClassicalSep.Main.inversions invP
  congr 1
  apply Finset.filter_congr
  intro ij _
  simp only [Function.comp_apply, Perm.coe_mul]
  rw [rk_lt hg]
  rfl

lemma sortSign_comp {g : Fin 4 → ℕ} (hg : Function.Injective g) (π : Perm (Fin 4)) :
    QMA2ClassicalSep.Main.sortSign (g ∘ ⇑π) = (Perm.sign π : ℤ) * QMA2ClassicalSep.Main.sortSign g := by
  unfold QMA2ClassicalSep.Main.sortSign
  have h1 : QMA2ClassicalSep.Main.inversions g = invP (rkP hg) := by
    have := inv_eq hg 1
    simpa using this
  rw [inv_eq hg π, h1, invP_mul]

lemma sortSign_sq (g : Fin 4 → ℕ) :
    QMA2ClassicalSep.Main.sortSign g * QMA2ClassicalSep.Main.sortSign g = 1 := by
  unfold QMA2ClassicalSep.Main.sortSign
  rw [← mul_pow]
  norm_num

lemma sum_vanish (x y : Fin 4 → Fin N) (hx : ¬ Function.Injective x) :
    ∑ π : Perm (Fin 4), sg π * (if x ∘ ⇑π = y then (1 : ℂ) else 0) = 0 := by
  obtain ⟨a, b, hab, hne⟩ : ∃ a b, x a = x b ∧ a ≠ b := by
    unfold Function.Injective at hx
    push_neg at hx
    exact hx
  have hxτ : x ∘ ⇑(swap a b) = x := by
    funext i
    simp only [Function.comp_apply, swap_apply_def]
    split_ifs with h1 h2
    · subst h1; exact hab.symm
    · subst h2; exact hab
    · rfl
  set f : Perm (Fin 4) → ℂ := fun π => sg π * (if x ∘ ⇑π = y then (1 : ℂ) else 0) with hf
  have hsum := Equiv.sum_comp (Equiv.mulLeft (swap a b)) f
  have hterm : ∀ π, f ((Equiv.mulLeft (swap a b)) π) = - f π := by
    intro π
    simp only [hf, Equiv.coe_mulLeft, sg_mul, sg_swap hne]
    have : x ∘ ⇑(swap a b * π) = x ∘ ⇑π := by
      rw [Perm.coe_mul, ← Function.comp_assoc, hxτ]
    rw [this]
    ring
  simp only [hterm, Finset.sum_neg_distrib] at hsum
  show ∑ π, f π = 0
  have := hsum
  linear_combination -this / 2


lemma val_vec (p : Ix N) :
    (![p.1.1.val, p.1.2.val, p.2.1.val, p.2.2.val] : Fin 4 → ℕ) = fun k => (sp p k).val := by
  funext k; fin_cases k <;> rfl

lemma set_vec (p : Ix N) :
    ({p.1.1, p.1.2, p.2.1, p.2.2} : Finset (Fin N)) = Finset.univ.image (sp p) := by
  ext y
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro (h | h | h | h)
    · exact ⟨0, h.symm⟩
    · exact ⟨1, h.symm⟩
    · exact ⟨2, h.symm⟩
    · exact ⟨3, h.symm⟩
  · rintro ⟨k, hk⟩
    fin_cases k
    · left; exact hk.symm
    · right; left; exact hk.symm
    · right; right; left; exact hk.symm
    · right; right; right; exact hk.symm

lemma inj_val (p : Ix N) :
    Function.Injective (fun k => (sp p k).val) ↔ Function.Injective (sp p) := by
  constructor
  · intro h a b hab; apply h; simp [hab]
  · intro h a b hab; apply h; exact Fin.ext hab

lemma altQ_eq (Q : Finset (Fin N)) (p : Ix N) :
    QMA2ClassicalSep.Main.altQ N Q p =
      if Function.Injective (sp p) ∧ Finset.univ.image (sp p) = Q then
        (QMA2ClassicalSep.Main.sortSign (fun k => (sp p k).val) : ℂ) / (Real.sqrt 24 : ℂ)
      else 0 := by
  unfold QMA2ClassicalSep.Main.altQ
  simp only [val_vec, set_vec, inj_val]

lemma projAlt_apply (p p' : Ix N) :
    QMA2ClassicalSep.Main.projAlt N p p' =
      ∑ Q ∈ (Finset.univ : Finset (Fin N)).powersetCard 4,
        QMA2ClassicalSep.Main.altQ N Q p * star (QMA2ClassicalSep.Main.altQ N Q p') := by
  unfold QMA2ClassicalSep.Main.projAlt
  simp only [Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply]

lemma exists_perm (x y : Fin 4 → Fin N) (hy : Function.Injective y)
    (hset : Finset.univ.image y = Finset.univ.image x) : ∃ π : Perm (Fin 4), x ∘ ⇑π = y := by
  have hmem : ∀ i, ∃ j, x j = y i := by
    intro i
    have : y i ∈ Finset.univ.image y := Finset.mem_image_of_mem y (Finset.mem_univ i)
    rw [hset] at this
    simpa using this
  choose g hg using hmem
  have ginj : Function.Injective g := by
    intro i j h; apply hy; rw [← hg i, ← hg j, h]
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 ginj), ?_⟩
  funext i; simp [hg]

lemma perm_unique {x : Fin 4 → Fin N} (hx : Function.Injective x) {π π' : Perm (Fin 4)}
    (h : x ∘ ⇑π = x ∘ ⇑π') : π = π' :=
  Equiv.ext fun i => hx (congrFun h i)

lemma image_comp_perm (x : Fin 4 → Fin N) (π : Perm (Fin 4)) :
    Finset.univ.image (x ∘ ⇑π) = Finset.univ.image x := by
  ext z
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
  constructor
  · rintro ⟨k, rfl⟩; exact ⟨π k, rfl⟩
  · rintro ⟨k, rfl⟩; exact ⟨π.symm k, by simp⟩

lemma projAlt_eq (p p' : Ix N) : QMA2ClassicalSep.Main.projAlt N p p' = PiA N p p' := by
  rw [projAlt_apply]
  simp only [altQ_eq]
  by_cases hx : Function.Injective (sp p)
  · rw [Finset.sum_eq_single (Finset.univ.image (sp p))]
    · rw [if_pos ⟨hx, rfl⟩]
      by_cases hy : Function.Injective (sp p') ∧ Finset.univ.image (sp p') = Finset.univ.image (sp p)
      · rw [if_pos hy]
        obtain ⟨π0, hπ0⟩ := exists_perm (sp p) (sp p') hy.1 hy.2
        have hPi : PiA N p p' = (1 / 24) * sg π0 := by
          unfold PiA
          rw [Finset.sum_eq_single π0]
          · simp [hπ0]
          · intro π _ hne
            rw [if_neg, mul_zero]
            intro h
            exact hne (perm_unique hx (h.trans hπ0.symm))
          · simp
        rw [hPi]
        have hvy : (fun k => (sp p' k).val) = (fun k => (sp p k).val) ∘ ⇑π0 := by
          funext k; simp [← hπ0]
        have hvinj : Function.Injective (fun k => (sp p k).val) := (inj_val p).2 hx
        rw [hvy, sortSign_comp hvinj π0]
        have hsq := sortSign_sq (fun k => (sp p k).val)
        set s := QMA2ClassicalSep.Main.sortSign (fun k => (sp p k).val) with hs
        have hsqC : (s : ℂ) * (s : ℂ) = 1 := by exact_mod_cast hsq
        have h24 : (Real.sqrt 24 : ℂ) * (Real.sqrt 24 : ℂ) = 24 := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
        have hstar : star ((((Perm.sign π0 : ℤ) * s : ℤ) : ℂ) / (Real.sqrt 24 : ℂ)) =
            (((Perm.sign π0 : ℤ) : ℂ) * (s : ℂ)) / (Real.sqrt 24 : ℂ) := by
          rw [star_div₀]
          simp [Complex.conj_ofReal]
        rw [hstar]
        have hne : (Real.sqrt 24 : ℂ) ≠ 0 := by
          intro h
          have := h24; rw [h, zero_mul] at this; norm_num at this
        unfold sg
        field_simp
        linear_combination 24 * hsqC - h24
      · rw [if_neg hy]
        have hPi : PiA N p p' = 0 := by
          unfold PiA
          rw [Finset.sum_eq_zero, mul_zero]
          intro π _
          rw [if_neg, mul_zero]
          intro h
          apply hy
          refine ⟨?_, ?_⟩
          · rw [← h]; exact hx.comp π.injective
          · rw [← h]; exact image_comp_perm (sp p) π
        rw [hPi]; simp
    · intro Q _ hQ
      rw [if_neg, zero_mul]
      rintro ⟨_, h⟩
      exact hQ h.symm
    · intro hnot
      exfalso; apply hnot
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      rw [Finset.card_image_of_injective _ hx]
      simp
  · rw [Finset.sum_eq_zero]
    · unfold PiA; rw [sum_vanish (sp p) (sp p') hx, mul_zero]
    · intro Q _
      rw [if_neg (fun h => hx h.1), zero_mul]

end BGH41

open QMA2ClassicalSep.Main
theorem solution (N : ℕ) : hSep (projAlt N) ≤ 1 / 3 := by
  unfold hSep
  apply Real.sSup_le
  · rintro e ⟨α, β, hα, hβ, rfl⟩
    unfold expect
    have hM : projAlt N = BGH41.PiA N := by
      ext p p'; exact BGH41.projAlt_eq p p'
    rw [hM, BGH41.quad_PiA]
    have hc := BGH41.core α β hα hβ
    have : (BGH41.T (BGH41.W α β) (BGH41.W α β) / 24).re =
        (BGH41.T (BGH41.W α β) (BGH41.W α β)).re / 24 := by
      simp
    rw [this]
    linarith
  · norm_num
