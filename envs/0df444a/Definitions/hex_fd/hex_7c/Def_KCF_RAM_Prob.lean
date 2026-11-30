-- Prove2me | Definitions.hex_fd.hex_7c.Def_KCF_RAM_Prob
-- name    : KCF_RAM_Prob
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T17:42:53.013116+00:00
-- url     : https://prove2.me/theorems/fd7c55f0-47f6-4e66-b75f-7a3e392e090e
-- title:
--   Randomized executions of structured RAM code
-- statement:
--   Facts about executions of structured RAM code that read random coins: determinism of the semantics, locality in the coin string, and expectations and probabilities over uniformly random coin strings (independence of disjoint coin blocks and a bind rule).
--
--   These are used to analyse randomized algorithms on the platform's RAM model.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Infrastructure for the CongruencyTU RAM model used by the mission's algorithmic statements (Definitions.Def_KColoringFaster_ListBootstrap_Algorithms: DetPolyComputes, RunBounded, outputAfter).

import Mathlib
import Definitions.hex_42.hex_3e.Def_KCF_RAM_Core

open Classical

/-! # Coins: determinism, locality, and expectations over coin strings -/

namespace KColoringFaster.RAM

open CongruencyTU

/-! ## Determinism and coin locality of the big-step semantics -/

theorem opApply_coinsRead (c : ℕ → Bool) (i : Instr) (m : MS) :
    m.coinsRead ≤ (opApply c i m).coinsRead ∧
      (opApply c i m).coinsRead - m.coinsRead ≤ (opApply c i m).cost - m.cost := by
  cases i <;> simp [opApply, MS.set]

theorem opApply_congr (c c' : ℕ → Bool) (i : Instr) (m : MS)
    (h : ∀ j, m.coinsRead ≤ j → j < (opApply c i m).coinsRead → c' j = c j) :
    opApply c' i m = opApply c i m := by
  cases i <;> simp only [opApply] at h ⊢
  rename_i d
  rw [h m.coinsRead le_rfl (by simp [MS.set])]

theorem Exec.coins_mono {W : ℕ} {c : ℕ → Bool} {a : Code} {m m' : MS} (h : Exec W c a m m') :
    m.coinsRead ≤ m'.coinsRead ∧ m'.coinsRead - m.coinsRead ≤ m'.cost - m.cost := by
  induction h with
  | skip => simp
  | op i m _ _ => exact opApply_coinsRead c i m
  | seq _ _ _ _ _ h1 h2 ih1 ih2 =>
    have := h1.cost_le; have := h2.cost_le; omega
  | iteT _ _ _ _ _ _ _ h ih => have := h.cost_le; simp [MS.tick] at *; omega
  | iteF _ _ _ _ _ _ _ h ih => have := h.cost_le; simp [MS.tick] at *; omega
  | loopT _ _ _ _ _ _ _ h1 h2 ih1 ih2 =>
    have := h1.cost_le; have := h2.cost_le; simp [MS.tick] at *; omega
  | loopF => simp [MS.tick]

theorem Exec.coins {W : ℕ} {c : ℕ → Bool} {a : Code} {m m' : MS} (h : Exec W c a m m')
    (c' : ℕ → Bool) (hc : ∀ j, m.coinsRead ≤ j → j < m'.coinsRead → c' j = c j) :
    Exec W c' a m m' := by
  induction h with
  | skip m => exact .skip m
  | op i m hi hb =>
    have e := opApply_congr c c' i m hc
    rw [← e] at hb ⊢
    exact .op i m hi hb
  | seq a b m1 m2 m3 h1 h2 ih1 ih2 =>
    have k1 := h1.coins_mono; have k2 := h2.coins_mono
    exact .seq a b m1 m2 m3 (ih1 fun j hj1 hj2 => hc j hj1 (by omega))
      (ih2 fun j hj1 hj2 => hc j (by omega) hj2)
  | iteT x y a b m m' hxy h ih =>
    exact .iteT x y a b m m' hxy (ih fun j hj1 hj2 => hc j (by simpa [MS.tick] using hj1) hj2)
  | iteF x y a b m m' hxy h ih =>
    exact .iteF x y a b m m' hxy (ih fun j hj1 hj2 =>
      hc j (by simpa [MS.tick] using hj1) (by simpa [MS.tick] using hj2))
  | loopT x y body m m1 m2 hxy h1 h2 ih1 ih2 =>
    have k1 := h1.coins_mono; have k2 := h2.coins_mono
    simp only [MS.tick] at k1 k2
    exact .loopT x y body m m1 m2 hxy
      (ih1 fun j hj1 hj2 => hc j (by simpa [MS.tick] using hj1) (by omega))
      (ih2 fun j hj1 hj2 => hc j (by simp [MS.tick] at hj1; omega) hj2)
  | loopF x y body m hxy => exact .loopF x y body m hxy

theorem Exec.det {W : ℕ} {c : ℕ → Bool} {a : Code} {m m1 m2 : MS} (h1 : Exec W c a m m1)
    (h2 : Exec W c a m m2) : m1 = m2 := by
  induction h1 generalizing m2 with
  | skip => cases h2; rfl
  | op => cases h2; rfl
  | seq a b _ _ _ _ _ ih1 ih2 =>
    cases h2 with
    | seq _ _ _ m2' _ h1' h2' => exact ih2 (ih1 h1' ▸ h2')
  | iteT x y a b m m' hxy _ ih =>
    cases h2 with
    | iteT _ _ _ _ _ _ _ h' => exact ih h'
    | iteF _ _ _ _ _ _ hn _ => exact absurd hxy hn
  | iteF x y a b m m' hxy _ ih =>
    cases h2 with
    | iteT _ _ _ _ _ _ hn _ => exact absurd hn hxy
    | iteF _ _ _ _ _ _ _ h' => rw [ih h']
  | loopT x y body m m1 m2 hxy _ _ ih1 ih2 =>
    cases h2 with
    | loopT _ _ _ _ m1' _ _ hb' hl' => exact ih2 (ih1 hb' ▸ hl')
    | loopF _ _ _ _ hn => exact absurd hxy hn
  | loopF x y body m hxy =>
    cases h2 with
    | loopT _ _ _ _ _ _ hn _ _ => exact absurd hn hxy
    | loopF => rfl

/-! ## Expectations over coin strings -/

/-- Expectation of `X` over uniformly random coin strings of length `N` (extended by `false`). -/
noncomputable def ex (N : ℕ) (X : (ℕ → Bool) → ℝ) : ℝ :=
  (∑ c : Fin N → Bool, X (extendCoins c)) / 2 ^ N

/-- Probability of an event over coin strings of length `N`. -/
noncomputable def pr (N : ℕ) (E : (ℕ → Bool) → Prop) : ℝ :=
  ex N fun c => if E c then 1 else 0

/-- `X` only depends on the coins with index `< r`. -/
def DepBelow (r : ℕ) {α : Type*} (X : (ℕ → Bool) → α) : Prop :=
  ∀ c c', (∀ i, i < r → c i = c' i) → X c = X c'

/-- `X` only depends on the coins with index in `[r, N)`. -/
def DepIn (r N : ℕ) {α : Type*} (X : (ℕ → Bool) → α) : Prop :=
  ∀ c c', (∀ i, r ≤ i → i < N → c i = c' i) → X c = X c'

theorem pr_eq_frac (N : ℕ) (E : (ℕ → Bool) → Prop) :
    pr N E = ((Finset.univ.filter fun c : Fin N → Bool => E (extendCoins c)).card : ℝ) / 2 ^ N := by
  unfold pr ex
  rw [Finset.sum_boole]

theorem extendCoins_append_lt {r s : ℕ} (u : Fin r → Bool) (v : Fin s → Bool) (i : ℕ) (hi : i < r) :
    extendCoins (Fin.append u v) i = extendCoins u i := by
  simp only [extendCoins, hi, dif_pos, show i < r + s by omega]
  have := Fin.append_left u v ⟨i, hi⟩
  simpa [Fin.castAdd] using this

theorem extendCoins_append_ge {r s : ℕ} (u u' : Fin r → Bool) (v : Fin s → Bool) (i : ℕ)
    (hi : r ≤ i) : extendCoins (Fin.append u v) i = extendCoins (Fin.append u' v) i := by
  unfold extendCoins
  split_ifs with h
  · have e : (⟨i, h⟩ : Fin (r + s)) = Fin.natAdd r ⟨i - r, by omega⟩ := by
      ext; simp; omega
    rw [e, Fin.append_right, Fin.append_right]
  · rfl

/-- Sum over strings of length `r + s` split as prefix/suffix. -/
theorem sum_split (r s : ℕ) (X : (Fin (r + s) → Bool) → ℝ) :
    ∑ c : Fin (r + s) → Bool, X c = ∑ u : Fin r → Bool, ∑ v : Fin s → Bool, X (Fin.append u v) := by
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv (Fin.appendEquiv r s) _ _ (fun _ => rfl)).symm

/-- Independence of a prefix-measurable and a suffix-measurable function. -/
theorem ex_mul_indep (r N : ℕ) (hr : r ≤ N) (A Y : (ℕ → Bool) → ℝ) (hA : DepBelow r A)
    (hY : DepIn r N Y) : ex N (fun c => A c * Y c) = ex N A * ex N Y := by
  obtain ⟨s, rfl⟩ : ∃ s, N = r + s := ⟨N - r, by omega⟩
  let u0 : Fin r → Bool := fun _ => false
  have hAe : ∀ u (v : Fin s → Bool), A (extendCoins (Fin.append u v)) = A (extendCoins u) :=
    fun u v => hA _ _ fun i hi => extendCoins_append_lt u v i hi
  have hYe : ∀ u (v : Fin s → Bool), Y (extendCoins (Fin.append u v)) =
      Y (extendCoins (Fin.append u0 v)) :=
    fun u v => hY _ _ fun i hi _ => extendCoins_append_ge u u0 v i hi
  unfold ex
  rw [sum_split, sum_split, sum_split]
  simp only [hAe, hYe]
  set SA := ∑ u : Fin r → Bool, A (extendCoins u)
  set SY := ∑ v : Fin s → Bool, Y (extendCoins (Fin.append u0 v))
  have e1 : ∑ u : Fin r → Bool, ∑ v : Fin s → Bool, A (extendCoins u) *
      Y (extendCoins (Fin.append u0 v)) = SA * SY := by rw [Finset.sum_mul_sum]
  have e2 : ∑ u : Fin r → Bool, ∑ _v : Fin s → Bool, A (extendCoins u) = 2 ^ s * SA := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, SA, Finset.mul_sum]
    push_cast; rfl
  have e3 : ∑ _u : Fin r → Bool, ∑ v : Fin s → Bool, Y (extendCoins (Fin.append u0 v)) =
      2 ^ r * SY := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul, SY]
    push_cast; rfl
  rw [e1, e2, e3, pow_add]
  field_simp

/-- A stopping time: `F c` reads coins below `(F c).coinsRead ≤ N` only. -/
def StopT (N : ℕ) (F : (ℕ → Bool) → MS) : Prop :=
  (∀ c, (F c).coinsRead ≤ N) ∧ ∀ c c', (∀ i, i < (F c).coinsRead → c i = c' i) → F c' = F c

/-- The finite set of values a function takes on coin strings of length `N`. -/
noncomputable def vals (N : ℕ) {α : Type*} (F : (ℕ → Bool) → α) : Finset α :=
  Finset.univ.image fun c : Fin N → Bool => F (extendCoins c)

theorem ex_sum_vals (N : ℕ) {α : Type*} (F : (ℕ → Bool) → α) (X : (ℕ → Bool) → ℝ) :
    ex N X = ∑ σ ∈ vals N F, ex N (fun c => if F c = σ then X c else 0) := by
  unfold ex vals
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  simp only [Finset.sum_ite_eq]
  rw [if_pos (Finset.mem_image_of_mem _ (Finset.mem_univ c))]

/-- **Bind rule.** For a stopping time `F` and a family `Y σ` depending only on coins in
`[σ.coinsRead, N)`, the expectation of `Y (F c) c` splits along the values of `F`. -/
theorem ex_bind (N : ℕ) (F : (ℕ → Bool) → MS) (hF : StopT N F)
    (Y : MS → (ℕ → Bool) → ℝ) (hY : ∀ σ, DepIn σ.coinsRead N (Y σ)) :
    ex N (fun c => Y (F c) c) =
      ∑ σ ∈ vals N F, pr N (fun c => F c = σ) * ex N (Y σ) := by
  rw [ex_sum_vals N F]
  apply Finset.sum_congr rfl
  intro σ hσ
  have h1 : (fun c => if F c = σ then Y (F c) c else 0) =
      fun c => (if F c = σ then (1 : ℝ) else 0) * Y σ c := by
    funext c; split_ifs with h <;> simp [h]
  rw [h1]
  by_cases hr : σ.coinsRead ≤ N
  · unfold pr
    apply ex_mul_indep σ.coinsRead N hr _ _ _ (hY σ)
    intro c c' hcc
    by_cases h : F c = σ
    · have : F c' = F c := hF.2 c c' (by rw [h]; exact hcc)
      simp [h, this]
    · by_cases h' : F c' = σ
      · have : F c = F c' := hF.2 c' c (by rw [h']; exact fun i hi => (hcc i hi).symm)
        exact absurd (this.trans h') h
      · simp [h, h']
  · exfalso
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hσ
    exact hr (hF.1 _)

theorem ex_congr {N : ℕ} {X Y : (ℕ → Bool) → ℝ} (h : ∀ c : Fin N → Bool, X (extendCoins c) = Y (extendCoins c)) :
    ex N X = ex N Y := by
  unfold ex; congr 1; exact Finset.sum_congr rfl fun c _ => h c

theorem ex_mono {N : ℕ} {X Y : (ℕ → Bool) → ℝ}
    (h : ∀ c : Fin N → Bool, X (extendCoins c) ≤ Y (extendCoins c)) : ex N X ≤ ex N Y := by
  unfold ex
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact Finset.sum_le_sum fun c _ => h c

theorem ex_const (N : ℕ) (a : ℝ) : ex N (fun _ => a) = a := by
  unfold ex; simp [Finset.card_univ]

theorem ex_add (N : ℕ) (X Y : (ℕ → Bool) → ℝ) : ex N (fun c => X c + Y c) = ex N X + ex N Y := by
  unfold ex; rw [Finset.sum_add_distrib, add_div]

theorem ex_smul (N : ℕ) (a : ℝ) (X : (ℕ → Bool) → ℝ) : ex N (fun c => a * X c) = a * ex N X := by
  unfold ex; rw [← Finset.mul_sum, mul_div_assoc]

theorem pr_nonneg (N : ℕ) (E : (ℕ → Bool) → Prop) : 0 ≤ pr N E := by
  unfold pr ex; apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg fun c _ => by dsimp only; split_ifs <;> norm_num

theorem sum_pr_vals (N : ℕ) {α : Type*} (F : (ℕ → Bool) → α) :
    ∑ σ ∈ vals N F, pr N (fun c => F c = σ) = 1 := by
  have := ex_sum_vals N F (fun _ => 1)
  rw [ex_const] at this
  rw [this]; rfl

end KColoringFaster.RAM


