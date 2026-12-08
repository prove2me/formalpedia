-- Prove2me | solution 1 for NondetConn.rectangle_restrict_le
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T01:48:05.654509+00:00
-- url     : https://prove2.me/submissions/90fc4810-de74-44df-8911-e2e0f9821603

import Mathlib
import Definitions.hex_f5.hex_45.Def_NondetConn_bConn
import Definitions.hex_3b.hex_df.Def_NondetConn_S
import Definitions.hex_bc.hex_88.Def_NondetConn_Auv
import Definitions.hex_54.hex_f0.Def_NondetConn_Buv
import Definitions.hex_a2.hex_17.Def_NondetConn_restrictAt

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
open scoped Classical

namespace NC44
open NondetConn Equiv

variable {n : ℕ} (a b : Perm (Fin n)) (u : Fin n)

/-- The value of `b̂⁻¹â` in terms of `σ = b⁻¹a`. -/
lemma val_eq (x : {x : Fin n // x ≠ u}) :
    (((restrictAt a u).trans (shortcut b u (a u)).symm) x).val =
      if b.symm (a x.val) = u then b.symm (a u) else b.symm (a x.val) := by
  simp only [Equiv.trans_apply, restrictAt, shortcut, Equiv.subtypeEquiv_symm,
    Equiv.subtypeEquiv_apply, Equiv.Perm.mul_def, Equiv.symm_trans_apply,
    Equiv.symm_swap]
  have hx : a x.val ≠ a u := fun h => x.2 (a.injective h)
  by_cases h : b.symm (a x.val) = u
  · rw [if_pos h]
    have : a x.val = b u := by have := congrArg b h; simpa using this
    rw [this, Equiv.swap_apply_left]
  · rw [if_neg h]
    have h1 : a x.val ≠ b u := fun h' => h (by rw [h']; simp)
    rw [Equiv.swap_apply_of_ne_of_ne h1 hx]

theorem main (hc : conn a b) : conn (restrictAt a u) (shortcut b u (a u)) := by
  set σ : Perm (Fin n) := a.trans b.symm with hσ
  set τ : Perm {x : Fin n // x ≠ u} := (restrictAt a u).trans (shortcut b u (a u)).symm with hτ
  have hv : ∀ x : {x : Fin n // x ≠ u}, (τ x).val = if σ x.val = u then σ u else σ x.val := by
    intro x; exact val_eq a b u x
  have ps : ∀ (k : ℕ) (y : Fin n), (σ ^ (k + 1)) y = σ ((σ ^ k) y) := by
    intro k y; rw [pow_succ', Perm.mul_apply]
  have step : ∀ (x y y' : {x : Fin n // x ≠ u}), Perm.SameCycle τ x y → τ y = y' →
      Perm.SameCycle τ x y' := by
    intro x y y' h e; rw [← e]; exact Perm.sameCycle_apply_right.mpr h
  have claim : ∀ k : ℕ, ∀ x : {x : Fin n // x ≠ u}, ∀ hk : (σ ^ k) x.val ≠ u,
      Perm.SameCycle τ x ⟨(σ ^ k) x.val, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro x hk
      rcases k with _ | k
      · exact Perm.SameCycle.refl _ _
      · by_cases hk' : (σ ^ k) x.val = u
        · rcases k with _ | k
          · exact absurd hk' x.2
          · have hz : (σ ^ k) x.val ≠ u := by
              intro hz
              have h1 : σ u = u := by rw [ps, hz] at hk'; exact hk'
              have h2 : (σ ^ k) u = u := by
                have : ∀ j : ℕ, (σ ^ j) u = u := by
                  intro j; induction j with
                  | zero => rfl
                  | succ j ihj => rw [ps, ihj, h1]
                exact this k
              exact x.2 ((σ ^ k).injective (hz.trans h2.symm))
            apply step x _ _ (ih k (by omega) x hz)
            apply Subtype.ext
            rw [hv]
            simp only
            rw [← ps, if_pos hk', ps (k + 1), hk']
        · apply step x _ _ (ih k (by omega) x hk')
          apply Subtype.ext
          rw [hv]
          simp only
          rw [← ps, if_neg hk, ps]
  intro x x'
  obtain ⟨k, hk⟩ := (hc x.val x'.val).exists_nat_pow_eq
  have hk2 : (σ ^ k) x.val ≠ u := by rw [hk]; exact x'.2
  have := claim k x hk2
  have he : (⟨(σ ^ k) x.val, hk2⟩ : {x : Fin n // x ≠ u}) = x' := Subtype.ext hk
  rw [he] at this
  exact this

end NC44

namespace NCR
open NondetConn Equiv

lemma cyc_conn {n : ℕ} (σ : Perm (Fin n)) (h : σ.cycleType = {n}) :
    ∀ x x' : Fin n, Perm.SameCycle σ x x' := by
  have hc : σ.IsCycle := by rw [← Perm.card_cycleType_eq_one, h]; simp
  have hs : σ.support.card = n := by
    have := hc.cycleType
    rw [h] at this
    exact (Multiset.singleton_inj.mp this).symm
  have hu : σ.support = Finset.univ := Finset.eq_univ_of_card _ (by rw [hs, Fintype.card_fin])
  intro x x'
  have hx : x ∈ σ.support := by rw [hu]; exact Finset.mem_univ _
  have hx' : x' ∈ σ.support := by rw [hu]; exact Finset.mem_univ _
  exact hc.sameCycle (Perm.mem_support.mp hx) (Perm.mem_support.mp hx')

/-- The single-cycle permutations. -/
noncomputable def C (n : ℕ) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun σ => ∀ x x' : Fin n, Perm.SameCycle σ x x'

lemma card_C (n : ℕ) (hn : 1 ≤ n) : (n - 1).factorial ≤ (C n).card := by
  rcases Nat.lt_or_ge n 2 with h | h
  · have : n = 1 := by omega
    subst this
    simp only [Nat.sub_self, Nat.factorial_zero]
    apply Finset.card_pos.mpr
    refine ⟨1, ?_⟩
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    intro x x'
    have : x = x' := Subsingleton.elim _ _
    subst this; exact Perm.SameCycle.refl _ _
  · have hcard := Perm.card_of_cycleType_singleton (α := Fin n) h (by simp)
    simp only [Fintype.card_fin, Nat.choose_self, mul_one] at hcard
    rw [← hcard]
    apply Finset.card_le_card
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
    exact cyc_conn σ hσ


lemma maxRect_pos (m : ℕ) : 1 ≤ maxRect m := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Perm (Fin m), ∀ x x' : Fin m, Perm.SameCycle σ x x' := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; exact ⟨1, fun x => x.elim0⟩
    · obtain ⟨σ, hσ⟩ := Finset.card_pos.mp (lt_of_lt_of_le (Nat.factorial_pos _) (card_C m h))
      exact ⟨σ, (Finset.mem_filter.mp hσ).2⟩
  unfold maxRect
  have := Finset.le_sup (f := fun p : Finset (Perm (Fin m)) × Finset (Perm (Fin m)) =>
      p.1.card * p.2.card) (s := (Finset.univ : Finset (Finset (Perm (Fin m)) ×
        Finset (Perm (Fin m)))).filter (fun p => ∀ a ∈ p.1, ∀ b ∈ p.2, bConn m a b))
      (b := ({σ}, {1})) (by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        intro a ha b hb
        rw [ha, hb]
        show ∀ x x', Perm.SameCycle (σ.trans (1 : Perm (Fin m)).symm) x x'
        have : σ.trans (1 : Perm (Fin m)).symm = σ := by ext x; simp [Equiv.Perm.one_symm]
        rw [this]; exact hσ)
  simpa using this

/-- Transport of single-cycledness along an equivalence. -/
lemma conj_cycle {X Y : Type*} [Finite X] (e : X ≃ Y) (τ : Perm X)
    (h : ∀ x x', Perm.SameCycle τ x x') :
    ∀ y y', Perm.SameCycle ((e.symm.trans τ).trans e) y y' := by
  intro y y'
  have hp : ∀ (k : ℕ) (x : X), (((e.symm.trans τ).trans e) ^ k) (e x) = e ((τ ^ k) x) := by
    intro k; induction k with
    | zero => intro x; rfl
    | succ k ih => intro x; rw [pow_succ', Perm.mul_apply, ih, pow_succ', Perm.mul_apply]; simp
  obtain ⟨k, hk⟩ := (h (e.symm y) (e.symm y')).exists_nat_pow_eq
  refine ⟨k, ?_⟩
  rw [zpow_natCast]
  have := hp k (e.symm y)
  rw [Equiv.apply_symm_apply, hk, Equiv.apply_symm_apply] at this
  exact this

lemma short_self {n : ℕ} (a : Perm (Fin n)) (u : Fin n) :
    shortcut a u (a u) = restrictAt a u := by
  ext x; simp [shortcut, restrictAt]

theorem main (n : ℕ) (𝒜 ℬ : Finset (Perm (Fin n)))
    (hrect : ∀ a ∈ 𝒜, ∀ b ∈ ℬ, bConn n a b) (u v : Fin n) (huv : ∃ a ∈ 𝒜, a u = v) :
    Real.logb 2 (((Auv 𝒜 u v).card * (Buv ℬ u v).card : ℕ) : ℝ) ≤ S (n - 1) := by
  cases n with
  | zero => exact u.elim0
  | succ m =>
  simp only [Nat.add_sub_cancel]
  let eu : {x : Fin (m + 1) // x ≠ u} ≃ Fin m := (finSuccAboveEquiv u).symm
  let ev : {y : Fin (m + 1) // y ≠ v} ≃ Fin m := (finSuccAboveEquiv v).symm
  let ψ : Perm (Fin (m + 1)) → Perm (Fin m) := fun b => (eu.symm.trans (shortcut b u v)).trans ev
  let A' := (𝒜.filter (fun a => a u = v)).image ψ
  let B' := ℬ.image ψ
  have hA : (Auv 𝒜 u v).card ≤ A'.card := by
    let h : Perm (Fin m) → ({x : Fin (m + 1) // x ≠ u} → Fin (m + 1)) :=
      fun π x => (ev.symm (π (eu x))).val
    have : Auv 𝒜 u v = A'.image h := by
      unfold Auv
      simp only [A', Finset.image_image]
      apply Finset.image_congr
      intro a ha
      have hav : a u = v := (Finset.mem_filter.mp ha).2
      funext x
      simp [h, ψ, shortcut, hav]
    rw [this]; exact Finset.card_image_le
  have hB : (Buv ℬ u v).card ≤ B'.card := by
    let h : Perm (Fin m) → ({x : Fin (m + 1) // x ≠ u} ≃ {y : Fin (m + 1) // y ≠ v}) :=
      fun π => eu.trans (π.trans ev.symm)
    have : Buv ℬ u v = B'.image h := by
      unfold Buv
      simp only [B', Finset.image_image]
      apply Finset.image_congr
      intro b _
      ext x
      simp [h, ψ]
    rw [this]; exact Finset.card_image_le
  have hrect' : ∀ a' ∈ A', ∀ b' ∈ B', bConn m a' b' := by
    intro a' ha' b' hb'
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp ha'
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hb'
    have hav : a u = v := (Finset.mem_filter.mp ha).2
    have ha𝒜 : a ∈ 𝒜 := (Finset.mem_filter.mp ha).1
    have hc : conn (shortcut a u v) (shortcut b u v) := by
      subst hav
      rw [short_self]
      exact NC44.main a b u (hrect a ha𝒜 b hb)
    have he : (ψ a).trans (ψ b).symm =
        (eu.symm.trans ((shortcut a u v).trans (shortcut b u v).symm)).trans eu := by
      ext z; simp [ψ]
    show ∀ z z', Perm.SameCycle ((ψ a).trans (ψ b).symm) z z'
    rw [he]
    exact conj_cycle eu _ hc
  have hprod : A'.card * B'.card ≤ maxRect m := by
    unfold maxRect
    exact Finset.le_sup (f := fun p : Finset (Perm (Fin m)) × Finset (Perm (Fin m)) =>
      p.1.card * p.2.card) (b := (A', B'))
      (by simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hrect')
  have hle : (Auv 𝒜 u v).card * (Buv ℬ u v).card ≤ maxRect m :=
    (Nat.mul_le_mul hA hB).trans hprod
  have hM := maxRect_pos m
  unfold S
  rcases Nat.eq_zero_or_pos ((Auv 𝒜 u v).card * (Buv ℬ u v).card) with h0 | h0
  · rw [h0]; simp only [Nat.cast_zero, Real.logb_zero]
    exact Real.logb_nonneg (by norm_num) (by exact_mod_cast hM)
  · exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast h0) (by exact_mod_cast hle)

end NCR

open NondetConn in
theorem solution (n : ℕ) (𝒜 ℬ : Finset (Equiv.Perm (Fin n)))
    (hrect : ∀ a ∈ 𝒜, ∀ b ∈ ℬ, bConn n a b) (u v : Fin n) (huv : ∃ a ∈ 𝒜, a u = v) :
    Real.logb 2 (((Auv 𝒜 u v).card * (Buv ℬ u v).card : ℕ) : ℝ) ≤ S (n - 1) :=
  NCR.main n 𝒜 ℬ hrect u v huv

