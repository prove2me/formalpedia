-- Prove2me | solution 1 for NondetConn.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T01:51:31.551399+00:00
-- url     : https://prove2.me/submissions/84ec1b64-c8f1-4869-af4c-1b9e6a97db7a

import Mathlib
import Definitions.hex_f5.hex_45.Def_NondetConn_bConn
import Definitions.hex_ea.hex_8c.Def_NondetConn_shortcut
import Definitions.hex_7e.hex_1a.Def_NondetConn_W

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace NC45
open NondetConn Equiv

variable {n : ℕ}

/-- If `κσ` is still a single cycle, where `κ = (w ↦ u ↦ y ↦ w)`, then `w, u, y` follow the
cyclic order `(w u y)` along `σ`. -/
lemma key (σ : Perm (Fin n)) (w u y : Fin n) (hwu : w ≠ u) (hwy : w ≠ y) (huy : u ≠ y)
    (hσ : ∀ x x', Perm.SameCycle σ x x')
    (hσ' : ∀ x x', Perm.SameCycle ((swap u y * swap w y) * σ) x x') :
    cyclicOrder σ w u y := by
  classical
  set τ := (swap u y * swap w y) * σ with hτ
  have hκ : ∀ z, z ≠ w → z ≠ u → z ≠ y → (swap u y * swap w y) z = z := by
    intro z h1 h2 h3
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne h1 h3, swap_apply_of_ne_of_ne h2 h3]
  have hκy : (swap u y * swap w y) y = w := by
    rw [Perm.mul_apply, swap_apply_right, swap_apply_of_ne_of_ne hwu hwy]
  have hex : ∃ j, (σ ^ j) w = y := (hσ w y).exists_nat_pow_eq
  let j := Nat.find hex
  have hj : (σ ^ j) w = y := Nat.find_spec hex
  have hjmin : ∀ k < j, (σ ^ k) w ≠ y := fun k hk => Nat.find_min hex hk
  have hj0 : 0 < j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · rw [h] at hj; exact absurd hj hwy
    · exact h
  by_contra hco
  have hnu : ∀ i, 0 < i → i < j → (σ ^ i) w ≠ u := by
    intro i hi hij hu
    exact hco ⟨i, j, hi, hij, hu, hj, hjmin⟩
  have hnw : ∀ i, 0 < i → i < j → (σ ^ i) w ≠ w := by
    intro i hi hij hw
    apply hjmin (j - i) (by omega)
    have : (σ ^ (j - i)) ((σ ^ i) w) = (σ ^ j) w := by
      rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hij.le]
    rw [hw] at this; rw [this, hj]
  have hagree : ∀ k < j, (τ ^ k) w = (σ ^ k) w := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [pow_succ', Perm.mul_apply, ih (by omega), hτ, Perm.mul_apply, ← Perm.mul_apply σ,
        ← pow_succ']
      exact hκ _ (hnw _ (by omega) hk) (hnu _ (by omega) hk) (hjmin _ hk)
  have hper : (τ ^ j) w = w := by
    obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [hj', pow_succ', Perm.mul_apply, hagree j' (by omega), hτ, Perm.mul_apply,
      ← Perm.mul_apply σ, ← pow_succ', ← hj', hj, hκy]
  obtain ⟨z, hz⟩ := hσ' w u
  have hjz : (j : ℤ) ≠ 0 := by exact_mod_cast hj0.ne'
  have hsplit : τ ^ z = τ ^ (z % (j : ℤ)) * (τ ^ (j : ℤ)) ^ (z / (j : ℤ)) := by
    rw [← zpow_mul, ← zpow_add, Int.emod_add_mul_ediv]
  have hfix : ((τ ^ (j : ℤ)) ^ (z / (j : ℤ))) w = w :=
    Perm.zpow_apply_eq_self_of_apply_eq_self (by rw [zpow_natCast]; exact hper) _
  rw [hsplit, Perm.mul_apply, hfix] at hz
  have hnn : 0 ≤ z % (j : ℤ) := Int.emod_nonneg _ hjz
  have hlt : z % (j : ℤ) < j := Int.emod_lt_of_pos _ (by exact_mod_cast hj0)
  set r := (z % (j : ℤ)).toNat with hr
  have hrz : (r : ℤ) = z % (j : ℤ) := Int.toNat_of_nonneg hnn
  rw [← hrz, zpow_natCast, hagree r (by omega)] at hz
  rcases Nat.eq_zero_or_pos r with h0 | h0
  · rw [h0] at hz; exact hwu hz
  · exact hnu r h0 (by omega) hz

/-- Shortcut equality pins down `b'` from `b` and `b' u`. -/
lemma eq_of_short (b b' : Perm (Fin n)) (u v : Fin n)
    (h : shortcut b' u v = shortcut b u v) :
    ∀ x, swap (b' u) v (b' x) = swap (b u) v (b x) := by
  intro x
  by_cases hx : x = u
  · subst hx; simp
  · have := congrArg (fun e : {x : Fin n // x ≠ u} ≃ {y : Fin n // y ≠ v} => (e ⟨x, hx⟩).val) h
    simpa [shortcut] using this

theorem main (𝒜 ℬ : Finset (Perm (Fin n)))
    (hrect : ∀ a ∈ 𝒜, ∀ b ∈ ℬ, bConn n a b) (u v : Fin n) (huv : ∃ a ∈ 𝒜, a u = v)
    (b : Perm (Fin n)) (hb : b ∈ ℬ) :
    (ℬ.filter (fun b' => shortcut b' u v = shortcut b u v)).card ≤ (W 𝒜 b u (b⁻¹ v)).card + 1 := by
  classical
  set F := ℬ.filter (fun b' => shortcut b' u v = shortcut b u v)
  have hmaps : ∀ b' ∈ F, b⁻¹ (b' u) ∈ insert u (W 𝒜 b u (b⁻¹ v)) := by
    intro b' hb'
    obtain ⟨hb'ℬ, hsh⟩ := Finset.mem_filter.mp hb'
    have hrel := eq_of_short b b' u v hsh
    set c := b' u with hc
    by_cases hcu : c = b u
    · rw [hcu]; simp
    · apply Finset.mem_insert_of_mem
      obtain ⟨a₀, ha₀, ha₀u⟩ := huv
      have hcv : c ≠ v := by
        intro hcv
        -- then b' ⁻¹ a₀ fixes u, contradicting connectivity
        have hfix : (a₀.trans b'.symm) u = u := by
          simp only [Equiv.trans_apply, ha₀u, ← hcv, hc, Equiv.symm_apply_apply]
        have hcon := hrect a₀ ha₀ b' hb'ℬ
        obtain ⟨z, hz⟩ := hcon u (b⁻¹ c)
        rw [Perm.zpow_apply_eq_self_of_apply_eq_self hfix] at hz
        apply hcu
        have := congrArg b hz
        simpa using this.symm
      set w := b⁻¹ c
      set y := b⁻¹ v
      have hwu : w ≠ u := by
        intro h; apply hcu; rw [← h]; simp [w]
      have hwy : w ≠ y := by
        intro h; apply hcv; have := congrArg b h; simpa [w, y] using this
      have huy : u ≠ y := by
        intro h
        have hbu : b u = v := by have := congrArg b h; simpa [y] using this
        have hfix : (a₀.trans b.symm) u = u := by
          simp only [Equiv.trans_apply, ha₀u, ← hbu, Equiv.symm_apply_apply]
        obtain ⟨z, hz⟩ := hrect a₀ ha₀ b hb u w
        rw [Perm.zpow_apply_eq_self_of_apply_eq_self hfix] at hz
        exact hwu hz.symm
      unfold W
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hwu, hwy, fun a ha => ?_⟩
      apply key (b⁻¹ * a) w u y hwu hwy huy
      · intro x x'
        have := hrect a ha b hb x x'
        exact this
      · have hb'eq : b' = (swap c v * swap (b u) v) * b := by
          ext x
          have := hrel x
          simp only [Perm.mul_apply]
          rw [← this, swap_apply_self]
        have e1 : swap u y = b⁻¹ * swap (b u) v * b := by
          have := Equiv.swap_apply_apply b⁻¹ (b u) v
          rw [show b⁻¹ (b u) = u by simp, inv_inv] at this
          exact this
        have e2 : swap w y = b⁻¹ * swap c v * b := by
          have := Equiv.swap_apply_apply b⁻¹ c v
          simp only [inv_inv] at this
          exact this
        have hprod : (swap u y * swap w y) * (b⁻¹ * a) = a.trans b'.symm := by
          have : a.trans b'.symm = b'⁻¹ * a := rfl
          rw [this, hb'eq, e1, e2]
          simp only [mul_inv_rev, swap_inv]
          group
        rw [hprod]
        exact hrect a ha b' hb'ℬ
  -- injectivity of b' ↦ b⁻¹ (b' u) on F
  have hinj : Set.InjOn (fun b' : Perm (Fin n) => b⁻¹ (b' u)) F := by
    intro b₁ h₁ b₂ h₂ he
    simp only at he
    have hc : b₁ u = b₂ u := by have := congrArg b he; simpa using this
    have r1 := eq_of_short b b₁ u v (Finset.mem_filter.mp h₁).2
    have r2 := eq_of_short b b₂ u v (Finset.mem_filter.mp h₂).2
    ext x
    have := (r1 x).trans (r2 x).symm
    rw [hc] at this
    exact congrArg _ ((swap (b₂ u) v).injective this)
  calc F.card = (F.image (fun b' => b⁻¹ (b' u))).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (insert u (W 𝒜 b u (b⁻¹ v))).card := by
        apply Finset.card_le_card
        intro t ht
        obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp ht
        exact hmaps b' hb'
    _ ≤ _ := Finset.card_insert_le _ _

end NC45

open NondetConn in
theorem solution (n : ℕ) (𝒜 ℬ : Finset (Equiv.Perm (Fin n)))
    (hrect : ∀ a ∈ 𝒜, ∀ b ∈ ℬ, bConn n a b) (u v : Fin n) (huv : ∃ a ∈ 𝒜, a u = v)
    (b : Equiv.Perm (Fin n)) (hb : b ∈ ℬ) :
    (ℬ.filter (fun b' => shortcut b' u v = shortcut b u v)).card ≤ (W 𝒜 b u (b⁻¹ v)).card + 1 :=
  NC45.main 𝒜 ℬ hrect u v huv b hb

