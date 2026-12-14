-- Prove2me | solution 1 for WalledBrauer.SuperSchurWeyl.lemma_7_3
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:58:58.188851+00:00
-- url     : https://prove2.me/submissions/900fce56-51a0-4a29-b6a4-2c92921fcccb

import Mathlib
import Definitions.hex_7f.hex_95.Def_WalledBrauer_SuperSchurWeyl_Weights

open WalledBrauer.SuperSchurWeyl

namespace P2M_249b4f89

open WalledBrauer.Blocks

variable {m n N : ℕ}

/-- inversion exponent -/
def invE (m : ℕ) {n N : ℕ} (σ : Equiv.Perm (Fin N)) (i : Fin N → Fin (m + n)) : ℕ :=
  ∑ x : Fin N, ∑ y : Fin N, if x < y ∧ σ.symm y < σ.symm x then par m (i x) * par m (i y) else 0

lemma consistent_perm (σ : Equiv.Perm (Fin N)) (i j : Fin N → Fin (m + n)) :
    Consistent (permPairing σ) i j ↔ j = i ∘ σ := by
  constructor
  · intro h
    funext a
    have := h (Sum.inl a)
    simp only [permPairing, nodeColour] at this
    simp [this]
  · intro h x
    subst h
    rcases x with a | b
    · simp [permPairing, nodeColour]
    · simp [permPairing, nodeColour]

lemma wtExp_perm (σ : Equiv.Perm (Fin N)) (i j : Fin N → Fin (m + n)) :
    wtExp m (permPairing σ) i j = invE m σ i := by
  unfold wtExp invE
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, permPairing, bpos, isBottom, nodeColour]
  have h1 : ∀ a : Fin N, ¬ (2 * N - 1 - a.val < (σ a).val) := by
    intro a; have := (σ a).isLt; have := a.isLt; omega
  have h2 : ∀ b : Fin N, b.val < 2 * N - 1 - (σ.symm b).val := by
    intro b; have := (σ.symm b).isLt; have := b.isLt; omega
  simp only [h1, false_and, if_false, Finset.sum_const_zero, zero_add, Bool.false_eq_true,
    and_false, add_zero]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  have hx := h2 x; have hy := h2 y
  have := (σ.symm x).isLt; have := (σ.symm y).isLt; have := y.isLt
  congr 1
  apply propext
  simp only [hx, hy, true_and, Fin.lt_def]
  omega

lemma phi_apply (σ : Equiv.Perm (Fin N)) (j i : Fin N → Fin (m + n)) :
    PhiDiag m n σ j i = if j = i ∘ σ then sgn (invE m σ i) else 0 := by
  unfold PhiDiag diagMat wt
  simp only [Matrix.of_apply, consistent_perm, wtExp_perm]


lemma sgn_add (a b : ℕ) : sgn (a + b) = sgn a * sgn b := by
  unfold sgn; rw [pow_add]

lemma sgn_two_mul (a : ℕ) : sgn (2 * a) = 1 := by
  unfold sgn; rw [pow_mul]; norm_num

lemma sgn_eq_of_add_two (a b c : ℕ) (h : a = b + 2 * c) : sgn a = sgn b := by
  rw [h, sgn_add, sgn_two_mul, mul_one]

lemma claim1 : PhiDiag m n (1 : Equiv.Perm (Fin N)) = 1 := by
  ext j i
  rw [phi_apply, Matrix.one_apply]
  have h1 : i ∘ ⇑(1 : Equiv.Perm (Fin N)) = i := by funext x; rfl
  rw [h1]
  by_cases h : j = i
  · rw [if_pos h, if_pos h]
    have : invE m (1 : Equiv.Perm (Fin N)) i = 0 := by
      unfold invE
      apply Finset.sum_eq_zero; intro x _
      apply Finset.sum_eq_zero; intro y _
      rw [if_neg]
      rintro ⟨h1, h2⟩
      exact absurd (lt_trans h1 h2) (lt_irrefl _)
    rw [this]; rfl
  · rw [if_neg h, if_neg h]

lemma invE_mul (σ τ : Equiv.Perm (Fin N)) (i : Fin N → Fin (m + n)) :
    invE m σ i + invE m τ (i ∘ σ) = invE m (σ * τ) i +
      2 * ∑ x : Fin N, ∑ y : Fin N,
        (if x < y ∧ σ.symm y < σ.symm x ∧ (σ * τ).symm x < (σ * τ).symm y
          then par m (i x) * par m (i y) else 0) := by
  -- rewrite invE τ (i ∘ σ) via reindexing
  have hre : invE m τ (i ∘ σ) = ∑ x : Fin N, ∑ y : Fin N,
      ((if x < y ∧ σ.symm x < σ.symm y ∧ (σ * τ).symm y < (σ * τ).symm x
          then par m (i x) * par m (i y) else 0) +
       (if x < y ∧ σ.symm y < σ.symm x ∧ (σ * τ).symm x < (σ * τ).symm y
          then par m (i x) * par m (i y) else 0)) := by
    unfold invE
    have e1 : (∑ x : Fin N, ∑ y : Fin N, if x < y ∧ τ.symm y < τ.symm x then
        par m ((i ∘ σ) x) * par m ((i ∘ σ) y) else 0) =
        ∑ x : Fin N, ∑ y : Fin N, if σ.symm x < σ.symm y ∧ (σ * τ).symm y < (σ * τ).symm x then
          par m (i x) * par m (i y) else 0 := by
      rw [← Equiv.sum_comp σ.symm]
      apply Finset.sum_congr rfl; intro x _
      rw [← Equiv.sum_comp σ.symm]
      apply Finset.sum_congr rfl; intro y _
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
      rfl
    rw [e1]
    -- split each term by x<y or y<x
    have e2 : ∀ x y : Fin N, (if σ.symm x < σ.symm y ∧ (σ * τ).symm y < (σ * τ).symm x then
          par m (i x) * par m (i y) else 0) =
        (if x < y ∧ σ.symm x < σ.symm y ∧ (σ * τ).symm y < (σ * τ).symm x
          then par m (i x) * par m (i y) else 0) +
        (if y < x ∧ σ.symm x < σ.symm y ∧ (σ * τ).symm y < (σ * τ).symm x
          then par m (i x) * par m (i y) else 0) := by
      intro x y
      rcases lt_trichotomy x y with h | h | h
      · have : ¬ y < x := not_lt.mpr h.le
        simp [h, this]
      · subst h; simp
      · have : ¬ x < y := not_lt.mpr h.le
        simp [h, this]
    simp only [e2, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    apply Finset.sum_congr rfl; intro y _
    rw [mul_comm (par m (i y))]
  rw [hre]
  unfold invE
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro x _
  apply Finset.sum_congr rfl; intro y _
  rcases lt_trichotomy x y with h | h | h
  · have hs : σ.symm x ≠ σ.symm y := fun e => (ne_of_lt h) (σ.symm.injective e)
    have hr : (σ * τ).symm x ≠ (σ * τ).symm y := fun e => (ne_of_lt h) ((σ * τ).symm.injective e)
    rcases lt_or_gt_of_ne hs with h1 | h1 <;> rcases lt_or_gt_of_ne hr with h2 | h2 <;>
      simp [h, h1, h2, not_lt.mpr h1.le, not_lt.mpr h2.le] <;> ring
  · subst h; simp
  · have : ¬ x < y := not_lt.mpr h.le
    simp [this]

lemma claim2 (σ τ : Equiv.Perm (Fin N)) :
    PhiDiag m n (σ * τ) = PhiDiag m n τ * PhiDiag m n σ := by
  ext j i
  rw [Matrix.mul_apply, phi_apply]
  simp only [phi_apply]
  rw [Finset.sum_eq_single (i ∘ σ)]
  · simp only [if_true]
    have hc : (i ∘ σ) ∘ τ = i ∘ ⇑(σ * τ) := by
      funext x; simp [Equiv.Perm.mul_apply]
    rw [hc]
    split_ifs with h
    · rw [← sgn_add, add_comm (invE m τ _)]
      exact (sgn_eq_of_add_two _ _ _ (invE_mul σ τ i)).symm
    · simp
  · intro k _ hk
    simp [hk]
  · simp


lemma sgn_eq_of_add_two' (a b c d : ℕ) (h : a + 2 * c = b + 2 * d) : sgn a = sgn b := by
  have := congrArg sgn h
  rwa [sgn_add, sgn_add, sgn_two_mul, sgn_two_mul, mul_one, mul_one] at this

/-- prefix parity sum -/
def A (m : ℕ) {n N : ℕ} (c : Fin N) (i : Fin N → Fin (m + n)) : ℕ :=
  ∑ d : Fin N, if d < c then par m (i d) else 0

lemma A_eq (c : Fin N) (i : Fin N → Fin (m + n)) :
    ∑ d ∈ Finset.univ.filter (fun d : Fin N => d < c), par m (i d) = A m c i := by
  rw [Finset.sum_filter]; rfl

lemma slotOp_allV (c : Fin N) (a b : Fin (m + n)) (j i : Fin N → Fin (m + n)) :
    slotOp m n (allV N) c a b j i =
      if i c = b ∧ j = Function.update i c a then
        sgn ((par m a + par m b) * A m c i) else 0 := by
  unfold slotOp unitOn allV
  rw [A_eq]
  simp only [if_true]
  by_cases h1 : i c = b ∧ j = Function.update i c a
  · obtain ⟨h1, h2⟩ := h1
    have e1 : ∀ d, d ≠ c → j d = i d := by intro d hd; rw [h2]; simp [hd]
    have e2 : i c = b ∧ j c = a := ⟨h1, by rw [h2]; simp⟩
    rw [if_pos e1, if_pos e2, if_pos ⟨h1, h2⟩, mul_one]
  · rw [if_neg h1]
    split_ifs with h3 h4
    · exfalso; apply h1; refine ⟨h4.1, ?_⟩
      funext d
      by_cases hd : d = c
      · subst hd; simp [h4.2]
      · simp [hd, h3 d hd]
    · simp
    · rfl

lemma par_le_one (c : Fin (m + n)) : par m c ≤ 1 := by
  unfold par; split_ifs <;> omega

lemma par_mul_self (c : Fin (m + n)) : par m c * par m c = par m c := by
  unfold par; split_ifs <;> simp

lemma update_update_swap (i : Fin N → Fin (m + n)) (p q : Fin N) (hpq : p ≠ q) :
    Function.update (Function.update i q (i p)) p (i q) = i ∘ Equiv.swap p q := by
  funext x
  simp only [Function.comp_apply, Function.update_apply, Equiv.swap_apply_def]
  by_cases hx : x = p
  · subst hx; simp
  · by_cases hx' : x = q
    · subst hx'; simp [hx]
    · simp [hx, hx']

lemma A_update_of_lt (p q : Fin N) (hpq : p < q) (i : Fin N → Fin (m + n)) (v : Fin (m + n)) :
    A m p (Function.update i q v) = A m p i := by
  unfold A
  apply Finset.sum_congr rfl; intro d _
  by_cases hd : d < p
  · have : d ≠ q := fun e => by subst e; exact absurd (lt_trans hd hpq) (lt_irrefl _)
    simp [hd, this]
  · simp [hd]

lemma omega_apply (p q : Fin N) (hpq : p < q) (j i : Fin N → Fin (m + n)) :
    Omega m n (allV N) p q j i = if j = i ∘ Equiv.swap p q then
      sgn (par m (i p)) * (sgn ((par m (i q) + par m (i p)) * A m p i) *
        sgn ((par m (i p) + par m (i q)) * A m q i)) else 0 := by
  have hne : p ≠ q := ne_of_lt hpq
  unfold Omega
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, slotOp_allV, smul_eq_mul]
  rw [Finset.sum_eq_single (i q)]
  · rw [Finset.sum_eq_single (i p)]
    · rw [Finset.sum_eq_single (Function.update i q (i p))]
      · simp only [Function.update_of_ne hne, and_true, true_and, if_true]
        rw [update_update_swap i p q hne, A_update_of_lt p q hpq]
        split_ifs <;> simp
      · intro k _ hk
        apply mul_eq_zero_of_right
        rw [if_neg]
        rintro ⟨-, h⟩
        exact hk h
      · simp
    · intro d _ hd
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k = Function.update i q d
      · apply mul_eq_zero_of_left
        rw [if_neg]
        rintro ⟨h, -⟩
        apply hd
        rw [← h, hk]
        simp [hne]
      · apply mul_eq_zero_of_right
        rw [if_neg]
        rintro ⟨-, h⟩
        exact hk h
    · simp
  · intro c _ hc
    apply Finset.sum_eq_zero; intro d _
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro k _
    apply mul_eq_zero_of_right
    rw [if_neg]
    rintro ⟨h, -⟩
    exact hc h.symm
  · simp


lemma swap_val (p q z : Fin N) : (Equiv.swap p q z).val =
    if z.val = p.val then q.val else if z.val = q.val then p.val else z.val := by
  rw [Equiv.swap_apply_def]
  by_cases h1 : z = p
  · subst h1; simp
  · by_cases h2 : z = q
    · subst h2; have : z.val ≠ p.val := fun e => h1 (Fin.ext e); simp [h1, this]
    · have : z.val ≠ p.val := fun e => h1 (Fin.ext e)
      have : z.val ≠ q.val := fun e => h2 (Fin.ext e)
      simp [h1, h2, *]

lemma invE_swap (p q : Fin N) (hpq : p < q) (i : Fin N → Fin (m + n)) :
    invE m (Equiv.swap p q) i = par m (i p) *
      ((∑ e : Fin N, if p < e ∧ e < q then par m (i e) else 0) + par m (i q)) +
      (∑ e : Fin N, if p < e ∧ e < q then par m (i e) else 0) * par m (i q) := by
  unfold invE
  rw [Equiv.symm_swap]
  have hpq' : p.val < q.val := hpq
  have key : ∀ x y : Fin N, (if x < y ∧ Equiv.swap p q y < Equiv.swap p q x then
      par m (i x) * par m (i y) else 0) =
      (if x = p ∧ p < y ∧ y ≤ q then par m (i x) * par m (i y) else 0) +
      (if p < x ∧ x < q ∧ y = q then par m (i x) * par m (i y) else 0) := by
    intro x y
    have c1 : (x < y ∧ Equiv.swap p q y < Equiv.swap p q x) ↔
        (x = p ∧ p < y ∧ y ≤ q) ∨ (p < x ∧ x < q ∧ y = q) := by
      simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff, swap_val]
      split_ifs <;> omega
    have c2 : ¬ ((x = p ∧ p < y ∧ y ≤ q) ∧ (p < x ∧ x < q ∧ y = q)) := by
      simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff]; omega
    by_cases h1 : x = p ∧ p < y ∧ y ≤ q
    · rw [if_pos (c1.mpr (Or.inl h1)), if_pos h1, if_neg (fun h2 => c2 ⟨h1, h2⟩), add_zero]
    · by_cases h2 : p < x ∧ x < q ∧ y = q
      · rw [if_pos (c1.mpr (Or.inr h2)), if_neg h1, if_pos h2, zero_add]
      · rw [if_neg (fun h => (c1.mp h).elim h1 h2), if_neg h1, if_neg h2, add_zero]
  simp_rw [key, Finset.sum_add_distrib]
  have s1 : ∀ x : Fin N, (∑ y : Fin N, if x = p ∧ p < y ∧ y ≤ q then par m (i x) * par m (i y) else 0)
      = if x = p then par m (i p) *
        ((∑ e : Fin N, if p < e ∧ e < q then par m (i e) else 0) + par m (i q)) else 0 := by
    intro x
    split_ifs with h
    · subst h
      have hq : par m (i q) = ∑ e : Fin N, if e = q then par m (i e) else 0 := by simp
      rw [hq, ← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro y _
      simp only [true_and]
      have : x.val < q.val := hpq
      simp only [Fin.lt_def, Fin.le_def, Fin.ext_iff]
      split_ifs <;> (try simp) <;> omega
    · apply Finset.sum_eq_zero; intro y _
      rw [if_neg]; rintro ⟨h1, -⟩; exact h h1
  have s2 : ∀ x : Fin N, (∑ y : Fin N, if p < x ∧ x < q ∧ y = q then par m (i x) * par m (i y) else 0)
      = if p < x ∧ x < q then par m (i x) * par m (i q) else 0 := by
    intro x
    split_ifs with h
    · rw [Finset.sum_eq_single q]
      · simp [h]
      · intro y _ hy; simp [hy]
      · simp
    · apply Finset.sum_eq_zero; intro y _
      rw [if_neg]; rintro ⟨h1, h2, -⟩; exact h ⟨h1, h2⟩
  simp_rw [s1, s2]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  congr 1
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl; intro x _
  split_ifs <;> simp

lemma A_split (p q : Fin N) (hpq : p < q) (i : Fin N → Fin (m + n)) :
    A m q i = A m p i + par m (i p) + ∑ e : Fin N, if p < e ∧ e < q then par m (i e) else 0 := by
  unfold A
  have hp : par m (i p) = ∑ e : Fin N, if e = p then par m (i e) else 0 := by simp
  rw [hp, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro d _
  have hpq' : p.val < q.val := hpq
  simp only [Fin.lt_def, Fin.ext_iff]
  split_ifs <;> (try simp) <;> omega


lemma claim3 (a b : Fin N) (hab : a < b) :
    PhiDiag m n (Equiv.swap a b) = Omega m n (allV N) a b := by
  ext j i
  rw [phi_apply, omega_apply a b hab]
  split_ifs with h
  · rw [← sgn_add, ← sgn_add]
    apply sgn_eq_of_add_two' _ _ (par m (i a) + (par m (i a) + par m (i b)) * A m a i) 0
    rw [invE_swap a b hab, A_split a b hab]
    have := par_mul_self (m := m) (n := n) (i a)
    nlinarith [this]
  · rfl

lemma tpar_comp (i : Fin N → Fin (m + n)) (σ : Equiv.Perm (Fin N)) :
    tpar m (i ∘ σ) = tpar m i := by
  unfold tpar; exact Equiv.sum_comp σ (fun a => par m (i a))

lemma even_phi (σ : Equiv.Perm (Fin N)) : evenPart m n (PhiDiag m n σ) = PhiDiag m n σ := by
  ext j i
  unfold evenPart
  split_ifs with h
  · rfl
  · rw [phi_apply, if_neg]
    intro hj; apply h; rw [hj, tpar_comp]

lemma odd_phi (σ : Equiv.Perm (Fin N)) : oddPart m n (PhiDiag m n σ) = 0 := by
  ext j i
  unfold oddPart
  split_ifs with h
  · rfl
  · rw [phi_apply, if_neg]
    · rfl
    · intro hj; apply h; rw [hj, tpar_comp]

def invW (σ : Equiv.Perm (Fin N)) (ω : Fin N → ℕ) : ℕ :=
  ∑ x : Fin N, ∑ y : Fin N, if x < y ∧ σ.symm y < σ.symm x then ω x * ω y else 0

def Tc (σ : Equiv.Perm (Fin N)) (c : Fin N) (ω : Fin N → ℕ) : ℕ :=
  ∑ y : Fin N, ((if c < y ∧ σ.symm y < σ.symm c then ω y else 0) +
    (if y < c ∧ σ.symm c < σ.symm y then ω y else 0))

lemma invW_split (σ : Equiv.Perm (Fin N)) (c : Fin N) (ω : Fin N → ℕ) :
    invW σ ω = invW σ (Function.update ω c 0) + ω c * Tc σ c (Function.update ω c 0) := by
  unfold invW Tc
  have step1 : ∀ x y : Fin N, (if x < y ∧ σ.symm y < σ.symm x then ω x * ω y else 0) =
      (if x < y ∧ σ.symm y < σ.symm x then
        Function.update ω c 0 x * Function.update ω c 0 y else 0) +
      (if x = c then (if c < y ∧ σ.symm y < σ.symm c then ω c * Function.update ω c 0 y else 0)
        else 0) +
      (if y = c then (if x < c ∧ σ.symm c < σ.symm x then Function.update ω c 0 x * ω c else 0)
        else 0) := by
    intro x y
    by_cases hx : x = c
    · subst hx
      by_cases hy : y = x
      · subst hy; simp
      · simp [hy]
    · by_cases hy : y = c
      · subst hy; simp [hx]
      · simp [hx, hy]
  simp_rw [step1, Finset.sum_add_distrib]
  rw [add_assoc]
  congr 1
  have e1 : (∑ x : Fin N, ∑ y : Fin N, (if x = c then (if c < y ∧ σ.symm y < σ.symm c then
      ω c * Function.update ω c 0 y else 0) else 0)) =
      ∑ y : Fin N, (if c < y ∧ σ.symm y < σ.symm c then ω c * Function.update ω c 0 y else 0) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    rw [Finset.sum_ite_eq']; simp
  have e2 : (∑ x : Fin N, ∑ y : Fin N, (if y = c then (if x < c ∧ σ.symm c < σ.symm x then
      Function.update ω c 0 x * ω c else 0) else 0)) =
      ∑ x : Fin N, (if x < c ∧ σ.symm c < σ.symm x then Function.update ω c 0 x * ω c else 0) := by
    apply Finset.sum_congr rfl; intro x _
    rw [Finset.sum_ite_eq']; simp
  rw [e1, e2, mul_add, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl; intro y _; split_ifs <;> simp
  · apply Finset.sum_congr rfl; intro x _; split_ifs <;> simp [mul_comm]

lemma A_reindex (σ : Equiv.Perm (Fin N)) (c : Fin N) (i : Fin N → Fin (m + n)) :
    A m (σ.symm c) (i ∘ σ) = ∑ y : Fin N, if σ.symm y < σ.symm c then par m (i y) else 0 := by
  unfold A
  rw [← Equiv.sum_comp σ.symm]
  apply Finset.sum_congr rfl; intro y _
  simp

lemma A_sum (σ : Equiv.Perm (Fin N)) (c : Fin N) (i : Fin N → Fin (m + n)) :
    A m (σ.symm c) (i ∘ σ) + A m c i =
      Tc σ c (Function.update (fun x => par m (i x)) c 0) +
      2 * ∑ y : Fin N, (if y < c ∧ σ.symm y < σ.symm c then
        Function.update (fun x => par m (i x)) c 0 y else 0) := by
  rw [A_reindex]
  unfold A Tc
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro y _
  by_cases hy : y = c
  · subst hy; simp
  · have h1 : σ.symm y ≠ σ.symm c := fun e => hy (σ.symm.injective e)
    simp only [Function.update_of_ne hy]
    rcases lt_or_gt_of_ne hy with h2 | h2 <;> rcases lt_or_gt_of_ne h1 with h3 | h3 <;>
      simp [h2, h3, not_lt.mpr h2.le, not_lt.mpr h3.le] <;> ring

lemma parity_key (σ : Equiv.Perm (Fin N)) (c : Fin N) (a b : Fin (m + n))
    (i : Fin N → Fin (m + n)) (hc : i c = b) :
    sgn ((par m a + par m b) * A m (σ.symm c) (i ∘ σ)) * sgn (invE m σ i) =
    sgn (invE m σ (Function.update i c a)) * sgn ((par m a + par m b) * A m c i) := by
  have hω : Function.update (fun x => par m (Function.update i c a x)) c 0 =
      Function.update (fun x => par m (i x)) c 0 := by
    funext x
    by_cases hx : x = c
    · subst hx; simp
    · simp [hx]
  have h1 : invE m σ i = invW σ (Function.update (fun x => par m (i x)) c 0) +
      par m b * Tc σ c (Function.update (fun x => par m (i x)) c 0) := by
    have := invW_split σ c (fun x => par m (i x))
    simp only [hc] at this
    exact this
  have h2 : invE m σ (Function.update i c a) =
      invW σ (Function.update (fun x => par m (i x)) c 0) +
      par m a * Tc σ c (Function.update (fun x => par m (i x)) c 0) := by
    have := invW_split σ c (fun x => par m (Function.update i c a x))
    simp only [Function.update_self] at this
    rw [hω] at this
    exact this
  have h3 := A_sum σ c i
  rw [h1, h2, ← sgn_add, ← sgn_add]
  apply sgn_eq_of_add_two' _ _ ((par m a + par m b) * A m c i)
    (par m b * Tc σ c (Function.update (fun x => par m (i x)) c 0) +
      (par m a + par m b) * ∑ y : Fin N, (if y < c ∧ σ.symm y < σ.symm c then
        Function.update (fun x => par m (i x)) c 0 y else 0))
  have h4 := congrArg (fun t => (par m a + par m b) * t) h3
  nlinarith [h4]

lemma actE_comm (σ : Equiv.Perm (Fin N)) (a b : Fin (m + n)) :
    actE m n (allV N) a b * PhiDiag m n σ = PhiDiag m n σ * actE m n (allV N) a b := by
  ext j i
  simp only [Matrix.mul_apply, actE, Matrix.sum_apply, slotOp_allV, phi_apply]
  rw [Finset.sum_eq_single (i ∘ σ)]
  rotate_left
  · intro k _ hk; simp [hk]
  · simp
  simp only [if_true]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  conv_lhs => rw [← Equiv.sum_comp σ.symm]
  apply Finset.sum_congr rfl; intro c _
  rw [Finset.sum_eq_single (Function.update i c a)]
  rotate_left
  · intro k _ hk
    apply mul_eq_zero_of_right
    rw [if_neg]; rintro ⟨-, h⟩; exact hk h
  · simp
  have e1 : (i ∘ ⇑σ) (σ.symm c) = i c := by simp
  have e2 : Function.update (i ∘ ⇑σ) (σ.symm c) a = Function.update i c a ∘ ⇑σ :=
    (Function.update_comp_equiv i σ c a).symm
  rw [e1, e2]
  by_cases hc : i c = b
  · by_cases hj : j = Function.update i c a ∘ ⇑σ
    · simp only [hc, hj, and_self, if_true]
      exact parity_key σ c a b i hc
    · simp [hj]
  · simp [hc]

lemma claim4 (σ : Equiv.Perm (Fin N)) : PhiDiag m n σ ∈ EndG m n (allV N) := by
  unfold EndG
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  intro a b
  simp only [adE, LinearMap.coe_mk, AddHom.coe_mk]
  rw [even_phi, odd_phi, Matrix.zero_mul, smul_zero, add_zero, actE_comm, sub_self]

end P2M_249b4f89

theorem solution (m n N : ℕ) :
    PhiDiag m n (1 : Equiv.Perm (Fin N)) = 1 ∧
    (∀ σ τ : Equiv.Perm (Fin N), PhiDiag m n (σ * τ) = PhiDiag m n τ * PhiDiag m n σ) ∧
    (∀ a b : Fin N, a < b → PhiDiag m n (Equiv.swap a b) = Omega m n (allV N) a b) ∧
    (∀ σ : Equiv.Perm (Fin N), PhiDiag m n σ ∈ EndG m n (allV N)) :=
  ⟨P2M_249b4f89.claim1, P2M_249b4f89.claim2, P2M_249b4f89.claim3, P2M_249b4f89.claim4⟩
