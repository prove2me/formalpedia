-- Prove2me | solution 1 for Cycbp.FoldWalk.midpath
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:46:42.509905+00:00
-- url     : https://prove2.me/submissions/70c1387b-6159-4b11-9b99-3aece57b1d38

import Definitions.hex_64.hex_f2.Def_FMS1_Even_Upper_NonBip_MidPath
import Theorems.hex_03.hex_96.Thm_Cycbp_MidPathAux_path_of_arms

namespace Cycbp

universe u

namespace MidPathAux

variable {V : Type u} {G : SimpleGraph V}

theorem step_val {b D R D' R' : ℕ} (h : Step b D R D' R') :
    b * D' + R' = b * D + R + 1 ∨ b * D + R = b * D' + R' + 1 ∨
      b * D' + R' = b * D + R + b ∨ b * D + R = b * D' + R' + b := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · subst h1; omega
  · subst h1; omega
  · subst h1; rw [Nat.mul_add, Nat.mul_one]; omega
  · subst h1; rw [Nat.mul_add, Nat.mul_one]; omega
  · subst h1; rw [Nat.mul_add, Nat.mul_one]; omega

theorem le_val {b D R q s : ℕ} (hR : R < b) (h : D < q ∨ (D = q ∧ R ≤ s)) :
    b * D + R ≤ b * q + s := by
  rcases h with h | ⟨rfl, h⟩
  · have := Nat.mul_le_mul_left b (show D + 1 ≤ q by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  · omega

theorem val_inj {b D R D' R' : ℕ} (hR : R < b) (hR' : R' < b) (h : b * D + R = b * D' + R') :
    D = D' ∧ R = R' := by
  have hb : 0 < b := by omega
  have h1 : (b * D + R) / b = D := by
    rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hR, Nat.add_zero]
  have h2 : (b * D' + R') / b = D' := by
    rw [Nat.mul_add_div hb, Nat.div_eq_of_lt hR', Nat.add_zero]
  have hD : D = D' := by rw [← h1, ← h2, h]
  subst hD
  exact ⟨rfl, by omega⟩

theorem path_of_digits {k b : ℕ} (hk : 3 ≤ k) (hb : k - 1 = b) {u : ℕ → V} {L c : ℕ}
    (hf : FoldWalk G u L c) (hcL : c < L) (hL : L ≤ 2 * c + 1) (hne : u 0 ≠ u L)
    {q s q' s' : ℕ} (hc : c = b * q + s) (hc' : L - 1 - c = b * q' + s')
    (DA RA DB RB : ℕ → ℕ) (n n' : ℕ) (hn : 0 < n) (hn' : 0 < n')
    (hRA : ∀ i, i < n → RA i < b) (hRB : ∀ j, j < n' → RB j < b)
    (hA0 : DA 0 = 0 ∧ RA 0 = 0) (hAn : DA (n - 1) = q ∧ RA (n - 1) = s)
    (hB0 : DB 0 = 0 ∧ RB 0 = 0) (hBn : DB (n' - 1) = q' ∧ RB (n' - 1) = s')
    (hAle : ∀ i, i < n → DA i < q ∨ (DA i = q ∧ RA i ≤ s))
    (hBle : ∀ j, j < n' → DB j < q' ∨ (DB j = q' ∧ RB j ≤ s'))
    (hAst : ∀ i, i + 1 < n → Step b (DA i) (RA i) (DA (i + 1)) (RA (i + 1)))
    (hBst : ∀ j, j + 1 < n' → Step b (DB j) (RB j) (DB (j + 1)) (RB (j + 1)))
    (hAinj : ∀ i j, i < n → j < n → DA i = DA j → RA i = RA j → i = j)
    (hBinj : ∀ i j, i < n' → j < n' → DB i = DB j → RB i = RB j → i = j)
    (hAB : ∀ i j, i < n → j < n' → DA i = DB j → RA i = RB j →
      (DA i = 0 ∧ RA i = 0) ∨ (DA i = q ∧ RA i = s)) :
    IsPathFn (proc k G 1) (n + n')
      (fun i => u (armPos n c (fun i => b * DA i + RA i) (fun j => b * DB j + RB j) i))
      (u 0) (u L) := by
  refine path_of_arms hk hb hf hcL hL hne _ _ n n' hn hn' ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · show b * DA 0 + RA 0 = 0
    rw [hA0.1, hA0.2]; simp
  · show b * DA (n - 1) + RA (n - 1) = c
    rw [hAn.1, hAn.2, hc]
  · show b * DB 0 + RB 0 = 0
    rw [hB0.1, hB0.2]; simp
  · show b * DB (n' - 1) + RB (n' - 1) = L - 1 - c
    rw [hBn.1, hBn.2, hc']
  · intro i hi
    show b * DA i + RA i ≤ c
    rw [hc]; exact le_val (hRA i hi) (hAle i hi)
  · intro j hj
    show b * DB j + RB j ≤ L - 1 - c
    rw [hc']; exact le_val (hRB j hj) (hBle j hj)
  · intro i hi; exact step_val (hAst i hi)
  · intro j hj; exact step_val (hBst j hj)
  · intro i j hi hj e
    obtain ⟨h1, h2⟩ := val_inj (hRA i hi) (hRA j hj) e
    exact hAinj i j hi hj h1 h2
  · intro i j hi hj e
    obtain ⟨h1, h2⟩ := val_inj (hRB i hi) (hRB j hj) e
    exact hBinj i j hi hj h1 h2
  · intro i j hi hj e
    obtain ⟨h1, h2⟩ := val_inj (hRA i hi) (hRB j hj) e
    rcases hAB i j hi hj h1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · left; show b * DA i + RA i = 0
      rw [h3, h4]; simp
    · right; show b * DA i + RA i = c
      rw [h3, h4, hc]

theorem mul_odd_mod {b q : ℕ} (hb : b % 2 = 1) : (b * q) % 2 = q % 2 := by
  rw [Nat.mul_mod, hb, Nat.one_mul, Nat.mod_mod]

theorem len_bound {b q q' e s s' M : ℕ} (hM : M = q + q' + e) (he : e ≤ 2 * b) :
    b * M ≤ (b * q + s + (b * q' + s')) + 2 * b ^ 2 := by
  subst hM
  have h1 := Nat.mul_le_mul_left b he
  have h2 : b * (q + q' + e) = b * q + b * q' + b * e := by ring
  have h3 : b * (2 * b) = 2 * b ^ 2 := by ring
  omega

/-- Case `s' = 0`, `s = 0` (the repaired `Q_0`): `v_0 v_1 v_{1+b} … v_{1+(q-1)b} v_{2+(q-1)b} … v_{qb}`. -/
theorem path_c2 {k b : ℕ} (hk : 3 ≤ k) (hb : k - 1 = b) {u : ℕ → V} {L c : ℕ}
    (hf : FoldWalk G u L c) (hcL : c < L) (hL : L ≤ 2 * c + 1) (hne : u 0 ≠ u L)
    {q s q' s' : ℕ} (hc : c = b * q + s) (hc' : L - 1 - c = b * q' + s') (hb3 : 3 ≤ b)
    (hq : 2 ≤ q) (hsb' : s' < b) (hs : s = 0) (hs' : s' = 0) :
    ∃ f, IsPathFn (proc k G 1) (q + b + (s' + q' + 1)) f (u 0) (u L) :=
  ⟨_, path_of_digits hk hb hf hcL hL hne hc hc'
    (fun i => if i < 1 then 0 else if i ≤ q then i - 1 else if i + 1 < q + b then q - 1 else q)
    (fun i => if i < 1 then 0 else if i ≤ q then 1 else if i + 1 < q + b then i - q + 1 else 0)
    (fun j => if j ≤ s' then 0 else j - s') (fun j => if j ≤ s' then j else s')
    (q + b) (s' + q' + 1) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega)))
    (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega)))
    (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by intro i j hi hj h1 h2; beta_reduce at h1 h2; split_ifs at h1 h2 <;> omega) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega)))
    (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega)))⟩

/-- Case `s' = 0`, `s > 0`: `v_0 v_1 v_{1+b} … v_{1+qb} v_{2+qb} … v_{qb+s}`. -/
theorem path_c1 {k b : ℕ} (hk : 3 ≤ k) (hb : k - 1 = b) {u : ℕ → V} {L c : ℕ}
    (hf : FoldWalk G u L c) (hcL : c < L) (hL : L ≤ 2 * c + 1) (hne : u 0 ≠ u L)
    {q s q' s' : ℕ} (hc : c = b * q + s) (hc' : L - 1 - c = b * q' + s') (hb3 : 3 ≤ b)
    (hq : 2 ≤ q) (hsb : s < b) (hsb' : s' < b) (hs : 0 < s) (hs' : s' = 0) :
    ∃ f, IsPathFn (proc k G 1) (q + s + 1 + (s' + q' + 1)) f (u 0) (u L) :=
  ⟨_, path_of_digits hk hb hf hcL hL hne hc hc'
    (fun i => if i < 1 then 0 else if i ≤ q + 1 then i - 1 else q)
    (fun i => if i < 1 then 0 else if i ≤ q + 1 then 1 else i - q)
    (fun j => if j ≤ s' then 0 else j - s') (fun j => if j ≤ s' then j else s')
    (q + s + 1) (s' + q' + 1) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega)))
    (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega)))
    (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by intro i j hi hj h1 h2; beta_reduce at h1 h2; split_ifs at h1 h2 <;> omega)
    (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega)))⟩

/-- Case `s' > 0`, `s > s'`: `v_0 v_b … v_{qb} v_{qb-1} … v_{(q-1)b+s} v_{qb+s}`. -/
theorem path_c3 {k b : ℕ} (hk : 3 ≤ k) (hb : k - 1 = b) {u : ℕ → V} {L c : ℕ}
    (hf : FoldWalk G u L c) (hcL : c < L) (hL : L ≤ 2 * c + 1) (hne : u 0 ≠ u L)
    {q s q' s' : ℕ} (hc : c = b * q + s) (hc' : L - 1 - c = b * q' + s') (hb3 : 3 ≤ b)
    (hq : 2 ≤ q) (hsb : s < b) (hsb' : s' < b) (hs : s' < s) (hs' : 0 < s') :
    ∃ f, IsPathFn (proc k G 1) (q + b - s + 2 + (s' + q' + 1)) f (u 0) (u L) :=
  ⟨_, path_of_digits hk hb hf hcL hL hne hc hc'
    (fun i => if i ≤ q then i else if i ≤ q + b - s then q - 1 else q)
    (fun i => if i ≤ q then 0 else if i ≤ q + b - s then b - (i - q) else s)
    (fun j => if j ≤ s' then 0 else j - s') (fun j => if j ≤ s' then j else s')
    (q + b - s + 2) (s' + q' + 1) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega)))
    (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega)))
    (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega)))
    (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega)))⟩

/-- Case `s' > 0`, `s ≤ s'`: `v_0 v_b … v_{qb} v_{qb+1} … v_{qb+s}`. -/
theorem path_c4 {k b : ℕ} (hk : 3 ≤ k) (hb : k - 1 = b) {u : ℕ → V} {L c : ℕ}
    (hf : FoldWalk G u L c) (hcL : c < L) (hL : L ≤ 2 * c + 1) (hne : u 0 ≠ u L)
    {q s q' s' : ℕ} (hc : c = b * q + s) (hc' : L - 1 - c = b * q' + s') (hb3 : 3 ≤ b)
    (hq : 2 ≤ q) (hsb : s < b) (hsb' : s' < b) (hs : s ≤ s') (hs' : 0 < s') :
    ∃ f, IsPathFn (proc k G 1) (q + s + 1 + (s' + q' + 1)) f (u 0) (u L) :=
  ⟨_, path_of_digits hk hb hf hcL hL hne hc hc'
    (fun i => if i ≤ q then i else q)
    (fun i => if i ≤ q then 0 else i - q)
    (fun j => if j ≤ s' then 0 else j - s') (fun j => if j ≤ s' then j else s')
    (q + s + 1) (s' + q' + 1) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega)))
    (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega)))
    (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega)))
    (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega))) (by (first
  | omega
  | (intro i j hi hj; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | (intro i hi; (try simp only [Cycbp.MidPathAux.Step]); split_ifs <;> omega)
  | ((try simp only []); split_ifs <;> omega)))⟩

end MidPathAux

end Cycbp

namespace Cycbp.FoldWalk
end Cycbp.FoldWalk
open Cycbp
universe u

open Cycbp.FoldWalk in
open MidPathAux in
theorem solution {V : Type u} {G : SimpleGraph V} {k : ℕ} (hk : 4 ≤ k) (heven : Even k)
    {u : ℕ → V} {L c : ℕ} (hf : FoldWalk G u L c) (hodd : Odd L) (hcL : c < L) (hL : L ≤ 2 * c + 1)
    (hne : u 0 ≠ u L) (hlarge : 4 * (k - 1) ^ 2 ≤ L) :
    ∃ (m : ℕ) (f : ℕ → V), IsPathFn (proc k G 1) m f (u 0) (u L) ∧ Even m ∧ 2 * (k - 1) ≤ m ∧
      (k - 1) * (m - 1) ≤ L - 1 + 2 * (k - 1) ^ 2 := by
  have hk3 : 3 ≤ k := by omega
  obtain ⟨r, hr⟩ := heven
  obtain ⟨t, ht⟩ := hodd
  obtain ⟨b, hb⟩ : ∃ b, k - 1 = b := ⟨_, rfl⟩
  rw [hb] at hlarge ⊢
  have hb3 : 3 ≤ b := by omega
  have hbodd : b % 2 = 1 := by omega
  obtain ⟨q, s, hc, hsb⟩ : ∃ q s, c = b * q + s ∧ s < b :=
    ⟨c / b, c % b, (Nat.div_add_mod c b).symm, Nat.mod_lt _ (by omega)⟩
  obtain ⟨q', s', hc', hsb'⟩ : ∃ q s, L - 1 - c = b * q + s ∧ s < b :=
    ⟨(L - 1 - c) / b, (L - 1 - c) % b, (Nat.div_add_mod _ b).symm, Nat.mod_lt _ (by omega)⟩
  have hmq := mul_odd_mod (q := q) hbodd
  have hmq' := mul_odd_mod (q := q') hbodd
  have hq2 : 2 * b ≤ q := by
    by_contra h
    have h1 := Nat.mul_le_mul_left b (show q + 1 ≤ 2 * b by omega)
    have h2 : b * (q + 1) = b * q + b := by ring
    have h3 : b * (2 * b) = 2 * b ^ 2 := by ring
    omega
  have hq : 2 ≤ q := by omega
  rcases Nat.eq_zero_or_pos s' with hs0 | hs0
  · rcases Nat.eq_zero_or_pos s with hs1 | hs1
    · obtain ⟨f, hpf⟩ := path_c2 hk3 hb hf hcL hL hne hc hc' hb3 hq hsb' hs1 hs0
      refine ⟨_, f, hpf, ?_, ?_, ?_⟩
      · rw [Nat.even_iff]; omega
      · omega
      · have := len_bound (b := b) (s := s) (s' := s') (q := q) (q' := q') (e := b)
          (M := q + b + (s' + q' + 1) - 1) (by omega) (by omega)
        omega
    · obtain ⟨f, hpf⟩ := path_c1 hk3 hb hf hcL hL hne hc hc' hb3 hq hsb hsb' hs1 hs0
      refine ⟨_, f, hpf, ?_, ?_, ?_⟩
      · rw [Nat.even_iff]; omega
      · omega
      · have := len_bound (b := b) (s := s) (s' := s') (q := q) (q' := q') (e := s + 1)
          (M := q + s + 1 + (s' + q' + 1) - 1) (by omega) (by omega)
        omega
  · by_cases h3 : s' < s
    · obtain ⟨f, hpf⟩ := path_c3 hk3 hb hf hcL hL hne hc hc' hb3 hq hsb hsb' h3 hs0
      refine ⟨_, f, hpf, ?_, ?_, ?_⟩
      · rw [Nat.even_iff]; omega
      · omega
      · have := len_bound (b := b) (s := s) (s' := s') (q := q) (q' := q')
          (e := b - s + 2 + s') (M := q + b - s + 2 + (s' + q' + 1) - 1) (by omega) (by omega)
        omega
    · obtain ⟨f, hpf⟩ := path_c4 hk3 hb hf hcL hL hne hc hc' hb3 hq hsb hsb' (by omega) hs0
      refine ⟨_, f, hpf, ?_, ?_, ?_⟩
      · rw [Nat.even_iff]; omega
      · omega
      · have := len_bound (b := b) (s := s) (s' := s') (q := q) (q' := q')
          (e := s + s' + 1) (M := q + s + 1 + (s' + q' + 1) - 1) (by omega) (by omega)
        omega
