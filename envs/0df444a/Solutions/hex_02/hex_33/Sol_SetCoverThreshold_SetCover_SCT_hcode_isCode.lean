-- Prove2me | solution 1 for SetCoverThreshold.SetCover.SCT.hcode_isCode
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T20:01:00.959119+00:00
-- url     : https://prove2.me/submissions/d89f7ac8-1a4d-4edd-8f06-65df6e954837

import Definitions.hex_7e.hex_be.Def_SetCoverThreshold_SetCover_SCT_Defs

set_option autoImplicit false

namespace SetCoverThreshold.SetCover.SCT.P_MEALY

/-- parity of `u AND j` on the low `t` bits. -/
def par (t u j : ℕ) : Bool :=
  (List.range t).countP (fun b => u.testBit b && j.testBit b) % 2 == 1

theorem hcodeRaw_eq (t i j : ℕ) : hcodeRaw t i j = par t (i + 1) j := rfl

theorem countP_xor_aux (l : List ℕ) (p q : ℕ → Bool) :
    l.countP p + l.countP q = l.countP (fun b => p b != q b) + 2 * l.countP (fun b => p b && q b) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.countP_cons]
    cases hp : p a <;> cases hq : q a <;> simp <;> omega

theorem par_xor (t u v j : ℕ) : par t (u ^^^ v) j = (par t u j != par t v j) := by
  unfold par
  have h := countP_xor_aux (List.range t) (fun b => u.testBit b && j.testBit b)
    (fun b => v.testBit b && j.testBit b)
  have e : (fun b => (u ^^^ v).testBit b && j.testBit b) =
      (fun b => (u.testBit b && j.testBit b) != (v.testBit b && j.testBit b)) := by
    funext b; rw [Nat.testBit_xor]; cases u.testBit b <;> cases v.testBit b <;> cases j.testBit b <;> rfl
  rw [e]
  generalize (List.range t).countP (fun b => u.testBit b && j.testBit b) = x at h ⊢
  generalize (List.range t).countP (fun b => v.testBit b && j.testBit b) = y at h ⊢
  generalize (List.range t).countP (fun b => (u.testBit b && j.testBit b) != (v.testBit b && j.testBit b)) = z at h ⊢
  have : z % 2 = (x + y) % 2 := by omega
  rw [this]
  rcases Nat.mod_two_eq_zero_or_one x with hx | hx <;> rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;>
    simp [Nat.add_mod, hx, hy]

/-- `par t u` only depends on the low `t` bits. -/
theorem par_shift (t u a j : ℕ) (hj : j < 2 ^ t) : par t u (2 ^ t * a + j) = par t u j := by
  unfold par
  congr 2
  apply List.countP_congr
  intro b hb
  rw [List.mem_range] at hb
  rw [Nat.testBit_two_pow_mul_add a hj, if_pos hb]

theorem card_par_pow (t u : ℕ) (hu0 : u ≠ 0) (hu : u < 2 ^ t) :
    2 * ((Finset.range (2 ^ t)).filter (fun j => par t u j = true)).card = 2 ^ t := by
  obtain ⟨b0, hb0⟩ := Nat.exists_testBit_of_ne_zero hu0
  have hb0t : b0 < t := by
    by_contra h
    push Not at h
    have : u < 2 ^ b0 := lt_of_lt_of_le hu (Nat.pow_le_pow_right (by norm_num) h)
    rw [Nat.testBit_lt_two_pow this] at hb0; exact absurd hb0 (by simp)
  have h2 : 2 ^ b0 < 2 ^ t := Nat.pow_lt_pow_right (by norm_num) hb0t
  -- the flip
  let fl : ℕ → ℕ := fun j => j ^^^ 2 ^ b0
  have hfl_lt : ∀ j, j < 2 ^ t → fl j < 2 ^ t := fun j hj => Nat.xor_lt_two_pow hj h2
  have hfl_par : ∀ j, par t u (fl j) = !par t u j := by
    intro j
    have e : fl j = 2 ^ b0 ^^^ j := Nat.xor_comm _ _
    rw [e]
    -- par t u (x ^^^ y) in second argument
    unfold par
    have h := countP_xor_aux (List.range t) (fun b => u.testBit b && (2 ^ b0).testBit b)
      (fun b => u.testBit b && j.testBit b)
    have e2 : (fun b => u.testBit b && (2 ^ b0 ^^^ j).testBit b) =
        (fun b => (u.testBit b && (2 ^ b0).testBit b) != (u.testBit b && j.testBit b)) := by
      funext b; rw [Nat.testBit_xor]; cases u.testBit b <;> cases (2 ^ b0).testBit b <;> cases j.testBit b <;> rfl
    rw [e2]
    have h1 : (List.range t).countP (fun b => u.testBit b && (2 ^ b0).testBit b) = 1 := by
      rw [List.countP_congr (q := fun b => b == b0) (by
        intro b _; simp only [Nat.testBit_two_pow, beq_iff_eq]
        by_cases hb : b = b0
        · subst hb; simp [hb0]
        · simp [hb, Ne.symm hb])]
      rw [← List.count]
      exact List.count_eq_one_of_mem List.nodup_range (List.mem_range.2 hb0t)
    rw [h1] at h
    generalize (List.range t).countP (fun b => u.testBit b && j.testBit b) = y at h ⊢
    generalize (List.range t).countP (fun b => (u.testBit b && (2 ^ b0).testBit b) != (u.testBit b && j.testBit b)) = z at h ⊢
    have : z % 2 = (1 + y) % 2 := by omega
    rw [this]
    rcases Nat.mod_two_eq_zero_or_one y with hy | hy <;> simp [Nat.add_mod, hy]
  have hinv : ∀ j, fl (fl j) = j := by intro j; simp [fl, Nat.xor_assoc]
  set S := (Finset.range (2 ^ t)).filter (fun j => par t u j = true)
  set S' := (Finset.range (2 ^ t)).filter (fun j => ¬ par t u j = true)
  have hcard : S.card = S'.card := by
    apply Finset.card_bij (fun j _ => fl j)
    · intro j hj; simp only [S, S', Finset.mem_filter, Finset.mem_range] at hj ⊢
      exact ⟨hfl_lt j hj.1, by rw [hfl_par, hj.2]; simp⟩
    · intro a _ b _ h; have := congrArg fl h; rwa [hinv, hinv] at this
    · intro j hj; simp only [S, S', Finset.mem_filter, Finset.mem_range] at hj
      refine ⟨fl j, ?_, hinv j⟩
      simp only [S, Finset.mem_filter, Finset.mem_range]
      exact ⟨hfl_lt j hj.1, by rw [hfl_par]; simpa using hj.2⟩
  have htot := Finset.card_filter_add_card_filter_not (s := Finset.range (2 ^ t))
    (p := fun j => par t u j = true)
  simp only [Finset.card_range] at htot
  change S.card + S'.card = 2 ^ t at htot
  omega

theorem card_par_mul (t u s : ℕ) (hu0 : u ≠ 0) (hu : u < 2 ^ t) :
    2 * ((Finset.range (2 ^ t * s)).filter (fun j => par t u j = true)).card = 2 ^ t * s := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [Finset.card_filter, Nat.mul_succ, Finset.sum_range_add, ← Finset.card_filter, mul_add, ih]
    have : (∑ x ∈ Finset.range (2 ^ t), if par t u (2 ^ t * s + x) = true then 1 else 0) =
        ((Finset.range (2 ^ t)).filter (fun j => par t u j = true)).card := by
      rw [Finset.card_filter]
      apply Finset.sum_congr rfl
      intro x hx; rw [par_shift t u s x (Finset.mem_range.1 hx)]
    rw [this, card_par_pow t u hu0 hu]

theorem card_fin_filter (n : ℕ) (p : ℕ → Bool) :
    ((Finset.univ : Finset (Fin n)).filter (fun j => p j.val = true)).card =
      ((Finset.range n).filter (fun j => p j = true)).card := by
  rw [← Finset.card_map Fin.valEmbedding]
  congr 1
  ext x; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.valEmbedding_apply, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j.2, hj⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨x, h1⟩, h2, rfl⟩

end SetCoverThreshold.SetCover.SCT.P_MEALY

open SetCoverThreshold.SetCover.SCT.P_MEALY in
theorem SetCoverThreshold.SetCover.SCT.hcode_isCode_pf (t k s : ℕ) (hk : k < 2 ^ t) :
    IsCode (2 ^ t * s) k (fun (i : Fin k) (j : Fin (2 ^ t * s)) => hcodeRaw t i j) := by
  constructor
  · intro i
    have := card_fin_filter (2 ^ t * s) (fun j => par t (i.val + 1) j)
    show 2 * ((Finset.univ : Finset (Fin (2 ^ t * s))).filter
      (fun j => par t (i.val + 1) j.val = true)).card = _
    rw [this]
    exact card_par_mul t (i.val + 1) s (by omega) (by omega)
  · intro i i' hii'
    have hne : (i.val + 1) ^^^ (i'.val + 1) ≠ 0 := by
      intro h; apply hii'; ext
      have h2 := congrArg (· ^^^ (i'.val + 1)) h
      simp only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, Nat.zero_xor] at h2
      omega
    have hlt : (i.val + 1) ^^^ (i'.val + 1) < 2 ^ t := Nat.xor_lt_two_pow (by omega) (by omega)
    have hd : hammingDist (fun j : Fin (2 ^ t * s) => hcodeRaw t i j)
        (fun j : Fin (2 ^ t * s) => hcodeRaw t i' j) =
        ((Finset.range (2 ^ t * s)).filter
          (fun j => par t ((i.val + 1) ^^^ (i'.val + 1)) j = true)).card := by
      rw [← card_fin_filter]
      unfold hammingDist
      congr 1
      apply Finset.filter_congr
      intro j _
      simp only [hcodeRaw_eq, par_xor]
      cases par t (i.val + 1) j <;> cases par t (i'.val + 1) j <;> simp
    rw [hd]
    have := card_par_mul t _ s hne hlt
    omega


open CookPvsNP SetCoverThreshold.SetCover SetCoverThreshold.SetCover.SCT in
theorem solution (t k s : ℕ) (hk : k < 2 ^ t) :
    IsCode (2 ^ t * s) k (fun (i : Fin k) (j : Fin (2 ^ t * s)) => hcodeRaw t i j) := by
  apply SetCoverThreshold.SetCover.SCT.hcode_isCode_pf <;> assumption
