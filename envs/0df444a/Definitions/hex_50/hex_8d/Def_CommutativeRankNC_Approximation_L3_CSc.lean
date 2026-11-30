-- Prove2me | Definitions.hex_50.hex_8d.Def_CommutativeRankNC_Approximation_L3_CSc
-- name    : CommutativeRankNC_Approximation_L3_CSc
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:03:46.455074+00:00
-- url     : https://prove2.me/theorems/508d8822-dcb5-5507-a9df-31e437306992
-- title:
--   Carry-save to binary conversion (value)
-- statement:
--   Conversion of a carry-save number to binary by a Kogge–Stone parallel-prefix adder (`csBin`): the binary bits, the sign bit, a nonzero flag and the magnitude in sign/magnitude form are computed, and their values are proved correct: the binary value equals $z=(x_0+x_1)\bmod 2^W$, the flag is $[z\neq0]$, and the magnitude is $2^W-z$ if $2z\ge2^W$ and $z$ otherwise.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_ff.hex_1a.Def_CommutativeRankNC_Approximation_L3_CSa
section
namespace CommutativeRankNC.Approximation.UC.CS
theorem scan_gen {α : Type} (op : α → α → α) (F : ℕ → ℕ → α)
    (hF : ∀ a m n, F a (m + n) = op (F (a + m) n) (F a m)) (S : ℕ → ℕ → α) (J W : ℕ)
    (h0 : ∀ i < W, S 0 i = F i 1)
    (hs : ∀ j < J, ∀ i < W, S (j + 1) i = if i < 2 ^ j then S j i else op (S j i) (S j (i - 2 ^ j))) :
    ∀ j ≤ J, ∀ i < W, S j i = F (i + 1 - min (2 ^ j) (i + 1)) (min (2 ^ j) (i + 1)) := by
  intro j
  induction j with
  | zero => intro _ i hi; rw [h0 i hi]; simp
  | succ j ih =>
    intro hj i hi
    rw [hs j (by omega) i hi]
    have hp : 0 < 2 ^ j := by positivity
    have e2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ]; ring
    split_ifs with hij
    · rw [ih (by omega) i hi]
      have m1 : min (2 ^ j) (i + 1) = i + 1 := by omega
      have m2 : min (2 ^ (j + 1)) (i + 1) = i + 1 := by omega
      rw [m1, m2]
    · rw [ih (by omega) i hi, ih (by omega) (i - 2 ^ j) (by omega)]
      have m1 : min (2 ^ j) (i + 1) = 2 ^ j := by omega
      rw [m1]
      set m := min (2 ^ j) (i - 2 ^ j + 1) with hm
      have hw : min (2 ^ (j + 1)) (i + 1) = m + 2 ^ j := by rw [e2]; omega
      rw [hw, hF]
      congr 2 <;> omega
def cr (g p : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => false
  | n + 1 => g (a + n) || (p (a + n) && cr g p a n)
def pr (p : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => pr p a n && p (a + n)
theorem cr_add (g p : ℕ → Bool) (a m n : ℕ) :
    cr g p a (m + n) = (cr g p (a + m) n || (pr p (a + m) n && cr g p a m)) := by
  induction n with
  | zero => simp [cr, pr]
  | succ n ih =>
    rw [← Nat.add_assoc, cr, ih, cr, pr, show a + (m + n) = a + m + n by omega]
    cases g (a + m + n) <;> cases p (a + m + n) <;> cases cr g p (a + m) n <;>
      cases pr p (a + m) n <;> cases cr g p a m <;> rfl
theorem pr_add (p : ℕ → Bool) (a m n : ℕ) : pr p a (m + n) = (pr p (a + m) n && pr p a m) := by
  induction n with
  | zero => simp [pr]
  | succ n ih =>
    rw [← Nat.add_assoc, pr, ih, pr, show a + (m + n) = a + m + n by omega]
    cases pr p (a + m) n <;> cases p (a + m + n) <;> cases pr p a m <;> rfl
def orw (z : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => false
  | n + 1 => orw z a n || z (a + n)
theorem orw_add (z : ℕ → Bool) (a m n : ℕ) : orw z a (m + n) = (orw z (a + m) n || orw z a m) := by
  induction n with
  | zero => simp [orw]
  | succ n ih =>
    rw [← Nat.add_assoc, orw, ih, orw, show a + (m + n) = a + m + n by omega]
    cases orw z (a + m) n <;> cases z (a + m + n) <;> cases orw z a m <;> rfl
theorem orw_iff (z : ℕ → Bool) (a n : ℕ) : orw z a n = true ↔ ∃ k < n, z (a + k) = true := by
  induction n with
  | zero => simp [orw]
  | succ n ih =>
    simp only [orw, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨k, hk, h⟩ | h)
      · exact ⟨k, by omega, h⟩
      · exact ⟨n, by omega, h⟩
    · rintro ⟨k, hk, h⟩
      by_cases hkn : k < n
      · exact Or.inl ⟨k, hkn, h⟩
      · right; have : k = n := by omega
        rwa [this] at h
theorem ripple (x y : ℕ → Bool) : ∀ n,
    bvN (fun i => xor (xor (x i) (y i)) (cr (fun i => x i && y i) (fun i => xor (x i) (y i)) 0 i)) n +
      (if cr (fun i => x i && y i) (fun i => xor (x i) (y i)) 0 n then 2 ^ n else 0) =
      bvN x n + bvN y n := by
  intro n
  induction n with
  | zero => simp [bvN, cr]
  | succ n ih =>
    rw [bvN_succ, bvN_succ, bvN_succ, cr, pow_succ]
    simp only [zero_add] at ih ⊢
    generalize cr (fun i => x i && y i) (fun i => xor (x i) (y i)) 0 n = c at ih ⊢
    cases x n <;> cases y n <;> cases c <;> simp at ih ⊢ <;> omega
theorem ripple_mod (x y : ℕ → Bool) (n : ℕ) :
    bvN (fun i => xor (xor (x i) (y i)) (cr (fun i => x i && y i) (fun i => xor (x i) (y i)) 0 i)) n =
      (bvN x n + bvN y n) % 2 ^ n := by
  have h := ripple x y n
  have hl := bvN_lt (fun i => xor (xor (x i) (y i)) (cr (fun i => x i && y i) (fun i => xor (x i) (y i)) 0 i)) n
  rw [← h]
  split_ifs
  · rw [Nat.add_mod_right, Nat.mod_eq_of_lt hl]
  · rw [add_zero, Nat.mod_eq_of_lt hl]
theorem bvN_eq_zero (f : ℕ → Bool) (W : ℕ) : bvN f W = 0 ↔ ∀ k < W, f k = false := by
  induction W with
  | zero => simp [bvN]
  | succ W ih =>
    rw [bvN_succ]
    constructor
    · intro h k hk
      have h1 : bvN f W = 0 := by omega
      by_cases hkW : k < W
      · exact (ih.1 h1) k hkW
      · have : k = W := by omega
        subst this
        by_contra hc
        have hc' : f k = true := by simpa using hc
        rw [hc'] at h; simp at h
    · intro h
      rw [ih.2 (fun k hk => h k (by omega)), h W (by omega)]; simp
theorem neg_bits (z : ℕ → Bool) : ∀ W,
    bvN (fun i => xor (z i) (orw z 0 i)) W + bvN z W = if bvN z W = 0 then 0 else 2 ^ W := by
  intro W
  induction W with
  | zero => simp [bvN]
  | succ W ih =>
    rw [bvN_succ, bvN_succ]
    by_cases h0 : bvN z W = 0
    · have hor : orw z 0 W = false := by
        rcases ho : orw z 0 W
        · rfl
        · obtain ⟨k, hk, hz⟩ := (orw_iff z 0 W).1 ho
          have := (bvN_eq_zero z W).1 h0 k hk
          simp at hz; rw [hz] at this; exact absurd this (by simp)
      rw [h0, if_pos rfl] at ih
      rw [h0, hor]
      cases z W <;> simp at ih ⊢ <;> [omega; (rw [pow_succ]; omega)]
    · have hor : orw z 0 W = true := by
        by_contra hc
        apply h0; rw [bvN_eq_zero]; intro k hk
        by_contra hk'
        apply hc; exact (orw_iff z 0 W).2 ⟨k, hk, by simpa using hk'⟩
      rw [if_neg h0] at ih
      have hne : bvN z W + (if z W = true then 2 ^ W else 0) ≠ 0 := by omega
      rw [hor, if_neg hne, pow_succ]
      cases z W <;> simp at ih ⊢ <;> omega
theorem sign_iff (z : ℕ → Bool) (W : ℕ) (hW : 0 < W) :
    (2 ^ W ≤ 2 * bvN z W) ↔ z (W - 1) = true := by
  obtain ⟨V, rfl⟩ : ∃ V, W = V + 1 := ⟨W - 1, by omega⟩
  rw [bvN_succ, pow_succ, Nat.add_sub_cancel]
  have := bvN_lt z V
  cases z V <;> simp <;> omega
end CommutativeRankNC.Approximation.UC.CS
end
section
namespace CommutativeRankNC.Approximation.UC.CS
open Blk
section gen
variable {P : Prog} {N self : ℕ} {ctx : List (ℕ × Block)} {R t : ℕ} {pfx : List ℕ}
  {dims : List E} {body : BBody}
theorem gate_or_gen (env : LeafEnv P N self ctx R t pfx dims body) (dq : List ℕ) (hdq : InD N dims dq)
    (r1 r2 : BRef) (hred : red N (padN R (pfx ++ dq)) body = .or r1 r2)
    (o1 : ROk P N self ctx R (padN R (pfx ++ dq)) r1) (o2 : ROk P N self ctx R (padN R (pfx ++ dq)) r2) :
    (∀ x : List Bool, x.length = N → val P x self (padN R (pfx ++ dq)) =
      (refV P x self ctx R (padN R (pfx ++ dq)) r1 || refV P x self ctx R (padN R (pfx ++ dq)) r2)) ∧
    dep P N self (padN R (pfx ++ dq)) ≤
      max (refD P N self ctx R (padN R (pfx ++ dq)) r1) (refD P N self ctx R (padN R (pfx ++ dq)) r2) + 1 :=
  let h := gate_ext env dq hdq (.or r1 r2) (by rw [hred]; rfl) ⟨o1, o2⟩
  ⟨fun x hx => h.1 x hx, h.2⟩
theorem gate_and_gen (env : LeafEnv P N self ctx R t pfx dims body) (dq : List ℕ) (hdq : InD N dims dq)
    (r1 r2 : BRef) (hred : red N (padN R (pfx ++ dq)) body = .and r1 r2)
    (o1 : ROk P N self ctx R (padN R (pfx ++ dq)) r1) (o2 : ROk P N self ctx R (padN R (pfx ++ dq)) r2) :
    (∀ x : List Bool, x.length = N → val P x self (padN R (pfx ++ dq)) =
      (refV P x self ctx R (padN R (pfx ++ dq)) r1 && refV P x self ctx R (padN R (pfx ++ dq)) r2)) ∧
    dep P N self (padN R (pfx ++ dq)) ≤
      max (refD P N self ctx R (padN R (pfx ++ dq)) r1) (refD P N self ctx R (padN R (pfx ++ dq)) r2) + 1 :=
  let h := gate_ext env dq hdq (.and r1 r2) (by rw [hred]; rfl) ⟨o1, o2⟩
  ⟨fun x hx => h.1 x hx, h.2⟩
end gen
section bin
variable {P : Prog} {N self : ℕ} {ctx : List (ℕ × Block)} {R : ℕ} {pfx : List ℕ}
  {LE WE : E} {X : E → E → BRef} {L W : ℕ}
theorem inD_bin (hL : ∀ σ, LE.eval N σ = L) (hW : ∀ σ, WE.eval N σ = W) (r g i : ℕ) :
    InD N (csBinDims LE WE) [r, g, i] ↔ r < 2 * L + 3 ∧ g < 5 ∧ i < W := by
  simp [InD, csBinDims, E.eval, hL, hW]
theorem bin_rd0 (hL : ∀ σ, LE.eval N σ = L) (hW : ∀ σ, WE.eval N σ = W) (g i : ℕ) (hg : g < 5) :
    red N (padN R (pfx ++ [0, g, i])) (csBinBody pfx.length LE WE X) =
      red N (padN R (pfx ++ [0, g, i]))
       (if g = 0 then .or (X (.c 0) (.v (pfx.length + 2))) (X (.c 1) (.v (pfx.length + 2)))
        else if g = 1 then .and (X (.c 0) (.v (pfx.length + 2))) (X (.c 1) (.v (pfx.length + 2)))
        else if g = 2 then .not (.loc pfx.length [] [.v pfx.length, .c 1, .v (pfx.length + 2)])
        else if g = 3 then .and (.loc pfx.length [] [.v pfx.length, .c 0, .v (pfx.length + 2)])
          (.loc pfx.length [] [.v pfx.length, .c 2, .v (pfx.length + 2)])
        else .const false) := by
  interval_cases g <;> simp [csBinBody, red, E.eval, pad_get_add, pad_get_zero]
theorem bin_rdS (hL : ∀ σ, LE.eval N σ = L) (hW : ∀ σ, WE.eval N σ = W) (r g i : ℕ) (hg : g < 5)
    (hr1 : 1 ≤ r) (hrL : r ≤ L) :
    red N (padN R (pfx ++ [r, g, i])) (csBinBody pfx.length LE WE X) =
      red N (padN R (pfx ++ [r, g, i]))
       (if i < 2 ^ (r - 1) then
          (if g = 1 then cpy (.loc pfx.length [] [.sub (.v pfx.length) (.c 1), .c 1, .v (pfx.length + 2)])
           else if g = 3 then cpy (.loc pfx.length [] [.sub (.v pfx.length) (.c 1), .c 3, .v (pfx.length + 2)])
           else .const false)
        else
          (if g = 0 then .and (.loc pfx.length [] [.sub (.v pfx.length) (.c 1), .c 3, .v (pfx.length + 2)])
              (.loc pfx.length [] [.sub (.v pfx.length) (.c 1), .c 1,
                .sub (.v (pfx.length + 2)) (pw2c (.sub (.v pfx.length) (.c 1)) LE)])
           else if g = 1 then .or (.loc pfx.length [] [.sub (.v pfx.length) (.c 1), .c 1, .v (pfx.length + 2)])
              (.loc pfx.length [] [.v pfx.length, .c 0, .v (pfx.length + 2)])
           else if g = 3 then .and (.loc pfx.length [] [.sub (.v pfx.length) (.c 1), .c 3, .v (pfx.length + 2)])
              (.loc pfx.length [] [.sub (.v pfx.length) (.c 1), .c 3,
                .sub (.v (pfx.length + 2)) (pw2c (.sub (.v pfx.length) (.c 1)) LE)])
           else .const false)) := by
  have c1 : r - 1 < L := by omega
  by_cases hi : i < 2 ^ (r - 1) <;>
  interval_cases g <;> simp [csBinBody, red, E.eval, pad_get_add, pad_get_zero, pw2c, hL, hW, c1, hi,
    show ¬ r < 1 by omega, show r < L + 1 by omega]
theorem bin_rdSum (hL : ∀ σ, LE.eval N σ = L) (hW : ∀ σ, WE.eval N σ = W) (g i : ℕ) (hg : g < 5) :
    red N (padN R (pfx ++ [L + 1, g, i])) (csBinBody pfx.length LE WE X) =
      red N (padN R (pfx ++ [L + 1, g, i]))
       (if i < 1 then
          (if g = 3 then cpy (.loc pfx.length [] [.c 0, .c 3, .v (pfx.length + 2)]) else .const false)
        else
          (if g = 0 then .or (.loc pfx.length [] [.c 0, .c 3, .v (pfx.length + 2)])
              (.loc pfx.length [] [LE, .c 1, .sub (.v (pfx.length + 2)) (.c 1)])
           else if g = 1 then .and (.loc pfx.length [] [.c 0, .c 3, .v (pfx.length + 2)])
              (.loc pfx.length [] [LE, .c 1, .sub (.v (pfx.length + 2)) (.c 1)])
           else if g = 2 then .not (.loc pfx.length [] [.v pfx.length, .c 1, .v (pfx.length + 2)])
           else if g = 3 then .and (.loc pfx.length [] [.v pfx.length, .c 0, .v (pfx.length + 2)])
              (.loc pfx.length [] [.v pfx.length, .c 2, .v (pfx.length + 2)])
           else .const false)) := by
  by_cases hi : i < 1 <;>
  interval_cases g <;> simp [csBinBody, red, E.eval, pad_get_add, pad_get_zero, pw2c, hL, hW, hi]
theorem bin_rdOr (hL : ∀ σ, LE.eval N σ = L) (hW : ∀ σ, WE.eval N σ = W) (r g i : ℕ) (hg : g < 5)
    (hr1 : L + 2 ≤ r) (hrL : r ≤ 2 * L + 1) :
    red N (padN R (pfx ++ [r, g, i])) (csBinBody pfx.length LE WE X) =
      red N (padN R (pfx ++ [r, g, i]))
       (if g = 3 then
          (if i < 2 ^ (r - (L + 2)) then
            cpy (.loc pfx.length [] [.sub (.v pfx.length) (.c 1), .c 3, .v (pfx.length + 2)])
           else .or (.loc pfx.length [] [.sub (.v pfx.length) (.c 1), .c 3, .v (pfx.length + 2)])
            (.loc pfx.length [] [.sub (.v pfx.length) (.c 1), .c 3,
              .sub (.v (pfx.length + 2)) (pw2c (.sub (.v pfx.length) (.add LE (.c 2))) LE)]))
        else .const false) := by
  have c1 : r - (L + 2) < L := by omega
  by_cases hi : i < 2 ^ (r - (L + 2)) <;>
  interval_cases g <;> simp [csBinBody, red, E.eval, pad_get_add, pad_get_zero, pw2c, hL, hW, c1, hi,
    show ¬ r < 1 by omega, show ¬ r < L + 1 by omega, show ¬ r < L + 2 by omega,
    show r < 2 * L + 2 by omega]
theorem bin_rdMag (hL : ∀ σ, LE.eval N σ = L) (hW : ∀ σ, WE.eval N σ = W) (g i : ℕ) (hg : g < 5) :
    red N (padN R (pfx ++ [2 * L + 2, g, i])) (csBinBody pfx.length LE WE X) =
      red N (padN R (pfx ++ [2 * L + 2, g, i]))
       (if i < 1 then
          (if g = 4 then cpy (.loc pfx.length [] [.add LE (.c 1), .c 3, .v (pfx.length + 2)])
           else .const false)
        else
          (if g = 0 then .and (.loc pfx.length [] [.add LE (.c 1), .c 3, .sub WE (.c 1)])
              (.loc pfx.length [] [.add (.mul (.c 2) LE) (.c 1), .c 3, .sub (.v (pfx.length + 2)) (.c 1)])
           else if g = 1 then .or (.loc pfx.length [] [.add LE (.c 1), .c 3, .v (pfx.length + 2)])
              (.loc pfx.length [] [.v pfx.length, .c 0, .v (pfx.length + 2)])
           else if g = 2 then .and (.loc pfx.length [] [.add LE (.c 1), .c 3, .v (pfx.length + 2)])
              (.loc pfx.length [] [.v pfx.length, .c 0, .v (pfx.length + 2)])
           else if g = 3 then .not (.loc pfx.length [] [.v pfx.length, .c 2, .v (pfx.length + 2)])
           else .and (.loc pfx.length [] [.v pfx.length, .c 1, .v (pfx.length + 2)])
              (.loc pfx.length [] [.v pfx.length, .c 3, .v (pfx.length + 2)]))) := by
  by_cases hi : i < 1 <;>
  interval_cases g <;> simp [csBinBody, red, E.eval, pad_get_add, pad_get_zero, pw2c, hL, hW, hi,
    show ¬ (2 * L + 2 ≤ L) by omega, show ¬ (2 * L + 2 < L + 1) by omega, show ¬ (2 * L + 2 < L + 2) by omega]
end bin
end CommutativeRankNC.Approximation.UC.CS
end
section
namespace CommutativeRankNC.Approximation.UC.CS
open Blk
theorem red_cpy (N : ℕ) (σ : List ℕ) (r : BRef) : red N σ (cpy r) = cpy r := rfl
theorem csBin_val_proof (P : Prog) (x : List Bool) (self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (LE WE : E) (X : E → E → BRef) (L W : ℕ)
    (hL : ∀ σ, LE.eval x.length σ = L) (hW : ∀ σ, WE.eval x.length σ = W) (hWL : W ≤ 2 ^ L)
    (env : LeafEnv P x.length self ctx R t pfx (csBinDims LE WE) (csBinBody t LE WE X))
    (xb : ℕ → ℕ → Bool)
    (hX : ∀ g i p, g < 5 → i < W → p < 2 →
      ROk P x.length self ctx R (padN R (pfx ++ [0, g, i])) (X (.c p) (.v (t + 2))) ∧
      refV P x self ctx R (padN R (pfx ++ [0, g, i])) (X (.c p) (.v (t + 2))) = xb p i) :
    bvN (fun i => val P x self (padN R (pfx ++ [L + 1, 3, i]))) W = csv xb W % 2 ^ W ∧
    (0 < W → val P x self (padN R (pfx ++ [2 * L + 1, 3, W - 1])) = decide (csv xb W % 2 ^ W ≠ 0)) ∧
    bvN (fun i => val P x self (padN R (pfx ++ [2 * L + 2, 4, i]))) W =
      (if 2 ^ W ≤ 2 * (csv xb W % 2 ^ W) then 2 ^ W - csv xb W % 2 ^ W else csv xb W % 2 ^ W) := by
  have ht := env.len; subst ht
  have IN : ∀ r g i, r < 2 * L + 3 → g < 5 → i < W → InD x.length (csBinDims LE WE) [r, g, i] :=
    fun r g i h1 h2 h3 => (inD_bin hL hW r g i).2 ⟨h1, h2, h3⟩
  have rd0 := fun g i (hg : g < 5) => bin_rd0 (N := x.length) (R := R) (pfx := pfx) (X := X) hL hW g i hg
  have rdS := fun r g i (hg : g < 5) (h1 : 1 ≤ r) (h2 : r ≤ L) =>
    bin_rdS (N := x.length) (R := R) (pfx := pfx) (X := X) hL hW r g i hg h1 h2
  have rdSum := fun g i (hg : g < 5) => bin_rdSum (N := x.length) (R := R) (pfx := pfx) (X := X) hL hW g i hg
  have rdOr := fun r g i (hg : g < 5) (h1 : L + 2 ≤ r) (h2 : r ≤ 2 * L + 1) =>
    bin_rdOr (N := x.length) (R := R) (pfx := pfx) (X := X) hL hW r g i hg h1 h2
  have rdMag := fun g i (hg : g < 5) => bin_rdMag (N := x.length) (R := R) (pfx := pfx) (X := X) hL hW g i hg
  have R0 : ∀ i < W, val P x self (padN R (pfx ++ [0, 1, i])) = (xb 0 i && xb 1 i) ∧
      val P x self (padN R (pfx ++ [0, 3, i])) = xor (xb 0 i) (xb 1 i) := by
    intro i hi
    have g0 := gate_or_gen env [0, 0, i] (IN 0 0 i (by omega) (by norm_num) hi) _ _
      (by simpa [red] using rd0 0 i (by norm_num))
      (hX 0 i 0 (by norm_num) hi (by norm_num)).1 (hX 0 i 1 (by norm_num) hi (by norm_num)).1
    have g1 := gate_and_gen env [0, 1, i] (IN 0 1 i (by omega) (by norm_num) hi) _ _
      (by simpa [red] using rd0 1 i (by norm_num))
      (hX 1 i 0 (by norm_num) hi (by norm_num)).1 (hX 1 i 1 (by norm_num) hi (by norm_num)).1
    have g2 := gate_not env [0, 2, i] (IN 0 2 i (by omega) (by norm_num) hi) _
      (by simpa [red] using rd0 2 i (by norm_num)) [0, 1, i]
      (by simp [E.eval, pad_get_add, pad_get_zero]) (IN 0 1 i (by omega) (by norm_num) hi)
      (by simp [lexLt])
    have g3 := gate_and env [0, 3, i] (IN 0 3 i (by omega) (by norm_num) hi) _ _
      (by simpa [red] using rd0 3 i (by norm_num)) [0, 0, i] [0, 2, i]
      (by simp [E.eval, pad_get_add, pad_get_zero]) (by simp [E.eval, pad_get_add, pad_get_zero])
      (IN 0 0 i (by omega) (by norm_num) hi) (IN 0 2 i (by omega) (by norm_num) hi)
      (by simp [lexLt]) (by simp [lexLt])
    rw [g3.1 x rfl, g2.1 x rfl, g1.1 x rfl, g0.1 x rfl, (hX 0 i 0 (by norm_num) hi (by norm_num)).2,
      (hX 0 i 1 (by norm_num) hi (by norm_num)).2, (hX 1 i 0 (by norm_num) hi (by norm_num)).2,
      (hX 1 i 1 (by norm_num) hi (by norm_num)).2]
    refine ⟨rfl, ?_⟩
    cases xb 0 i <;> cases xb 1 i <;> rfl
  have SC := scan_gen (α := Bool × Bool) (fun a b => (a.1 || (a.2 && b.1), a.2 && b.2))
    (fun a n => (cr (fun i => xb 0 i && xb 1 i) (fun i => xor (xb 0 i) (xb 1 i)) a n,
      pr (fun i => xor (xb 0 i) (xb 1 i)) a n))
    (by intro a m n; simp only [cr_add, pr_add])
    (fun j i => (val P x self (padN R (pfx ++ [j, 1, i])), val P x self (padN R (pfx ++ [j, 3, i])))) L W
    (by intro i hi; simp [cr, pr, R0 i hi])
    (by
      intro j hj i hi
      by_cases hi2 : i < 2 ^ j
      · have c1 := gate_cpy env [j + 1, 1, i] (IN _ 1 i (by omega) (by norm_num) hi) _
          (by simpa [red, red_cpy, hi2] using rdS (j + 1) 1 i (by norm_num) (by omega) (by omega)) [j, 1, i]
          (by simp [E.eval, pad_get_add, pad_get_zero]) (IN j 1 i (by omega) (by norm_num) hi)
          (Or.inl (by omega))
        have c3 := gate_cpy env [j + 1, 3, i] (IN _ 3 i (by omega) (by norm_num) hi) _
          (by simpa [red, red_cpy, hi2] using rdS (j + 1) 3 i (by norm_num) (by omega) (by omega)) [j, 3, i]
          (by simp [E.eval, pad_get_add, pad_get_zero]) (IN j 3 i (by omega) (by norm_num) hi)
          (Or.inl (by omega))
        rw [if_pos hi2, c1.1 x rfl, c3.1 x rfl]
      · have hjL : j < L := hj
        have hi' : i - 2 ^ j < W := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi
        have a0 := gate_and env [j + 1, 0, i] (IN _ 0 i (by omega) (by norm_num) hi) _ _
          (by simpa [red, hi2] using rdS (j + 1) 0 i (by norm_num) (by omega) (by omega))
          [j, 3, i] [j, 1, i - 2 ^ j]
          (by simp [E.eval, pad_get_add, pad_get_zero]) (by simp [E.eval, pad_get_add, pad_get_zero, pw2c, hL, hjL])
          (IN j 3 i (by omega) (by norm_num) hi) (IN j 1 _ (by omega) (by norm_num) hi')
          (Or.inl (by omega)) (Or.inl (by omega))
        have a1 := gate_or env [j + 1, 1, i] (IN _ 1 i (by omega) (by norm_num) hi) _ _
          (by simpa [red, hi2] using rdS (j + 1) 1 i (by norm_num) (by omega) (by omega))
          [j, 1, i] [j + 1, 0, i]
          (by simp [E.eval, pad_get_add, pad_get_zero]) (by simp [E.eval, pad_get_add, pad_get_zero])
          (IN j 1 i (by omega) (by norm_num) hi) (IN _ 0 i (by omega) (by norm_num) hi)
          (Or.inl (by omega)) (Or.inr ⟨rfl, Or.inl (by omega)⟩)
        have a3 := gate_and env [j + 1, 3, i] (IN _ 3 i (by omega) (by norm_num) hi) _ _
          (by simpa [red, hi2] using rdS (j + 1) 3 i (by norm_num) (by omega) (by omega))
          [j, 3, i] [j, 3, i - 2 ^ j]
          (by simp [E.eval, pad_get_add, pad_get_zero]) (by simp [E.eval, pad_get_add, pad_get_zero, pw2c, hL, hjL])
          (IN j 3 i (by omega) (by norm_num) hi) (IN j 3 _ (by omega) (by norm_num) hi')
          (Or.inl (by omega)) (Or.inl (by omega))
        rw [if_neg hi2, a1.1 x rfl, a0.1 x rfl, a3.1 x rfl])
  have hGL : ∀ i, 1 ≤ i → i ≤ W → val P x self (padN R (pfx ++ [L, 1, i - 1])) =
      cr (fun i => xb 0 i && xb 1 i) (fun i => xor (xb 0 i) (xb 1 i)) 0 i := by
    intro i h1 h2
    have := congrArg Prod.fst (SC L le_rfl (i - 1) (by omega))
    simp only at this
    rw [this, show i - 1 + 1 = i by omega, show min (2 ^ L) i = i by omega, Nat.sub_self]
  have ZZ : ∀ i < W, val P x self (padN R (pfx ++ [L + 1, 3, i])) =
      xor (xor (xb 0 i) (xb 1 i)) (cr (fun i => xb 0 i && xb 1 i) (fun i => xor (xb 0 i) (xb 1 i)) 0 i) := by
    intro i hi
    by_cases hi0 : i < 1
    · have hi0' : i = 0 := by omega
      subst hi0'
      have c := gate_cpy env [L + 1, 3, 0] (IN _ 3 0 (by omega) (by norm_num) hi) _
        (by simpa [red, red_cpy] using rdSum 3 0 (by norm_num)) [0, 3, 0]
        (by simp [E.eval, pad_get_add, pad_get_zero]) (IN 0 3 0 (by omega) (by norm_num) hi)
        (Or.inl (by omega))
      rw [c.1 x rfl, (R0 0 hi).2]; simp [cr]
    · have hL1 : ∀ σ, LE.eval x.length σ = L := hL
      have s0 := gate_or env [L + 1, 0, i] (IN _ 0 i (by omega) (by norm_num) hi) _ _
        (by simpa [red, hi0] using rdSum 0 i (by norm_num)) [0, 3, i] [L, 1, i - 1]
        (by simp [E.eval, pad_get_add, pad_get_zero]) (by simp [E.eval, pad_get_add, pad_get_zero, hL1])
        (IN 0 3 i (by omega) (by norm_num) hi) (IN L 1 _ (by omega) (by norm_num) (by omega))
        (Or.inl (by omega)) (Or.inl (by omega))
      have s1 := gate_and env [L + 1, 1, i] (IN _ 1 i (by omega) (by norm_num) hi) _ _
        (by simpa [red, hi0] using rdSum 1 i (by norm_num)) [0, 3, i] [L, 1, i - 1]
        (by simp [E.eval, pad_get_add, pad_get_zero]) (by simp [E.eval, pad_get_add, pad_get_zero, hL1])
        (IN 0 3 i (by omega) (by norm_num) hi) (IN L 1 _ (by omega) (by norm_num) (by omega))
        (Or.inl (by omega)) (Or.inl (by omega))
      have s2 := gate_not env [L + 1, 2, i] (IN _ 2 i (by omega) (by norm_num) hi) _
        (by simpa [red, hi0] using rdSum 2 i (by norm_num)) [L + 1, 1, i]
        (by simp [E.eval, pad_get_add, pad_get_zero]) (IN _ 1 i (by omega) (by norm_num) hi)
        (Or.inr ⟨rfl, Or.inl (by omega)⟩)
      have s3 := gate_and env [L + 1, 3, i] (IN _ 3 i (by omega) (by norm_num) hi) _ _
        (by simpa [red, hi0] using rdSum 3 i (by norm_num)) [L + 1, 0, i] [L + 1, 2, i]
        (by simp [E.eval, pad_get_add, pad_get_zero]) (by simp [E.eval, pad_get_add, pad_get_zero])
        (IN _ 0 i (by omega) (by norm_num) hi) (IN _ 2 i (by omega) (by norm_num) hi)
        (Or.inr ⟨rfl, Or.inl (by omega)⟩) (Or.inr ⟨rfl, Or.inl (by omega)⟩)
      rw [s3.1 x rfl, s2.1 x rfl, s1.1 x rfl, s0.1 x rfl, (R0 i hi).2, hGL i (by omega) (by omega)]
      generalize cr (fun i => xb 0 i && xb 1 i) (fun i => xor (xb 0 i) (xb 1 i)) 0 i = c
      cases xb 0 i <;> cases xb 1 i <;> cases c <;> rfl
  have hZ : bvN (fun i => val P x self (padN R (pfx ++ [L + 1, 3, i]))) W = csv xb W % 2 ^ W := by
    rw [bvN_congr _ _ W ZZ, ripple_mod]; rfl
  set zf : ℕ → Bool := fun i => val P x self (padN R (pfx ++ [L + 1, 3, i])) with hzf
  have SC2 := scan_gen (α := Bool) (fun a b => a || b) (fun a n => orw zf a n)
    (by intro a m n; exact orw_add zf a m n)
    (fun j i => val P x self (padN R (pfx ++ [L + 1 + j, 3, i]))) L W
    (by intro i hi; simp [orw, hzf])
    (by
      intro j hj i hi
      have hjL : j < L := hj
      rw [show L + 1 + (j + 1) = L + 2 + j by omega]
      by_cases hi2 : i < 2 ^ j
      · have c := gate_cpy env [L + 2 + j, 3, i] (IN _ 3 i (by omega) (by norm_num) hi) _
          (by simpa [red, red_cpy, hi2] using rdOr (L + 2 + j) 3 i (by norm_num) (by omega) (by omega))
          [L + 1 + j, 3, i]
          (by simp [E.eval, pad_get_add, pad_get_zero] <;> omega) (IN _ 3 i (by omega) (by norm_num) hi)
          (Or.inl (by omega))
        rw [if_pos hi2, c.1 x rfl]
      · have hi' : i - 2 ^ j < W := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi
        have c := gate_or env [L + 2 + j, 3, i] (IN _ 3 i (by omega) (by norm_num) hi) _ _
          (by simpa [red, hi2] using rdOr (L + 2 + j) 3 i (by norm_num) (by omega) (by omega))
          [L + 1 + j, 3, i] [L + 1 + j, 3, i - 2 ^ j]
          (by simp [E.eval, pad_get_add, pad_get_zero] <;> omega)
          (by simp [E.eval, pad_get_add, pad_get_zero, pw2c, hL, hjL] <;> omega)
          (IN _ 3 i (by omega) (by norm_num) hi) (IN _ 3 _ (by omega) (by norm_num) hi')
          (Or.inl (by omega)) (Or.inl (by omega))
        rw [if_neg hi2, c.1 x rfl])
  have OO : ∀ i < W, val P x self (padN R (pfx ++ [2 * L + 1, 3, i])) = orw zf 0 (i + 1) := by
    intro i hi
    have := SC2 L le_rfl i hi
    rw [show L + 1 + L = 2 * L + 1 by omega, show min (2 ^ L) (i + 1) = i + 1 by omega, Nat.sub_self] at this
    exact this
  have MM : ∀ i < W, val P x self (padN R (pfx ++ [2 * L + 2, 4, i])) =
      xor (zf i) (zf (W - 1) && orw zf 0 i) := by
    intro i hi
    by_cases hi0 : i < 1
    · have hi0' : i = 0 := by omega
      subst hi0'
      have c := gate_cpy env [2 * L + 2, 4, 0] (IN _ 4 0 (by omega) (by norm_num) hi) _
        (by simpa [red, red_cpy] using rdMag 4 0 (by norm_num)) [L + 1, 3, 0]
        (by simp [E.eval, pad_get_add, pad_get_zero, hL]) (IN _ 3 0 (by omega) (by norm_num) hi)
        (Or.inl (by omega))
      rw [c.1 x rfl]; simp [orw, hzf]
    · have m0 := gate_and env [2 * L + 2, 0, i] (IN _ 0 i (by omega) (by norm_num) hi) _ _
        (by simpa [red, hi0] using rdMag 0 i (by norm_num)) [L + 1, 3, W - 1] [2 * L + 1, 3, i - 1]
        (by simp [E.eval, pad_get_add, pad_get_zero, hL, hW]) (by simp [E.eval, pad_get_add, pad_get_zero, hL])
        (IN _ 3 _ (by omega) (by norm_num) (by omega)) (IN _ 3 _ (by omega) (by norm_num) (by omega))
        (Or.inl (by omega)) (Or.inl (by omega))
      have m1 := gate_or env [2 * L + 2, 1, i] (IN _ 1 i (by omega) (by norm_num) hi) _ _
        (by simpa [red, hi0] using rdMag 1 i (by norm_num)) [L + 1, 3, i] [2 * L + 2, 0, i]
        (by simp [E.eval, pad_get_add, pad_get_zero, hL]) (by simp [E.eval, pad_get_add, pad_get_zero])
        (IN _ 3 _ (by omega) (by norm_num) hi) (IN _ 0 _ (by omega) (by norm_num) hi)
        (Or.inl (by omega)) (Or.inr ⟨rfl, Or.inl (by omega)⟩)
      have m2 := gate_and env [2 * L + 2, 2, i] (IN _ 2 i (by omega) (by norm_num) hi) _ _
        (by simpa [red, hi0] using rdMag 2 i (by norm_num)) [L + 1, 3, i] [2 * L + 2, 0, i]
        (by simp [E.eval, pad_get_add, pad_get_zero, hL]) (by simp [E.eval, pad_get_add, pad_get_zero])
        (IN _ 3 _ (by omega) (by norm_num) hi) (IN _ 0 _ (by omega) (by norm_num) hi)
        (Or.inl (by omega)) (Or.inr ⟨rfl, Or.inl (by omega)⟩)
      have m3 := gate_not env [2 * L + 2, 3, i] (IN _ 3 i (by omega) (by norm_num) hi) _
        (by simpa [red, hi0] using rdMag 3 i (by norm_num)) [2 * L + 2, 2, i]
        (by simp [E.eval, pad_get_add, pad_get_zero]) (IN _ 2 _ (by omega) (by norm_num) hi)
        (Or.inr ⟨rfl, Or.inl (by omega)⟩)
      have m4 := gate_and env [2 * L + 2, 4, i] (IN _ 4 i (by omega) (by norm_num) hi) _ _
        (by simpa [red, hi0] using rdMag 4 i (by norm_num)) [2 * L + 2, 1, i] [2 * L + 2, 3, i]
        (by simp [E.eval, pad_get_add, pad_get_zero]) (by simp [E.eval, pad_get_add, pad_get_zero])
        (IN _ 1 _ (by omega) (by norm_num) hi) (IN _ 3 _ (by omega) (by norm_num) hi)
        (Or.inr ⟨rfl, Or.inl (by omega)⟩) (Or.inr ⟨rfl, Or.inl (by omega)⟩)
      rw [m4.1 x rfl, m3.1 x rfl, m2.1 x rfl, m1.1 x rfl, m0.1 x rfl, OO (i - 1) (by omega),
        show i - 1 + 1 = i by omega]
      show ((zf i || (zf (W - 1) && orw zf 0 i)) && !(zf i && (zf (W - 1) && orw zf 0 i))) =
        xor (zf i) (zf (W - 1) && orw zf 0 i)
      generalize zf i = a; generalize (zf (W - 1) && orw zf 0 i) = b
      cases a <;> cases b <;> rfl
  rw [← hZ]
  refine ⟨rfl, ?_, ?_⟩
  · intro hW0
    rw [show 2 * L + 1 = 2 * L + 1 from rfl, OO (W - 1) (by omega), show W - 1 + 1 = W by omega]
    have h1 := orw_iff zf 0 W
    have h2 := bvN_eq_zero zf W
    by_cases hb : bvN zf W = 0
    · have : orw zf 0 W = false := by
        cases h : orw zf 0 W
        · rfl
        · obtain ⟨k, hk, hk2⟩ := h1.1 h
          simp at hk2; rw [h2.1 hb k hk] at hk2; exact absurd hk2 (by simp)
      rw [this]; simp [hb]
    · have : orw zf 0 W = true := by
        refine h1.2 ?_
        by_contra hc
        push Not at hc
        exact hb (h2.2 (fun k hk => by simpa using hc k hk))
      rw [this]; simp [hb]
  · rw [bvN_congr _ _ W MM]
    rcases Nat.eq_zero_or_pos W with hW0 | hW0
    · subst hW0; simp [bvN]
    have hs := sign_iff zf W hW0
    cases hz : zf (W - 1)
    · have : ¬ (2 ^ W ≤ 2 * bvN zf W) := by rw [hs, hz]; simp
      rw [if_neg this]
      apply bvN_congr; intro b hb; simp
    · have hge : 2 ^ W ≤ 2 * bvN zf W := hs.2 hz
      rw [if_pos hge]
      have hn := neg_bits zf W
      have hne : bvN zf W ≠ 0 := by
        intro h0; rw [h0] at hge; have := Nat.one_le_two_pow (n := W); omega
      rw [if_neg hne] at hn
      have e : bvN (fun i => xor (zf i) (true && orw zf 0 i)) W =
          bvN (fun i => xor (zf i) (orw zf 0 i)) W := by
        apply bvN_congr; intro b hb; simp
      rw [e]; omega
end CommutativeRankNC.Approximation.UC.CS
end
section
namespace CommutativeRankNC.Approximation.UC.CS
open Blk
theorem csBin_val (P : Prog) (x : List Bool) (self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (LE WE : E) (X : E → E → BRef) (L W : ℕ)
    (hL : ∀ σ, LE.eval x.length σ = L) (hW : ∀ σ, WE.eval x.length σ = W) (hWL : W ≤ 2 ^ L)
    (env : LeafEnv P x.length self ctx R t pfx (csBinDims LE WE) (csBinBody t LE WE X))
    (xb : ℕ → ℕ → Bool)
    (hX : ∀ g i p, g < 5 → i < W → p < 2 →
      ROk P x.length self ctx R (padN R (pfx ++ [0, g, i])) (X (.c p) (.v (t + 2))) ∧
      refV P x self ctx R (padN R (pfx ++ [0, g, i])) (X (.c p) (.v (t + 2))) = xb p i) :
    bvN (fun i => val P x self (padN R (pfx ++ [L + 1, 3, i]))) W = csv xb W % 2 ^ W ∧
    (0 < W → val P x self (padN R (pfx ++ [2 * L + 1, 3, W - 1])) = decide (csv xb W % 2 ^ W ≠ 0)) ∧
    bvN (fun i => val P x self (padN R (pfx ++ [2 * L + 2, 4, i]))) W =
      (if 2 ^ W ≤ 2 * (csv xb W % 2 ^ W) then 2 ^ W - csv xb W % 2 ^ W else csv xb W % 2 ^ W)  :=
  @CommutativeRankNC.Approximation.UC.CS.csBin_val_proof P x self ctx R t pfx LE WE X L W hL hW hWL env xb hX
end CommutativeRankNC.Approximation.UC.CS
end


