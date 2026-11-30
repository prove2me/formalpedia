-- Prove2me | Definitions.hex_a3.hex_39.Def_CommutativeRankNC_Approximation_L3_CSd
-- name    : CommutativeRankNC_Approximation_L3_CSd
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:12:23.829063+00:00
-- url     : https://prove2.me/theorems/a33941b9-dcef-4faf-8586-8e6651aab6c4
-- title:
--   Carry-save to binary conversion (depth)
-- statement:
--   Depth bounds for the carry-save to binary converter `csBin`: binary bits have depth $D+2L+6$, the nonzero flag $D+3L+6$, and the magnitude bits $D+3L+10$, where $D$ bounds the input depths and $W\le 2^L$.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_50.hex_8d.Def_CommutativeRankNC_Approximation_L3_CSc
section
namespace CommutativeRankNC.Approximation.UC.CS
open Blk
theorem csBin_dep_proof (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (LE WE : E) (X : E → E → BRef) (L W : ℕ)
    (hL : ∀ σ, LE.eval N σ = L) (hW : ∀ σ, WE.eval N σ = W) (hWL : W ≤ 2 ^ L)
    (env : LeafEnv P N self ctx R t pfx (csBinDims LE WE) (csBinBody t LE WE X)) (D : ℕ)
    (hX : ∀ g i p, g < 5 → i < W → p < 2 →
      ROk P N self ctx R (padN R (pfx ++ [0, g, i])) (X (.c p) (.v (t + 2))) ∧
      refD P N self ctx R (padN R (pfx ++ [0, g, i])) (X (.c p) (.v (t + 2))) ≤ D) :
    (∀ i < W, dep P N self (padN R (pfx ++ [L + 1, 3, i])) ≤ D + 2 * L + 6) ∧
    (0 < W → dep P N self (padN R (pfx ++ [2 * L + 1, 3, W - 1])) ≤ D + 3 * L + 6) ∧
    (∀ i < W, dep P N self (padN R (pfx ++ [2 * L + 2, 4, i])) ≤ D + 3 * L + 10) := by
  have ht := env.len; subst ht
  have IN : ∀ r g i, r < 2 * L + 3 → g < 5 → i < W → InD N (csBinDims LE WE) [r, g, i] :=
    fun r g i h1 h2 h3 => (inD_bin hL hW r g i).2 ⟨h1, h2, h3⟩
  have rd0 := fun g i (hg : g < 5) => bin_rd0 (N := N) (R := R) (pfx := pfx) (X := X) hL hW g i hg
  have rdS := fun r g i (hg : g < 5) (h1 : 1 ≤ r) (h2 : r ≤ L) =>
    bin_rdS (N := N) (R := R) (pfx := pfx) (X := X) hL hW r g i hg h1 h2
  have rdSum := fun g i (hg : g < 5) => bin_rdSum (N := N) (R := R) (pfx := pfx) (X := X) hL hW g i hg
  have rdOr := fun r g i (hg : g < 5) (h1 : L + 2 ≤ r) (h2 : r ≤ 2 * L + 1) =>
    bin_rdOr (N := N) (R := R) (pfx := pfx) (X := X) hL hW r g i hg h1 h2
  have rdMag := fun g i (hg : g < 5) => bin_rdMag (N := N) (R := R) (pfx := pfx) (X := X) hL hW g i hg
  set d : ℕ → ℕ → ℕ → ℕ := fun r g i => dep P N self (padN R (pfx ++ [r, g, i])) with hd
  have R0 : ∀ i < W, d 0 1 i ≤ D + 1 ∧ d 0 3 i ≤ D + 3 := by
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
    have a := (hX 0 i 0 (by norm_num) hi (by norm_num)).2
    have b := (hX 0 i 1 (by norm_num) hi (by norm_num)).2
    have c := (hX 1 i 0 (by norm_num) hi (by norm_num)).2
    have e := (hX 1 i 1 (by norm_num) hi (by norm_num)).2
    have := g0.2; have := g1.2; have := g2.2; have := g3.2
    simp only [hd]
    omega
  have SC : ∀ j ≤ L, ∀ i < W, d j 1 i ≤ D + 3 + 2 * j ∧ d j 3 i ≤ D + 3 + j := by
    intro j
    induction j with
    | zero => intro _ i hi; have := R0 i hi; omega
    | succ j ih =>
      intro hj i hi
      have hjL : j < L := by omega
      by_cases hi2 : i < 2 ^ j
      · have c1 := gate_cpy env [j + 1, 1, i] (IN _ 1 i (by omega) (by norm_num) hi) _
          (by simpa [red, red_cpy, hi2] using rdS (j + 1) 1 i (by norm_num) (by omega) (by omega)) [j, 1, i]
          (by simp [E.eval, pad_get_add, pad_get_zero]) (IN j 1 i (by omega) (by norm_num) hi)
          (Or.inl (by omega))
        have c3 := gate_cpy env [j + 1, 3, i] (IN _ 3 i (by omega) (by norm_num) hi) _
          (by simpa [red, red_cpy, hi2] using rdS (j + 1) 3 i (by norm_num) (by omega) (by omega)) [j, 3, i]
          (by simp [E.eval, pad_get_add, pad_get_zero]) (IN j 3 i (by omega) (by norm_num) hi)
          (Or.inl (by omega))
        have := ih (by omega) i hi
        have := c1.2; have := c3.2
        simp only [hd] at *
        omega
      · have hi' : i - 2 ^ j < W := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi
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
        have := ih (by omega) i hi
        have := ih (by omega) (i - 2 ^ j) hi'
        have := a0.2; have := a1.2; have := a3.2
        simp only [hd] at *
        omega
  have ZZ : ∀ i < W, d (L + 1) 3 i ≤ D + 2 * L + 6 := by
    intro i hi
    by_cases hi0 : i < 1
    · have hi0' : i = 0 := by omega
      subst hi0'
      have c := gate_cpy env [L + 1, 3, 0] (IN _ 3 0 (by omega) (by norm_num) hi) _
        (by simpa [red, red_cpy] using rdSum 3 0 (by norm_num)) [0, 3, 0]
        (by simp [E.eval, pad_get_add, pad_get_zero]) (IN 0 3 0 (by omega) (by norm_num) hi)
        (Or.inl (by omega))
      have := R0 0 hi; have := c.2
      simp only [hd] at *
      omega
    · have s0 := gate_or env [L + 1, 0, i] (IN _ 0 i (by omega) (by norm_num) hi) _ _
        (by simpa [red, hi0] using rdSum 0 i (by norm_num)) [0, 3, i] [L, 1, i - 1]
        (by simp [E.eval, pad_get_add, pad_get_zero]) (by simp [E.eval, pad_get_add, pad_get_zero, hL])
        (IN 0 3 i (by omega) (by norm_num) hi) (IN L 1 _ (by omega) (by norm_num) (by omega))
        (Or.inl (by omega)) (Or.inl (by omega))
      have s1 := gate_and env [L + 1, 1, i] (IN _ 1 i (by omega) (by norm_num) hi) _ _
        (by simpa [red, hi0] using rdSum 1 i (by norm_num)) [0, 3, i] [L, 1, i - 1]
        (by simp [E.eval, pad_get_add, pad_get_zero]) (by simp [E.eval, pad_get_add, pad_get_zero, hL])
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
      have := R0 i hi; have := SC L le_rfl (i - 1) (by omega)
      have := s0.2; have := s1.2; have := s2.2; have := s3.2
      simp only [hd] at *
      omega
  have OR : ∀ j ≤ L, ∀ i < W, d (L + 1 + j) 3 i ≤ D + 2 * L + 6 + j := by
    intro j
    induction j with
    | zero => intro _ i hi; have := ZZ i hi; simpa using this
    | succ j ih =>
      intro hj i hi
      have hjL : j < L := by omega
      rw [show L + 1 + (j + 1) = L + 2 + j by omega]
      by_cases hi2 : i < 2 ^ j
      · have c := gate_cpy env [L + 2 + j, 3, i] (IN _ 3 i (by omega) (by norm_num) hi) _
          (by simpa [red, red_cpy, hi2] using rdOr (L + 2 + j) 3 i (by norm_num) (by omega) (by omega))
          [L + 1 + j, 3, i]
          (by simp [E.eval, pad_get_add, pad_get_zero] <;> omega) (IN _ 3 i (by omega) (by norm_num) hi)
          (Or.inl (by omega))
        have := ih (by omega) i hi; have := c.2
        simp only [hd] at *
        omega
      · have hi' : i - 2 ^ j < W := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hi
        have c := gate_or env [L + 2 + j, 3, i] (IN _ 3 i (by omega) (by norm_num) hi) _ _
          (by simpa [red, hi2] using rdOr (L + 2 + j) 3 i (by norm_num) (by omega) (by omega))
          [L + 1 + j, 3, i] [L + 1 + j, 3, i - 2 ^ j]
          (by simp [E.eval, pad_get_add, pad_get_zero] <;> omega)
          (by simp [E.eval, pad_get_add, pad_get_zero, pw2c, hL, hjL] <;> omega)
          (IN _ 3 i (by omega) (by norm_num) hi) (IN _ 3 _ (by omega) (by norm_num) hi')
          (Or.inl (by omega)) (Or.inl (by omega))
        have := ih (by omega) i hi; have := ih (by omega) _ hi'; have := c.2
        simp only [hd] at *
        omega
  have OO : ∀ i < W, d (2 * L + 1) 3 i ≤ D + 3 * L + 6 := by
    intro i hi
    have := OR L le_rfl i hi
    rw [show L + 1 + L = 2 * L + 1 by omega] at this
    omega
  refine ⟨ZZ, fun hW0 => OO (W - 1) (by omega), ?_⟩
  intro i hi
  by_cases hi0 : i < 1
  · have hi0' : i = 0 := by omega
    subst hi0'
    have c := gate_cpy env [2 * L + 2, 4, 0] (IN _ 4 0 (by omega) (by norm_num) hi) _
      (by simpa [red, red_cpy] using rdMag 4 0 (by norm_num)) [L + 1, 3, 0]
      (by simp [E.eval, pad_get_add, pad_get_zero, hL]) (IN _ 3 0 (by omega) (by norm_num) hi)
      (Or.inl (by omega))
    have := ZZ 0 hi; have := c.2
    simp only [hd] at *
    omega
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
    have := ZZ i hi; have := ZZ (W - 1) (by omega); have := OO (i - 1) (by omega)
    have := m0.2; have := m1.2; have := m2.2; have := m3.2; have := m4.2
    simp only [hd] at *
    omega
end CommutativeRankNC.Approximation.UC.CS
end
section
namespace CommutativeRankNC.Approximation.UC.CS
open Blk
theorem csBin_dep (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (LE WE : E) (X : E → E → BRef) (L W : ℕ)
    (hL : ∀ σ, LE.eval N σ = L) (hW : ∀ σ, WE.eval N σ = W) (hWL : W ≤ 2 ^ L)
    (env : LeafEnv P N self ctx R t pfx (csBinDims LE WE) (csBinBody t LE WE X)) (D : ℕ)
    (hX : ∀ g i p, g < 5 → i < W → p < 2 →
      ROk P N self ctx R (padN R (pfx ++ [0, g, i])) (X (.c p) (.v (t + 2))) ∧
      refD P N self ctx R (padN R (pfx ++ [0, g, i])) (X (.c p) (.v (t + 2))) ≤ D) :
    (∀ i < W, dep P N self (padN R (pfx ++ [L + 1, 3, i])) ≤ D + 2 * L + 6) ∧
    (0 < W → dep P N self (padN R (pfx ++ [2 * L + 1, 3, W - 1])) ≤ D + 3 * L + 6) ∧
    (∀ i < W, dep P N self (padN R (pfx ++ [2 * L + 2, 4, i])) ≤ D + 3 * L + 10)  :=
  @CommutativeRankNC.Approximation.UC.CS.csBin_dep_proof P N self ctx R t pfx LE WE X L W hL hW hWL env D hX
end CommutativeRankNC.Approximation.UC.CS
end


