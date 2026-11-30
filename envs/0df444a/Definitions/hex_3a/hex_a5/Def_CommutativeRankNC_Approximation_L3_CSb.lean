-- Prove2me | Definitions.hex_3a.hex_a5.Def_CommutativeRankNC_Approximation_L3_CSb
-- name    : CommutativeRankNC_Approximation_L3_CSb
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:03:59.267727+00:00
-- url     : https://prove2.me/theorems/3aa58445-cff0-5b7d-a5ef-2efa0d74a91c
-- title:
--   Carry-save arithmetic blocks (part 2): products, selection, signs, constants
-- statement:
--   Instances of the carry-save adder tree: sums of products `csDot` ($\sum_i [m_i]\,x_i y_i \bmod 2^W$), one-hot selection and multiplexing `csSel`, signed masked sums `csSgn`, negation `csNeg`, masking and constants, each with a value lemma (congruence modulo $2^W$) and a depth bound $O(\log)$ in the number of summands and the word length; plus polynomial size bounds for `BoundedBy`.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_ff.hex_1a.Def_CommutativeRankNC_Approximation_L3_CSa
section
namespace CommutativeRankNC.Approximation.UC.CS
open Blk
theorem csSumOut_inr_proof (N h W p b : ℕ) (hE WE : E) (hh : hE.eval N [] = h) (hW : WE.eval N [] = W)
    (hp : p < 2) (hb : b < W) :
    List.Forall₂ (· < ·) (csSumOut h p b) ((csSumDims hE WE).map (E.eval N [])) := by
  simp only [csSumOut, csSumDims, List.map_cons, List.map_nil, E.eval, hh, hW]
  have : 0 < 2 ^ h := by positivity
  simp only [List.forall₂_cons, List.Forall₂.nil, and_true]; omega
theorem csv_false (W : ℕ) : csv (fun _ _ => false) W = 0 := by simp [csv, bvN_false]
theorem csSel_val_proof (P : Prog) (x : List Bool) (self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (hE WE : E) (mk : E → E) (sel : E → BRef) (X : E → E → E → BRef) (h W : ℕ)
    (hh : ∀ σ, hE.eval x.length σ = h) (hW : ∀ σ, WE.eval x.length σ = W)
    (env : LeafEnv P x.length self ctx R t pfx (csSumDims hE WE) (csSumBody t hE (selS mk sel X)))
    (sb : ℕ → Bool) (xb : ℕ → ℕ → ℕ → Bool) (m : ℕ → Bool)
    (hm : ∀ s k p b, s < 2 → k < 2 ^ h → p < 2 → b < W →
      (0 < (mk (.v (t + 2))).eval x.length (lv0 R pfx s k p b) ↔ m k = true))
    (hsel : ∀ s k p b, s < 2 → k < 2 ^ h → p < 2 → b < W → m k = true →
      ROk P x.length self ctx R (lv0 R pfx s k p b) (sel (.v (t + 2))) ∧
      refV P x self ctx R (lv0 R pfx s k p b) (sel (.v (t + 2))) = sb k)
    (hX : ∀ s k p b, s < 2 → k < 2 ^ h → p < 2 → b < W → m k = true →
      ROk P x.length self ctx R (lv0 R pfx s k p b) (X (.v (t + 2)) (.c p) (.v (t + 4))) ∧
      refV P x self ctx R (lv0 R pfx s k p b) (X (.v (t + 2)) (.c p) (.v (t + 4))) = xb k p b) :
    (csv (fun p b => val P x self (padN R (pfx ++ csSumOut h p b))) W : ℤ) ≡
      ∑ k ∈ Finset.range (2 ^ h), (if m k && sb k then (csv (xb k) W : ℤ) else 0) [ZMOD 2 ^ W] := by
  refine csSum_val_proof P x self ctx R t pfx hE WE (selS mk sel X) h W hh hW env
    (fun k p b => m k && sb k && xb k p b) _ ?_ ?_
  · intro s k p b hs hk hp hb
    have hc := hm s k p b hs hk hp hb
    by_cases hmk : m k = true
    · have h0 := hc.2 hmk
      obtain ⟨o1, v1⟩ := hsel s k p b hs hk hp hb hmk
      obtain ⟨o2, v2⟩ := hX s k p b hs hk hp hb hmk
      refine ⟨?_, ?_⟩
      · simp only [selS, BOk, E.eval, h0, ↓reduceIte]; exact ⟨o1, o2⟩
      · simp only [selS, bv, E.eval, h0, ↓reduceIte, v1, v2, hmk]; simp
    · have h0 : ¬ 0 < (mk (.v (t + 2))).eval x.length (lv0 R pfx s k p b) := fun h => hmk (hc.1 h)
      refine ⟨?_, ?_⟩
      · simp only [selS, BOk, E.eval, h0, ↓reduceIte]
      · simp only [selS, bv, E.eval, h0, ↓reduceIte]; simp [hmk]
  · intro k _
    by_cases hc : (m k && sb k) = true
    · rw [if_pos hc]; simp only [hc, Bool.true_and]; rfl
    · rw [if_neg hc]; simp only [Bool.not_eq_true] at hc
      simp only [hc, Bool.false_and, csv_false, Nat.cast_zero]; rfl
theorem csNeg_val_proof (P : Prog) (x : List Bool) (self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (WE : E) (X : E → E → BRef) (W : ℕ) (hW : ∀ σ, WE.eval x.length σ = W)
    (env : LeafEnv P x.length self ctx R t pfx (csSumDims (.c 1) WE) (csSumBody t (.c 1) (negS X)))
    (xb : ℕ → ℕ → Bool)
    (hX : ∀ s p b, s < 2 → p < 2 → b < W →
      ROk P x.length self ctx R (lv0 R pfx s 0 p b) (X (.c p) (.v (t + 4))) ∧
      refV P x self ctx R (lv0 R pfx s 0 p b) (X (.c p) (.v (t + 4))) = xb p b) :
    (csv (fun p b => val P x self (padN R (pfx ++ csSumOut 1 p b))) W : ℤ) ≡
      -(csv xb W : ℤ) [ZMOD 2 ^ W] := by
  have ht := env.len; subst ht
  have := csSum_val_proof P x self ctx R pfx.length pfx (.c 1) WE (negS X) 1 W (fun _ => rfl) hW env
    (fun k p b => if k = 0 then !xb p b else (p == 0 && b == 1))
    (fun k => if k = 0 then -(csv xb W : ℤ) - 2 else 2) ?_ ?_
  · rw [show (2 : ℕ) ^ 1 = 2 by norm_num, Finset.sum_range_succ, Finset.sum_range_one] at this
    simpa using this
  · intro s k p b hs hk hp hb
    simp only [pow_one] at hk
    interval_cases k
    · obtain ⟨o, v⟩ := hX s p b hs hp hb
      simp only [lv0] at o v ⊢
      refine ⟨?_, ?_⟩
      · simp [negS, BOk, E.eval, pad_get_add, o]
      · simp [negS, bv, E.eval, pad_get_add, v]
    · refine ⟨?_, ?_⟩
      · simp [negS, BOk, bconst, E.eval, lv0, pad_get_add]
      · simp only [lv0]
        interval_cases p <;> rcases b with _ | _ | b <;> simp [negS, bv, bconst, E.eval, pad_get_add]
  · intro k hk
    simp only [pow_one] at hk
    interval_cases k
    · show (csv (fun p b => !xb p b) W : ℤ) ≡ -(csv xb W : ℤ) - 2 [ZMOD 2 ^ W]
      have h0 := bvN_not (xb 0) W
      have h1 := bvN_not (xb 1) W
      have e0 : (bvN (fun b => !xb 0 b) W : ℤ) = 2 ^ W - 1 - bvN (xb 0) W := by
        have := congrArg (fun n : ℕ => (n : ℤ)) h0; push_cast at this; linarith
      have e1 : (bvN (fun b => !xb 1 b) W : ℤ) = 2 ^ W - 1 - bvN (xb 1) W := by
        have := congrArg (fun n : ℕ => (n : ℤ)) h1; push_cast at this; linarith
      simp only [csv]
      push_cast
      rw [e0, e1, Int.modEq_iff_dvd]
      exact ⟨-2, by ring⟩
    · show (csv (fun p b => (p == 0 && b == 1)) W : ℤ) ≡ 2 [ZMOD 2 ^ W]
      have : csv (fun p b => (p == 0 && b == 1)) W = if 2 ≤ W then 2 else 0 := by
        simp only [csv]
        have hb1 : bvN (fun b => ((1 : ℕ) == 0 && b == 1)) W = 0 := by simp [bvN_false]
        have hb0 : bvN (fun b => ((0 : ℕ) == 0 && b == 1)) W = if 2 ≤ W then 2 else 0 := by
          split_ifs with h2
          · obtain ⟨d, rfl⟩ : ∃ d, W = 2 + d := ⟨W - 2, by omega⟩
            rw [bvN_add]
            have : bvN (fun c => ((0 : ℕ) == 0 && 2 + c == 1)) d = 0 := by
              unfold bvN; apply Finset.sum_eq_zero; intro c _; simp; omega
            rw [this]; simp [bvN, Finset.sum_range_succ]
          · unfold bvN; apply Finset.sum_eq_zero; intro c hc
            simp only [Finset.mem_range] at hc; simp; omega
        rw [hb0, hb1]; simp
      rw [this, Int.modEq_iff_dvd]
      split_ifs with h2
      · simp
      · interval_cases W <;> simp
theorem csMask_val_proof (P : Prog) (x : List Bool) (self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (WE mk : E) (X : E → E → BRef) (W : ℕ) (hW : ∀ σ, WE.eval x.length σ = W)
    (env : LeafEnv P x.length self ctx R t pfx (csDims WE) (csMaskBody t mk X))
    (xb : ℕ → ℕ → Bool) (m : Bool)
    (hm : ∀ p b, p < 2 → b < W → (0 < mk.eval x.length (padN R (pfx ++ [p, b])) ↔ m = true))
    (hX : ∀ p b, p < 2 → b < W → m = true →
      ROk P x.length self ctx R (padN R (pfx ++ [p, b])) (X (.v t) (.v (t + 1))) ∧
      refV P x self ctx R (padN R (pfx ++ [p, b])) (X (.v t) (.v (t + 1))) = xb p b) :
    ∀ p < 2, ∀ b < W, val P x self (padN R (pfx ++ [p, b])) = (m && xb p b) := by
  intro p hp b hb
  have hin : InD x.length (csDims WE) [p, b] := by simp [InD, csDims, E.eval, hW]; omega
  by_cases hmk : m = true
  · have h0 := (hm p b hp hb).2 hmk
    obtain ⟨o, v⟩ := hX p b hp hb hmk
    have := gate_ext env [p, b] hin _ rfl (by simp only [csMaskBody, BOk, E.eval, h0, ↓reduceIte, cpy]; exact ⟨o, o⟩)
    rw [this.1 x rfl]; simp only [csMaskBody, bv, cpy, E.eval, h0, ↓reduceIte, v, hmk]; simp
  · have h0 : ¬ 0 < mk.eval x.length (padN R (pfx ++ [p, b])) := fun h => hmk ((hm p b hp hb).1 h)
    have := gate_ext env [p, b] hin _ rfl (by simp only [csMaskBody, BOk, E.eval, h0, ↓reduceIte])
    rw [this.1 x rfl]; simp only [csMaskBody, bv, E.eval, h0, ↓reduceIte]; simp [hmk]
theorem csMask_dep_proof (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (WE mk : E) (X : E → E → BRef) (W : ℕ) (hW : ∀ σ, WE.eval N σ = W)
    (env : LeafEnv P N self ctx R t pfx (csDims WE) (csMaskBody t mk X)) (D : ℕ)
    (hX : ∀ p b, p < 2 → b < W → 0 < mk.eval N (padN R (pfx ++ [p, b])) →
      ROk P N self ctx R (padN R (pfx ++ [p, b])) (X (.v t) (.v (t + 1))) ∧
      refD P N self ctx R (padN R (pfx ++ [p, b])) (X (.v t) (.v (t + 1))) ≤ D) :
    ∀ p < 2, ∀ b < W, dep P N self (padN R (pfx ++ [p, b])) ≤ D + 1 := by
  intro p hp b hb
  have hin : InD N (csDims WE) [p, b] := by simp [InD, csDims, E.eval, hW]; omega
  by_cases h0 : 0 < mk.eval N (padN R (pfx ++ [p, b]))
  · obtain ⟨o, d⟩ := hX p b hp hb h0
    have := gate_ext env [p, b] hin _ rfl (by simp only [csMaskBody, BOk, E.eval, h0, ↓reduceIte, cpy]; exact ⟨o, o⟩)
    have h2 := this.2; simp only [csMaskBody, bd, cpy, E.eval, h0, ↓reduceIte] at h2; omega
  · have := gate_ext env [p, b] hin _ rfl (by simp only [csMaskBody, BOk, E.eval, h0, ↓reduceIte])
    have h2 := this.2; simp only [csMaskBody, bd, E.eval, h0, ↓reduceIte] at h2; omega
theorem csConst_val_proof (P : Prog) (x : List Bool) (self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (WE VE : E) (W V : ℕ) (hW : ∀ σ, WE.eval x.length σ = W)
    (env : LeafEnv P x.length self ctx R t pfx (csDims WE) (csConstBody t WE VE))
    (hV : ∀ p b, p < 2 → b < W → VE.eval x.length (padN R (pfx ++ [p, b])) = V) :
    (∀ p < 2, ∀ b < W, val P x self (padN R (pfx ++ [p, b])) = (p == 0 && V.testBit b)) ∧
    csv (fun p b => val P x self (padN R (pfx ++ [p, b]))) W = V % 2 ^ W := by
  have ht := env.len; subst ht
  have key : ∀ p < 2, ∀ b < W, val P x self (padN R (pfx ++ [p, b])) = (p == 0 && V.testBit b) := by
    intro p hp b hb
    have hin : InD x.length (csDims WE) [p, b] := by simp [InD, csDims, E.eval, hW]; omega
    have := gate_ext env [p, b] hin _ rfl
      (by simp only [csConstBody, BOk, bconst]; split_ifs <;> trivial)
    rw [this.1 x rfl, Nat.testBit_eq_decide_div_mod_eq]
    have := Nat.mod_lt (V / 2 ^ b) (show 2 > 0 by norm_num)
    interval_cases p
    · simp [csConstBody, bv, bconst, E.eval, pw2c, pad_get_add, pad_get_zero, hW, hV 0 b (by norm_num) hb, hb]
      omega
    · simp [csConstBody, bv, bconst, E.eval, pw2c, pad_get_add, pad_get_zero, hW]
  refine ⟨key, ?_⟩
  simp only [csv]
  rw [bvN_congr (fun b => val P x self (padN R (pfx ++ [0, b]))) (fun b => decide (V / 2 ^ b % 2 = 1)) W
      (fun b hb => by rw [key 0 (by norm_num) b hb, Nat.testBit_eq_decide_div_mod_eq]; simp),
    bvN_congr (fun b => val P x self (padN R (pfx ++ [1, b]))) (fun _ => false) W
      (fun b hb => by rw [key 1 (by norm_num) b hb]; simp),
    bvN_divmod, bvN_false, add_zero]
theorem csConst_dep_proof (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (WE VE : E) (W : ℕ) (hW : ∀ σ, WE.eval N σ = W)
    (env : LeafEnv P N self ctx R t pfx (csDims WE) (csConstBody t WE VE)) :
    ∀ p < 2, ∀ b < W, dep P N self (padN R (pfx ++ [p, b])) = 0 := by
  intro p hp b hb
  have hin : InD N (csDims WE) [p, b] := by simp [InD, csDims, E.eval, hW]; omega
  have := gate_ext env [p, b] hin _ rfl
    (by simp only [csConstBody, BOk, bconst]; split_ifs <;> trivial)
  have h2 := this.2
  simp only [csConstBody, bd, bconst] at h2
  split_ifs at h2 <;> omega
end CommutativeRankNC.Approximation.UC.CS
end
section
namespace CommutativeRankNC.Approximation.UC.CS
open Blk
theorem csSumOut_inr (N h W p b : ℕ) (hE WE : E) (hh : hE.eval N [] = h) (hW : WE.eval N [] = W)
    (hp : p < 2) (hb : b < W) :
    List.Forall₂ (· < ·) (csSumOut h p b) ((csSumDims hE WE).map (E.eval N []))  :=
  @CommutativeRankNC.Approximation.UC.CS.csSumOut_inr_proof N h W p b hE WE hh hW hp hb
theorem csSel_val (P : Prog) (x : List Bool) (self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (hE WE : E) (mk : E → E) (sel : E → BRef) (X : E → E → E → BRef) (h W : ℕ)
    (hh : ∀ σ, hE.eval x.length σ = h) (hW : ∀ σ, WE.eval x.length σ = W)
    (env : LeafEnv P x.length self ctx R t pfx (csSumDims hE WE) (csSumBody t hE (selS mk sel X)))
    (sb : ℕ → Bool) (xb : ℕ → ℕ → ℕ → Bool) (m : ℕ → Bool)
    (hm : ∀ s k p b, s < 2 → k < 2 ^ h → p < 2 → b < W →
      (0 < (mk (.v (t + 2))).eval x.length (lv0 R pfx s k p b) ↔ m k = true))
    (hsel : ∀ s k p b, s < 2 → k < 2 ^ h → p < 2 → b < W → m k = true →
      ROk P x.length self ctx R (lv0 R pfx s k p b) (sel (.v (t + 2))) ∧
      refV P x self ctx R (lv0 R pfx s k p b) (sel (.v (t + 2))) = sb k)
    (hX : ∀ s k p b, s < 2 → k < 2 ^ h → p < 2 → b < W → m k = true →
      ROk P x.length self ctx R (lv0 R pfx s k p b) (X (.v (t + 2)) (.c p) (.v (t + 4))) ∧
      refV P x self ctx R (lv0 R pfx s k p b) (X (.v (t + 2)) (.c p) (.v (t + 4))) = xb k p b) :
    (csv (fun p b => val P x self (padN R (pfx ++ csSumOut h p b))) W : ℤ) ≡
      ∑ k ∈ Finset.range (2 ^ h), (if m k && sb k then (csv (xb k) W : ℤ) else 0) [ZMOD 2 ^ W]  :=
  @CommutativeRankNC.Approximation.UC.CS.csSel_val_proof P x self ctx R t pfx hE WE mk sel X h W hh hW env sb xb m hm hsel hX
theorem csNeg_val (P : Prog) (x : List Bool) (self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (WE : E) (X : E → E → BRef) (W : ℕ) (hW : ∀ σ, WE.eval x.length σ = W)
    (env : LeafEnv P x.length self ctx R t pfx (csSumDims (.c 1) WE) (csSumBody t (.c 1) (negS X)))
    (xb : ℕ → ℕ → Bool)
    (hX : ∀ s p b, s < 2 → p < 2 → b < W →
      ROk P x.length self ctx R (lv0 R pfx s 0 p b) (X (.c p) (.v (t + 4))) ∧
      refV P x self ctx R (lv0 R pfx s 0 p b) (X (.c p) (.v (t + 4))) = xb p b) :
    (csv (fun p b => val P x self (padN R (pfx ++ csSumOut 1 p b))) W : ℤ) ≡
      -(csv xb W : ℤ) [ZMOD 2 ^ W]  :=
  @CommutativeRankNC.Approximation.UC.CS.csNeg_val_proof P x self ctx R t pfx WE X W hW env xb hX
theorem csMask_val (P : Prog) (x : List Bool) (self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (WE mk : E) (X : E → E → BRef) (W : ℕ) (hW : ∀ σ, WE.eval x.length σ = W)
    (env : LeafEnv P x.length self ctx R t pfx (csDims WE) (csMaskBody t mk X))
    (xb : ℕ → ℕ → Bool) (m : Bool)
    (hm : ∀ p b, p < 2 → b < W → (0 < mk.eval x.length (padN R (pfx ++ [p, b])) ↔ m = true))
    (hX : ∀ p b, p < 2 → b < W → m = true →
      ROk P x.length self ctx R (padN R (pfx ++ [p, b])) (X (.v t) (.v (t + 1))) ∧
      refV P x self ctx R (padN R (pfx ++ [p, b])) (X (.v t) (.v (t + 1))) = xb p b) :
    ∀ p < 2, ∀ b < W, val P x self (padN R (pfx ++ [p, b])) = (m && xb p b)  :=
  @CommutativeRankNC.Approximation.UC.CS.csMask_val_proof P x self ctx R t pfx WE mk X W hW env xb m hm hX
theorem csMask_dep (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (WE mk : E) (X : E → E → BRef) (W : ℕ) (hW : ∀ σ, WE.eval N σ = W)
    (env : LeafEnv P N self ctx R t pfx (csDims WE) (csMaskBody t mk X)) (D : ℕ)
    (hX : ∀ p b, p < 2 → b < W → 0 < mk.eval N (padN R (pfx ++ [p, b])) →
      ROk P N self ctx R (padN R (pfx ++ [p, b])) (X (.v t) (.v (t + 1))) ∧
      refD P N self ctx R (padN R (pfx ++ [p, b])) (X (.v t) (.v (t + 1))) ≤ D) :
    ∀ p < 2, ∀ b < W, dep P N self (padN R (pfx ++ [p, b])) ≤ D + 1  :=
  @CommutativeRankNC.Approximation.UC.CS.csMask_dep_proof P N self ctx R t pfx WE mk X W hW env D hX
theorem csConst_val (P : Prog) (x : List Bool) (self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (WE VE : E) (W V : ℕ) (hW : ∀ σ, WE.eval x.length σ = W)
    (env : LeafEnv P x.length self ctx R t pfx (csDims WE) (csConstBody t WE VE))
    (hV : ∀ p b, p < 2 → b < W → VE.eval x.length (padN R (pfx ++ [p, b])) = V) :
    (∀ p < 2, ∀ b < W, val P x self (padN R (pfx ++ [p, b])) = (p == 0 && V.testBit b)) ∧
    csv (fun p b => val P x self (padN R (pfx ++ [p, b]))) W = V % 2 ^ W  :=
  @CommutativeRankNC.Approximation.UC.CS.csConst_val_proof P x self ctx R t pfx WE VE W V hW env hV
theorem csConst_dep (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (WE VE : E) (W : ℕ) (hW : ∀ σ, WE.eval N σ = W)
    (env : LeafEnv P N self ctx R t pfx (csDims WE) (csConstBody t WE VE)) :
    ∀ p < 2, ∀ b < W, dep P N self (padN R (pfx ++ [p, b])) = 0  :=
  @CommutativeRankNC.Approximation.UC.CS.csConst_dep_proof P N self ctx R t pfx WE VE W hW env
end CommutativeRankNC.Approximation.UC.CS
end
section
namespace CommutativeRankNC.Approximation.UC.CS
open Blk
theorem csv_not (f : ℕ → ℕ → Bool) (W : ℕ) :
    (csv (fun p b => !f p b) W : ℤ) ≡ -(csv f W : ℤ) - 2 [ZMOD 2 ^ W] := by
  have h0 := bvN_not (f 0) W
  have h1 := bvN_not (f 1) W
  have e0 : (bvN (fun b => !f 0 b) W : ℤ) = 2 ^ W - 1 - bvN (f 0) W := by
    have := congrArg (fun n : ℕ => (n : ℤ)) h0; push_cast at this; linarith
  have e1 : (bvN (fun b => !f 1 b) W : ℤ) = 2 ^ W - 1 - bvN (f 1) W := by
    have := congrArg (fun n : ℕ => (n : ℤ)) h1; push_cast at this; linarith
  simp only [csv]
  push_cast
  rw [e0, e1, Int.modEq_iff_dvd]
  exact ⟨-2, by ring⟩
theorem bok_bconst (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R : ℕ) (σ : List ℕ) (e : E) :
    BOk P N self ctx R σ (bconst e) := by
  unfold bconst BOk
  split
  · exact trivial
  · exact trivial
theorem csSel_dep_proof (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (hE WE : E) (mk : E → E) (sel : E → BRef) (X : E → E → E → BRef) (h W : ℕ)
    (hh : ∀ σ, hE.eval N σ = h) (hW : ∀ σ, WE.eval N σ = W)
    (env : LeafEnv P N self ctx R t pfx (csSumDims hE WE) (csSumBody t hE (selS mk sel X))) (D : ℕ)
    (hsel : ∀ s k p b, s < 2 → k < 2 ^ h → p < 2 → b < W →
      0 < (mk (.v (t + 2))).eval N (lv0 R pfx s k p b) →
      ROk P N self ctx R (lv0 R pfx s k p b) (sel (.v (t + 2))) ∧
      refD P N self ctx R (lv0 R pfx s k p b) (sel (.v (t + 2))) ≤ D)
    (hX : ∀ s k p b, s < 2 → k < 2 ^ h → p < 2 → b < W →
      0 < (mk (.v (t + 2))).eval N (lv0 R pfx s k p b) →
      ROk P N self ctx R (lv0 R pfx s k p b) (X (.v (t + 2)) (.c p) (.v (t + 4))) ∧
      refD P N self ctx R (lv0 R pfx s k p b) (X (.v (t + 2)) (.c p) (.v (t + 4))) ≤ D) :
    ∀ p < 2, ∀ b < W, dep P N self (padN R (pfx ++ csSumOut h p b)) ≤ D + 1 + 12 * h := by
  refine csSum_dep_proof P N self ctx R t pfx hE WE (selS mk sel X) h W hh hW env (D + 1) ?_
  intro s k p b hs hk hp hb
  by_cases h0 : 0 < (mk (.v (t + 2))).eval N (lv0 R pfx s k p b)
  · obtain ⟨o1, d1⟩ := hsel s k p b hs hk hp hb h0
    obtain ⟨o2, d2⟩ := hX s k p b hs hk hp hb h0
    simp only [selS, BOk, bd, E.eval, h0, ↓reduceIte]
    exact ⟨⟨o1, o2⟩, by omega⟩
  · simp only [selS, BOk, bd, E.eval, h0, ↓reduceIte]
    exact ⟨trivial, by omega⟩
theorem csNeg_dep_proof (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (WE : E) (X : E → E → BRef) (W : ℕ) (hW : ∀ σ, WE.eval N σ = W)
    (env : LeafEnv P N self ctx R t pfx (csSumDims (.c 1) WE) (csSumBody t (.c 1) (negS X)))
    (D : ℕ)
    (hX : ∀ s p b, s < 2 → p < 2 → b < W →
      ROk P N self ctx R (lv0 R pfx s 0 p b) (X (.c p) (.v (t + 4))) ∧
      refD P N self ctx R (lv0 R pfx s 0 p b) (X (.c p) (.v (t + 4))) ≤ D) :
    ∀ p < 2, ∀ b < W, dep P N self (padN R (pfx ++ csSumOut 1 p b)) ≤ D + 13 := by
  have ht := env.len; subst ht
  have := csSum_dep_proof P N self ctx R pfx.length pfx (.c 1) WE (negS X) 1 W (fun _ => rfl) hW env
    (D + 1) ?_
  · intro p hp b hb; have := this p hp b hb; omega
  intro s k p b hs hk hp hb
  simp only [pow_one] at hk
  interval_cases k
  · obtain ⟨o, d⟩ := hX s p b hs hp hb
    simp only [lv0] at o d ⊢
    refine ⟨?_, ?_⟩
    · simp [negS, BOk, E.eval, pad_get_add, o]
    · simp [negS, bd, E.eval, pad_get_add]; omega
  · simp only [lv0]
    refine ⟨?_, ?_⟩
    · simp [negS, BOk, bconst, E.eval, pad_get_add]
    · simp [negS, bd, bconst, E.eval, pad_get_add]
theorem csSgn_val_proof (P : Prog) (x : List Bool) (self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (hE WE : E) (mk ng : E → E) (cE : E) (X : E → E → E → BRef) (h W C : ℕ)
    (hh : ∀ σ, hE.eval x.length σ = h) (hW : ∀ σ, WE.eval x.length σ = W)
    (env : LeafEnv P x.length self ctx R t pfx (csSumDims hE WE)
      (csSumBody t hE (sgnS hE WE mk ng cE X)))
    (xb : ℕ → ℕ → ℕ → Bool) (m neg : ℕ → Bool)
    (hm : ∀ s k p b, s < 2 → k < 2 ^ h - 1 → p < 2 → b < W →
      (0 < (mk (.v (t + 2))).eval x.length (lv0 R pfx s k p b) ↔ m k = true))
    (hng : ∀ s k p b, s < 2 → k < 2 ^ h - 1 → p < 2 → b < W → m k = true →
      (0 < (ng (.v (t + 2))).eval x.length (lv0 R pfx s k p b) ↔ neg k = true))
    (hC : ∀ s b, s < 2 → b < W → cE.eval x.length (lv0 R pfx s (2 ^ h - 1) 0 b) = C)
    (hCv : (C : ℤ) ≡ 2 * ((Finset.range (2 ^ h - 1)).filter (fun i => m i && neg i)).card
      [ZMOD 2 ^ W])
    (hX : ∀ s k p b, s < 2 → k < 2 ^ h - 1 → p < 2 → b < W → m k = true →
      ROk P x.length self ctx R (lv0 R pfx s k p b) (X (.v (t + 2)) (.c p) (.v (t + 4))) ∧
      refV P x self ctx R (lv0 R pfx s k p b) (X (.v (t + 2)) (.c p) (.v (t + 4))) = xb k p b) :
    (csv (fun p b => val P x self (padN R (pfx ++ csSumOut h p b))) W : ℤ) ≡
      ∑ k ∈ Finset.range (2 ^ h - 1),
        (if m k then (if neg k then -(csv (xb k) W : ℤ) else (csv (xb k) W : ℤ)) else 0)
        [ZMOD 2 ^ W] := by
  have ht := env.len; subst ht
  have hpos : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have main := csSum_val_proof P x self ctx R pfx.length pfx hE WE (sgnS hE WE mk ng cE X) h W hh hW env
    (fun k p b => if k < 2 ^ h - 1 then (if m k then (if neg k then !xb k p b else xb k p b) else false)
      else (p == 0 && decide (C / 2 ^ b % 2 = 1)))
    (fun k => if k < 2 ^ h - 1 then
      (if m k then (if neg k then -(csv (xb k) W : ℤ) - 2 else (csv (xb k) W : ℤ)) else 0) else (C : ℤ))
    ?_ ?_
  · obtain ⟨n, hn⟩ : ∃ n, 2 ^ h = n + 1 := ⟨2 ^ h - 1, by omega⟩
    rw [hn, Nat.add_sub_cancel] at hCv ⊢
    rw [hn, Finset.sum_range_succ] at main
    simp only [Nat.add_sub_cancel, lt_self_iff_false, if_false] at main
    refine main.trans ?_
    have e1 : ∑ k ∈ Finset.range n, (if k < n then
        (if m k then (if neg k then -(csv (xb k) W : ℤ) - 2 else (csv (xb k) W : ℤ)) else 0)
          else (C : ℤ)) =
        ∑ k ∈ Finset.range n,
          (if m k then (if neg k then -(csv (xb k) W : ℤ) else (csv (xb k) W : ℤ)) else 0) -
        ∑ k ∈ Finset.range n, (if (m k && neg k) = true then (2 : ℤ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro k hk
      rw [if_pos (Finset.mem_range.1 hk)]
      cases m k <;> cases neg k <;> simp <;> ring
    have e2 : ∑ k ∈ Finset.range n, (if (m k && neg k) = true then (2 : ℤ) else 0) =
        2 * ((Finset.range n).filter (fun i => m i && neg i)).card := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [e1, e2]
    have := Int.ModEq.add_left (∑ k ∈ Finset.range n,
      (if m k then (if neg k then -(csv (xb k) W : ℤ) else (csv (xb k) W : ℤ)) else 0) -
        2 * (((Finset.range n).filter (fun i => m i && neg i)).card : ℤ)) hCv
    refine this.trans ?_
    apply Int.modEq_iff_dvd.2; ring_nf; simp
  · intro s k p b hs hk hp hb
    simp only [lv0]
    by_cases hk1 : k < 2 ^ h - 1
    · by_cases hmk : m k = true
      · have h0 := (hm s k p b hs hk1 hp hb).2 hmk
        obtain ⟨o, v⟩ := hX s k p b hs hk1 hp hb hmk
        simp only [lv0] at h0 o v
        by_cases hnk : neg k = true
        · have h1 := (hng s k p b hs hk1 hp hb hmk).2 hnk
          simp only [lv0] at h1
          refine ⟨?_, ?_⟩
          · simp [sgnS, BOk, E.eval, pad_get_add, hh, hk1, h0, h1, o]
          · simp [sgnS, bv, E.eval, pad_get_add, hh, hk1, h0, h1, v, hmk, hnk]
        · have h1 : ¬ 0 < (ng (.v (pfx.length + 2))).eval x.length (padN R (pfx ++ [0, s, k, 8 + p, b])) :=
            fun hh' => hnk ((hng s k p b hs hk1 hp hb hmk).1 hh')
          refine ⟨?_, ?_⟩
          · simp [sgnS, BOk, cpy, E.eval, pad_get_add, hh, hk1, h0, h1, o]
          · simp [sgnS, bv, cpy, E.eval, pad_get_add, hh, hk1, h0, h1, v, hmk, hnk]
      · have h0 : ¬ 0 < (mk (.v (pfx.length + 2))).eval x.length (padN R (pfx ++ [0, s, k, 8 + p, b])) :=
          fun hh' => hmk ((hm s k p b hs hk1 hp hb).1 hh')
        refine ⟨?_, ?_⟩
        · simp [sgnS, BOk, E.eval, pad_get_add, hh, hk1, h0]
        · simp [sgnS, bv, E.eval, pad_get_add, hh, hk1, h0, hmk]
    · have hk2 : k = 2 ^ h - 1 := by omega
      subst hk2
      refine ⟨?_, ?_⟩
      · simp [sgnS, BOk, E.eval, pad_get_add, hh]
        intro _; exact bok_bconst _ _ _ _ _ _ _
      · interval_cases p
        · have hc := hC s b hs hb
          simp only [lv0] at hc
          have := Nat.mod_lt (C / 2 ^ b) (show 2 > 0 by norm_num)
          simp [sgnS, bv, bconst, E.eval, pw2c, pad_get_add, hh, hW, hc, hb]
          omega
        · simp [sgnS, bv, bconst, E.eval, pad_get_add, hh]
  · intro k hk
    by_cases hk1 : k < 2 ^ h - 1
    · simp only [hk1, if_true]
      by_cases hmk : m k = true
      · by_cases hnk : neg k = true
        · simp only [hmk, hnk, if_true]; exact csv_not (xb k) W
        · simp only [hmk, hnk, if_true, if_false, Bool.false_eq_true]; rfl
      · have hmk' : m k = false := by simpa using hmk
        simp only [hmk', Bool.false_eq_true, if_false]
        rw [csv_false]; simp
    · simp only [hk1, if_false]
      have : csv (fun p b => (p == 0 && decide (C / 2 ^ b % 2 = 1))) W = C % 2 ^ W := by
        simp only [csv]
        rw [bvN_congr (fun b => ((0 : ℕ) == 0 && decide (C / 2 ^ b % 2 = 1)))
            (fun b => decide (C / 2 ^ b % 2 = 1)) W (fun b _ => by simp),
          bvN_congr (fun b => ((1 : ℕ) == 0 && decide (C / 2 ^ b % 2 = 1))) (fun _ => false) W
            (fun b _ => by simp), bvN_divmod, bvN_false, add_zero]
      rw [this]; push_cast; exact Int.mod_modEq _ _
end CommutativeRankNC.Approximation.UC.CS
end
section
namespace CommutativeRankNC.Approximation.UC.CS
open Blk
theorem csSel_dep (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (hE WE : E) (mk : E → E) (sel : E → BRef) (X : E → E → E → BRef) (h W : ℕ)
    (hh : ∀ σ, hE.eval N σ = h) (hW : ∀ σ, WE.eval N σ = W)
    (env : LeafEnv P N self ctx R t pfx (csSumDims hE WE) (csSumBody t hE (selS mk sel X))) (D : ℕ)
    (hsel : ∀ s k p b, s < 2 → k < 2 ^ h → p < 2 → b < W →
      0 < (mk (.v (t + 2))).eval N (lv0 R pfx s k p b) →
      ROk P N self ctx R (lv0 R pfx s k p b) (sel (.v (t + 2))) ∧
      refD P N self ctx R (lv0 R pfx s k p b) (sel (.v (t + 2))) ≤ D)
    (hX : ∀ s k p b, s < 2 → k < 2 ^ h → p < 2 → b < W →
      0 < (mk (.v (t + 2))).eval N (lv0 R pfx s k p b) →
      ROk P N self ctx R (lv0 R pfx s k p b) (X (.v (t + 2)) (.c p) (.v (t + 4))) ∧
      refD P N self ctx R (lv0 R pfx s k p b) (X (.v (t + 2)) (.c p) (.v (t + 4))) ≤ D) :
    ∀ p < 2, ∀ b < W, dep P N self (padN R (pfx ++ csSumOut h p b)) ≤ D + 1 + 12 * h  :=
  @CommutativeRankNC.Approximation.UC.CS.csSel_dep_proof P N self ctx R t pfx hE WE mk sel X h W hh hW env D hsel hX
theorem csSgn_val (P : Prog) (x : List Bool) (self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (hE WE : E) (mk ng : E → E) (cE : E) (X : E → E → E → BRef) (h W C : ℕ)
    (hh : ∀ σ, hE.eval x.length σ = h) (hW : ∀ σ, WE.eval x.length σ = W)
    (env : LeafEnv P x.length self ctx R t pfx (csSumDims hE WE)
      (csSumBody t hE (sgnS hE WE mk ng cE X)))
    (xb : ℕ → ℕ → ℕ → Bool) (m neg : ℕ → Bool)
    (hm : ∀ s k p b, s < 2 → k < 2 ^ h - 1 → p < 2 → b < W →
      (0 < (mk (.v (t + 2))).eval x.length (lv0 R pfx s k p b) ↔ m k = true))
    (hng : ∀ s k p b, s < 2 → k < 2 ^ h - 1 → p < 2 → b < W → m k = true →
      (0 < (ng (.v (t + 2))).eval x.length (lv0 R pfx s k p b) ↔ neg k = true))
    (hC : ∀ s b, s < 2 → b < W → cE.eval x.length (lv0 R pfx s (2 ^ h - 1) 0 b) = C)
    (hCv : (C : ℤ) ≡ 2 * ((Finset.range (2 ^ h - 1)).filter (fun i => m i && neg i)).card
      [ZMOD 2 ^ W])
    (hX : ∀ s k p b, s < 2 → k < 2 ^ h - 1 → p < 2 → b < W → m k = true →
      ROk P x.length self ctx R (lv0 R pfx s k p b) (X (.v (t + 2)) (.c p) (.v (t + 4))) ∧
      refV P x self ctx R (lv0 R pfx s k p b) (X (.v (t + 2)) (.c p) (.v (t + 4))) = xb k p b) :
    (csv (fun p b => val P x self (padN R (pfx ++ csSumOut h p b))) W : ℤ) ≡
      ∑ k ∈ Finset.range (2 ^ h - 1),
        (if m k then (if neg k then -(csv (xb k) W : ℤ) else (csv (xb k) W : ℤ)) else 0)
        [ZMOD 2 ^ W]  :=
  @CommutativeRankNC.Approximation.UC.CS.csSgn_val_proof P x self ctx R t pfx hE WE mk ng cE X h W C hh hW env xb m neg hm hng hC hCv hX
theorem csNeg_dep (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (WE : E) (X : E → E → BRef) (W : ℕ) (hW : ∀ σ, WE.eval N σ = W)
    (env : LeafEnv P N self ctx R t pfx (csSumDims (.c 1) WE) (csSumBody t (.c 1) (negS X)))
    (D : ℕ)
    (hX : ∀ s p b, s < 2 → p < 2 → b < W →
      ROk P N self ctx R (lv0 R pfx s 0 p b) (X (.c p) (.v (t + 4))) ∧
      refD P N self ctx R (lv0 R pfx s 0 p b) (X (.c p) (.v (t + 4))) ≤ D) :
    ∀ p < 2, ∀ b < W, dep P N self (padN R (pfx ++ csSumOut 1 p b)) ≤ D + 13  :=
  @CommutativeRankNC.Approximation.UC.CS.csNeg_dep_proof P N self ctx R t pfx WE X W hW env D hX
end CommutativeRankNC.Approximation.UC.CS
end
section
namespace CommutativeRankNC.Approximation.UC.CS
open Blk
theorem bd_bconst (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R : ℕ) (σ : List ℕ) (e : E) :
    bd P N self ctx R σ (bconst e) = 0 := by
  unfold bconst bd
  split
  · rfl
  · rfl
theorem csSgn_dep_proof (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (hE WE : E) (mk ng : E → E) (cE : E) (X : E → E → E → BRef) (h W : ℕ)
    (hh : ∀ σ, hE.eval N σ = h) (hW : ∀ σ, WE.eval N σ = W)
    (env : LeafEnv P N self ctx R t pfx (csSumDims hE WE)
      (csSumBody t hE (sgnS hE WE mk ng cE X))) (D : ℕ)
    (hX : ∀ s k p b, s < 2 → k < 2 ^ h - 1 → p < 2 → b < W →
      0 < (mk (.v (t + 2))).eval N (lv0 R pfx s k p b) →
      ROk P N self ctx R (lv0 R pfx s k p b) (X (.v (t + 2)) (.c p) (.v (t + 4))) ∧
      refD P N self ctx R (lv0 R pfx s k p b) (X (.v (t + 2)) (.c p) (.v (t + 4))) ≤ D) :
    ∀ p < 2, ∀ b < W, dep P N self (padN R (pfx ++ csSumOut h p b)) ≤ D + 1 + 12 * h := by
  have ht := env.len; subst ht
  refine csSum_dep_proof P N self ctx R pfx.length pfx hE WE (sgnS hE WE mk ng cE X) h W hh hW env
    (D + 1) ?_
  intro s k p b hs hk hp hb
  simp only [lv0] at hX ⊢
  by_cases hk1 : k < 2 ^ h - 1
  · by_cases h0 : 0 < (mk (.v (pfx.length + 2))).eval N (padN R (pfx ++ [0, s, k, 8 + p, b]))
    · obtain ⟨o, d⟩ := hX s k p b hs hk1 hp hb h0
      by_cases h1 : 0 < (ng (.v (pfx.length + 2))).eval N (padN R (pfx ++ [0, s, k, 8 + p, b]))
      · simp [sgnS, BOk, bd, E.eval, pad_get_add, hh, hk1, h0, h1, o]; omega
      · simp [sgnS, BOk, bd, cpy, E.eval, pad_get_add, hh, hk1, h0, h1, o]; omega
    · simp [sgnS, BOk, bd, E.eval, pad_get_add, hh, hk1, h0]
  · simp [sgnS, BOk, bd, E.eval, pad_get_add, hh, hk1, bok_bconst, bd_bconst]
theorem csDot_dep_proof (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (hK LW WE : E) (mk : E → E) (X Y : E → E → E → BRef) (hk L W : ℕ)
    (hhk : ∀ σ, hK.eval N σ = hk) (hL : ∀ σ, LW.eval N σ = L)
    (hW : ∀ σ, WE.eval N σ = W)
    (env : LeafEnv P N self ctx R t pfx (csSumDims (dotH hK LW) WE)
      (csSumBody t (dotH hK LW) (dotS LW mk X Y))) (D : ℕ)
    (hX : ∀ s k p b, s < 2 → k < 2 ^ (hk + 1 + L) → p < 2 → b < W →
      (0 < (mk (dotI LW (.v (t + 2)))).eval N (lv0 R pfx s k p b)) → k % 2 ^ L ≤ b →
      ROk P N self ctx R (lv0 R pfx s k p b)
          (X (dotI LW (.v (t + 2))) (.c p) (dotJ LW (.v (t + 2)))) ∧
      refD P N self ctx R (lv0 R pfx s k p b)
          (X (dotI LW (.v (t + 2))) (.c p) (dotJ LW (.v (t + 2)))) ≤ D)
    (hY : ∀ s k p b, s < 2 → k < 2 ^ (hk + 1 + L) → p < 2 → b < W →
      (0 < (mk (dotI LW (.v (t + 2)))).eval N (lv0 R pfx s k p b)) → k % 2 ^ L ≤ b →
      ROk P N self ctx R (lv0 R pfx s k p b)
          (Y (dotI LW (.v (t + 2))) (dotQ LW (.v (t + 2))) (.sub (.v (t + 4)) (dotJ LW (.v (t + 2))))) ∧
      refD P N self ctx R (lv0 R pfx s k p b)
          (Y (dotI LW (.v (t + 2))) (dotQ LW (.v (t + 2))) (.sub (.v (t + 4)) (dotJ LW (.v (t + 2))))) ≤ D) :
    ∀ p < 2, ∀ b < W,
      dep P N self (padN R (pfx ++ csSumOut (hk + 1 + L) p b)) ≤ D + 1 + 12 * (hk + 1 + L) := by
  have ht := env.len; subst ht
  have hh : ∀ σ, (dotH hK LW).eval N σ = hk + 1 + L := by
    intro σ; simp only [dotH, E.eval, hhk, hL]; omega
  refine csSum_dep_proof P N self ctx R pfx.length pfx (dotH hK LW) WE (dotS LW mk X Y) _ W hh hW env
    (D + 1) ?_
  intro s k p b hs hk' hp hb
  simp only [lv0] at hX hY ⊢
  by_cases h0 : 0 < (mk (dotI LW (.v (pfx.length + 2)))).eval N (padN R (pfx ++ [0, s, k, 8 + p, b]))
  · by_cases hj : b < k % 2 ^ L
    · simp [dotS, BOk, bd, dotJ, E.eval, pad_get_add, hL, h0, hj]
    · obtain ⟨o1, d1⟩ := hX s k p b hs hk' hp hb h0 (by omega)
      obtain ⟨o2, d2⟩ := hY s k p b hs hk' hp hb h0 (by omega)
      have hj' : ¬ ((E.v (pfx.length + 4)).eval N (padN R (pfx ++ [0, s, k, 8 + p, b])) <
          (dotJ LW (E.v (pfx.length + 2))).eval N (padN R (pfx ++ [0, s, k, 8 + p, b]))) := by
        simp [dotJ, E.eval, pad_get_add, hL]; omega
      have h0' : (E.c 0).eval N (padN R (pfx ++ [0, s, k, 8 + p, b])) <
          (mk (dotI LW (.v (pfx.length + 2)))).eval N (padN R (pfx ++ [0, s, k, 8 + p, b])) := h0
      simp only [dotS, BOk, bd, h0', hj', ↓reduceIte]
      exact ⟨⟨o1, o2⟩, by omega⟩
  · simp [dotS, BOk, bd, E.eval, h0]
end CommutativeRankNC.Approximation.UC.CS
end
section
namespace CommutativeRankNC.Approximation.UC.CS
open Blk
theorem csDot_dep (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (hK LW WE : E) (mk : E → E) (X Y : E → E → E → BRef) (hk L W : ℕ)
    (hhk : ∀ σ, hK.eval N σ = hk) (hL : ∀ σ, LW.eval N σ = L)
    (hW : ∀ σ, WE.eval N σ = W)
    (env : LeafEnv P N self ctx R t pfx (csSumDims (dotH hK LW) WE)
      (csSumBody t (dotH hK LW) (dotS LW mk X Y))) (D : ℕ)
    (hX : ∀ s k p b, s < 2 → k < 2 ^ (hk + 1 + L) → p < 2 → b < W →
      (0 < (mk (dotI LW (.v (t + 2)))).eval N (lv0 R pfx s k p b)) → k % 2 ^ L ≤ b →
      ROk P N self ctx R (lv0 R pfx s k p b)
          (X (dotI LW (.v (t + 2))) (.c p) (dotJ LW (.v (t + 2)))) ∧
      refD P N self ctx R (lv0 R pfx s k p b)
          (X (dotI LW (.v (t + 2))) (.c p) (dotJ LW (.v (t + 2)))) ≤ D)
    (hY : ∀ s k p b, s < 2 → k < 2 ^ (hk + 1 + L) → p < 2 → b < W →
      (0 < (mk (dotI LW (.v (t + 2)))).eval N (lv0 R pfx s k p b)) → k % 2 ^ L ≤ b →
      ROk P N self ctx R (lv0 R pfx s k p b)
          (Y (dotI LW (.v (t + 2))) (dotQ LW (.v (t + 2))) (.sub (.v (t + 4)) (dotJ LW (.v (t + 2))))) ∧
      refD P N self ctx R (lv0 R pfx s k p b)
          (Y (dotI LW (.v (t + 2))) (dotQ LW (.v (t + 2))) (.sub (.v (t + 4)) (dotJ LW (.v (t + 2))))) ≤ D) :
    ∀ p < 2, ∀ b < W,
      dep P N self (padN R (pfx ++ csSumOut (hk + 1 + L) p b)) ≤ D + 1 + 12 * (hk + 1 + L)  :=
  @CommutativeRankNC.Approximation.UC.CS.csDot_dep_proof P N self ctx R t pfx hK LW WE mk X Y hk L W hhk hL hW env D hX hY
theorem csSgn_dep (P : Prog) (N self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (hE WE : E) (mk ng : E → E) (cE : E) (X : E → E → E → BRef) (h W : ℕ)
    (hh : ∀ σ, hE.eval N σ = h) (hW : ∀ σ, WE.eval N σ = W)
    (env : LeafEnv P N self ctx R t pfx (csSumDims hE WE)
      (csSumBody t hE (sgnS hE WE mk ng cE X))) (D : ℕ)
    (hX : ∀ s k p b, s < 2 → k < 2 ^ h - 1 → p < 2 → b < W →
      0 < (mk (.v (t + 2))).eval N (lv0 R pfx s k p b) →
      ROk P N self ctx R (lv0 R pfx s k p b) (X (.v (t + 2)) (.c p) (.v (t + 4))) ∧
      refD P N self ctx R (lv0 R pfx s k p b) (X (.v (t + 2)) (.c p) (.v (t + 4))) ≤ D) :
    ∀ p < 2, ∀ b < W, dep P N self (padN R (pfx ++ csSumOut h p b)) ≤ D + 1 + 12 * h  :=
  @CommutativeRankNC.Approximation.UC.CS.csSgn_dep_proof P N self ctx R t pfx hE WE mk ng cE X h W hh hW env D hX
end CommutativeRankNC.Approximation.UC.CS
end
section
namespace CommutativeRankNC.Approximation.UC.CS
open Blk
theorem dot_idx (i q j L : ℕ) (hq : q < 2) (hj : j < 2 ^ L) :
    (i * (2 * 2 ^ L) + (q * 2 ^ L + j)) / (2 * 2 ^ L) = i ∧
    (i * (2 * 2 ^ L) + (q * 2 ^ L + j)) / 2 ^ L % 2 = q ∧
    (i * (2 * 2 ^ L) + (q * 2 ^ L + j)) % 2 ^ L = j := by
  have hp : 0 < 2 ^ L := by positivity
  have e1 : i * (2 * 2 ^ L) + (q * 2 ^ L + j) = j + (q + 2 * i) * 2 ^ L := by ring
  refine ⟨?_, ?_, ?_⟩
  · rw [add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt (by nlinarith)]; simp
  · rw [e1, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hj, zero_add]; omega
  · rw [e1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
def zf (m : ℕ → Bool) (xb yb : ℕ → ℕ → ℕ → Bool) (W i q j : ℕ) : ℤ :=
  if m i then ((if xb i 0 j then 1 else 0) + (if xb i 1 j then 1 else 0)) * 2 ^ j * (bvN (yb i q) W : ℤ)
  else 0
theorem zf_sum (m : ℕ → Bool) (xb yb : ℕ → ℕ → ℕ → Bool) (W L i : ℕ) (hWL : W ≤ 2 ^ L) :
    ∑ q ∈ Finset.range 2, ∑ j ∈ Finset.range (2 ^ L), zf m xb yb W i q j ≡
      (if m i then (csv (xb i) W : ℤ) * (csv (yb i) W : ℤ) else 0) [ZMOD 2 ^ W] := by
  by_cases hmi : m i = true
  · simp only [zf, hmi, if_true]
    have hA : ∀ q, ∑ j ∈ Finset.range (2 ^ L),
        ((if xb i 0 j then (1 : ℤ) else 0) + (if xb i 1 j then 1 else 0)) * 2 ^ j * (bvN (yb i q) W : ℤ) =
        ((bvN (xb i 0) (2 ^ L) + bvN (xb i 1) (2 ^ L) : ℕ) : ℤ) * (bvN (yb i q) W : ℤ) := by
      intro q
      rw [← Finset.sum_mul]
      congr 1
      simp only [bvN]; push_cast
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j _
      split_ifs <;> simp <;> ring
    simp only [hA, ← Finset.mul_sum, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have h0 := bvN_mod (xb i 0) W (2 ^ L - W)
    have h1 := bvN_mod (xb i 1) W (2 ^ L - W)
    rw [Nat.add_sub_cancel' hWL] at h0 h1
    simp only [csv]; push_cast
    exact Int.ModEq.mul_right _ (Int.ModEq.add h0 h1)
  · have : m i = false := by simpa using hmi
    simp [zf, this]
theorem csDot_val_proof (P : Prog) (x : List Bool) (self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (hK LW WE : E) (mk : E → E) (X Y : E → E → E → BRef) (hk L W : ℕ)
    (hhk : ∀ σ, hK.eval x.length σ = hk) (hL : ∀ σ, LW.eval x.length σ = L)
    (hW : ∀ σ, WE.eval x.length σ = W) (hWL : W ≤ 2 ^ L)
    (env : LeafEnv P x.length self ctx R t pfx (csSumDims (dotH hK LW) WE)
      (csSumBody t (dotH hK LW) (dotS LW mk X Y)))
    (xb yb : ℕ → ℕ → ℕ → Bool) (m : ℕ → Bool)
    (hm : ∀ s k p b, s < 2 → k < 2 ^ (hk + 1 + L) → p < 2 → b < W →
      (0 < (mk (dotI LW (.v (t + 2)))).eval x.length (lv0 R pfx s k p b) ↔
        m (k / (2 * 2 ^ L)) = true))
    (hX : ∀ s k p b, s < 2 → k < 2 ^ (hk + 1 + L) → p < 2 → b < W → k % 2 ^ L ≤ b →
      m (k / (2 * 2 ^ L)) = true →
      ROk P x.length self ctx R (lv0 R pfx s k p b)
          (X (dotI LW (.v (t + 2))) (.c p) (dotJ LW (.v (t + 2)))) ∧
      refV P x self ctx R (lv0 R pfx s k p b)
          (X (dotI LW (.v (t + 2))) (.c p) (dotJ LW (.v (t + 2)))) =
        xb (k / (2 * 2 ^ L)) p (k % 2 ^ L))
    (hY : ∀ s k p b, s < 2 → k < 2 ^ (hk + 1 + L) → p < 2 → b < W → k % 2 ^ L ≤ b →
      m (k / (2 * 2 ^ L)) = true →
      ROk P x.length self ctx R (lv0 R pfx s k p b)
          (Y (dotI LW (.v (t + 2))) (dotQ LW (.v (t + 2))) (.sub (.v (t + 4)) (dotJ LW (.v (t + 2))))) ∧
      refV P x self ctx R (lv0 R pfx s k p b)
          (Y (dotI LW (.v (t + 2))) (dotQ LW (.v (t + 2))) (.sub (.v (t + 4)) (dotJ LW (.v (t + 2))))) =
        yb (k / (2 * 2 ^ L)) (k / 2 ^ L % 2) (b - k % 2 ^ L)) :
    (csv (fun p b => val P x self (padN R (pfx ++ csSumOut (hk + 1 + L) p b))) W : ℤ) ≡
      ∑ i ∈ Finset.range (2 ^ hk),
        (if m i then (csv (xb i) W : ℤ) * (csv (yb i) W : ℤ) else 0) [ZMOD 2 ^ W] := by
  have ht := env.len; subst ht
  have hh : ∀ σ, (dotH hK LW).eval x.length σ = hk + 1 + L := by
    intro σ; simp only [dotH, E.eval, hhk, hL]; omega
  have main := csSum_val_proof P x self ctx R pfx.length pfx (dotH hK LW) WE (dotS LW mk X Y)
    (hk + 1 + L) W hh hW env
    (fun k p b => m (k / (2 * 2 ^ L)) && decide (k % 2 ^ L ≤ b) && xb (k / (2 * 2 ^ L)) p (k % 2 ^ L) &&
      yb (k / (2 * 2 ^ L)) (k / 2 ^ L % 2) (b - k % 2 ^ L))
    (fun k => zf m xb yb W (k / (2 * 2 ^ L)) (k / 2 ^ L % 2) (k % 2 ^ L)) ?_ ?_
  · refine main.trans ?_
    rw [show 2 ^ (hk + 1 + L) = 2 ^ hk * (2 * 2 ^ L) by rw [pow_add, pow_succ]; ring, sum_range_mul']
    apply modEq_sum; intro i _
    rw [sum_range_mul' _ 2 (2 ^ L)]
    have e : ∀ q ∈ Finset.range 2, ∀ j ∈ Finset.range (2 ^ L),
        zf m xb yb W ((i * (2 * 2 ^ L) + (q * 2 ^ L + j)) / (2 * 2 ^ L))
          ((i * (2 * 2 ^ L) + (q * 2 ^ L + j)) / 2 ^ L % 2) ((i * (2 * 2 ^ L) + (q * 2 ^ L + j)) % 2 ^ L) =
        zf m xb yb W i q j := by
      intro q hq j hj
      obtain ⟨e1, e2, e3⟩ := dot_idx i q j L (by simpa using hq) (by simpa using hj)
      rw [e1, e2, e3]
    rw [Finset.sum_congr rfl (fun q hq => Finset.sum_congr rfl (fun j hj => e q hq j hj))]
    exact zf_sum m xb yb W L i hWL
  · intro s k p b hs hk' hp hb
    simp only [lv0] at hm hX hY ⊢
    have hc := hm s k p b hs hk' hp hb
    by_cases hmi : m (k / (2 * 2 ^ L)) = true
    · have h0 : (E.c 0).eval x.length (padN R (pfx ++ [0, s, k, 8 + p, b])) <
          (mk (dotI LW (.v (pfx.length + 2)))).eval x.length (padN R (pfx ++ [0, s, k, 8 + p, b])) :=
        hc.2 hmi
      by_cases hj : b < k % 2 ^ L
      · have hj' : (E.v (pfx.length + 4)).eval x.length (padN R (pfx ++ [0, s, k, 8 + p, b])) <
            (dotJ LW (E.v (pfx.length + 2))).eval x.length (padN R (pfx ++ [0, s, k, 8 + p, b])) := by
          simp [dotJ, E.eval, pad_get_add, hL]; omega
        simp only [dotS, BOk, bv, h0, hj', ↓reduceIte]
        refine ⟨trivial, ?_⟩
        simp [show ¬ k % 2 ^ L ≤ b by omega]
      · have hj' : ¬ ((E.v (pfx.length + 4)).eval x.length (padN R (pfx ++ [0, s, k, 8 + p, b])) <
            (dotJ LW (E.v (pfx.length + 2))).eval x.length (padN R (pfx ++ [0, s, k, 8 + p, b]))) := by
          simp [dotJ, E.eval, pad_get_add, hL]; omega
        obtain ⟨o1, v1⟩ := hX s k p b hs hk' hp hb (by omega) hmi
        obtain ⟨o2, v2⟩ := hY s k p b hs hk' hp hb (by omega) hmi
        simp only [dotS, BOk, bv, h0, hj', ↓reduceIte, v1, v2]
        refine ⟨⟨o1, o2⟩, ?_⟩
        simp [hmi, show k % 2 ^ L ≤ b by omega]
    · have h0 : ¬ (E.c 0).eval x.length (padN R (pfx ++ [0, s, k, 8 + p, b])) <
          (mk (dotI LW (.v (pfx.length + 2)))).eval x.length (padN R (pfx ++ [0, s, k, 8 + p, b])) :=
        fun h' => hmi (hc.1 h')
      simp only [dotS, BOk, bv, h0, ↓reduceIte]
      refine ⟨trivial, ?_⟩
      have : m (k / (2 * 2 ^ L)) = false := by simpa using hmi
      simp [this]
  · intro k _
    simp only [csv, zf]
    have key : ∀ p, (bvN (fun b => m (k / (2 * 2 ^ L)) && decide (k % 2 ^ L ≤ b) &&
        xb (k / (2 * 2 ^ L)) p (k % 2 ^ L) && yb (k / (2 * 2 ^ L)) (k / 2 ^ L % 2) (b - k % 2 ^ L)) W : ℤ) ≡
        (if (m (k / (2 * 2 ^ L)) && xb (k / (2 * 2 ^ L)) p (k % 2 ^ L)) then
          2 ^ (k % 2 ^ L) * (bvN (yb (k / (2 * 2 ^ L)) (k / 2 ^ L % 2)) W : ℤ) else 0) [ZMOD 2 ^ W] := by
      intro p
      rw [bvN_congr _ (fun b => decide (k % 2 ^ L ≤ b) &&
          (m (k / (2 * 2 ^ L)) && xb (k / (2 * 2 ^ L)) p (k % 2 ^ L)) &&
          yb (k / (2 * 2 ^ L)) (k / 2 ^ L % 2) (b - k % 2 ^ L)) W
        (fun b _ => by cases m (k / (2 * 2 ^ L)) <;> cases decide (k % 2 ^ L ≤ b) <;> simp)]
      exact bvN_shift _ _ _ _
    push_cast
    refine (Int.ModEq.add (key 0) (key 1)).trans ?_
    apply Int.modEq_iff_dvd.2
    cases m (k / (2 * 2 ^ L)) <;> cases xb (k / (2 * 2 ^ L)) 0 (k % 2 ^ L) <;>
      cases xb (k / (2 * 2 ^ L)) 1 (k % 2 ^ L) <;> simp <;> ring_nf <;> simp
end CommutativeRankNC.Approximation.UC.CS
end
section
namespace CommutativeRankNC.Approximation.UC.CS
open Blk
theorem csDot_val (P : Prog) (x : List Bool) (self : ℕ) (ctx : List (ℕ × Block)) (R t : ℕ)
    (pfx : List ℕ) (hK LW WE : E) (mk : E → E) (X Y : E → E → E → BRef) (hk L W : ℕ)
    (hhk : ∀ σ, hK.eval x.length σ = hk) (hL : ∀ σ, LW.eval x.length σ = L)
    (hW : ∀ σ, WE.eval x.length σ = W) (hWL : W ≤ 2 ^ L)
    (env : LeafEnv P x.length self ctx R t pfx (csSumDims (dotH hK LW) WE)
      (csSumBody t (dotH hK LW) (dotS LW mk X Y)))
    (xb yb : ℕ → ℕ → ℕ → Bool) (m : ℕ → Bool)
    (hm : ∀ s k p b, s < 2 → k < 2 ^ (hk + 1 + L) → p < 2 → b < W →
      (0 < (mk (dotI LW (.v (t + 2)))).eval x.length (lv0 R pfx s k p b) ↔
        m (k / (2 * 2 ^ L)) = true))
    (hX : ∀ s k p b, s < 2 → k < 2 ^ (hk + 1 + L) → p < 2 → b < W → k % 2 ^ L ≤ b →
      m (k / (2 * 2 ^ L)) = true →
      ROk P x.length self ctx R (lv0 R pfx s k p b)
          (X (dotI LW (.v (t + 2))) (.c p) (dotJ LW (.v (t + 2)))) ∧
      refV P x self ctx R (lv0 R pfx s k p b)
          (X (dotI LW (.v (t + 2))) (.c p) (dotJ LW (.v (t + 2)))) =
        xb (k / (2 * 2 ^ L)) p (k % 2 ^ L))
    (hY : ∀ s k p b, s < 2 → k < 2 ^ (hk + 1 + L) → p < 2 → b < W → k % 2 ^ L ≤ b →
      m (k / (2 * 2 ^ L)) = true →
      ROk P x.length self ctx R (lv0 R pfx s k p b)
          (Y (dotI LW (.v (t + 2))) (dotQ LW (.v (t + 2))) (.sub (.v (t + 4)) (dotJ LW (.v (t + 2))))) ∧
      refV P x self ctx R (lv0 R pfx s k p b)
          (Y (dotI LW (.v (t + 2))) (dotQ LW (.v (t + 2))) (.sub (.v (t + 4)) (dotJ LW (.v (t + 2))))) =
        yb (k / (2 * 2 ^ L)) (k / 2 ^ L % 2) (b - k % 2 ^ L)) :
    (csv (fun p b => val P x self (padN R (pfx ++ csSumOut (hk + 1 + L) p b))) W : ℤ) ≡
      ∑ i ∈ Finset.range (2 ^ hk),
        (if m i then (csv (xb i) W : ℤ) * (csv (yb i) W : ℤ) else 0) [ZMOD 2 ^ W]  :=
  @CommutativeRankNC.Approximation.UC.CS.csDot_val_proof P x self ctx R t pfx hK LW WE mk X Y hk L W hhk hL hW hWL env xb yb m hm hX hY
end CommutativeRankNC.Approximation.UC.CS
end
section
namespace CommutativeRankNC.Approximation.UC.CS
open Blk
theorem maxv_pw2c_lt (N : ℕ) (σ : List ℕ) (a cap : E) (M h : ℕ) (hc : cap.eval N σ = h)
    (h1 : 2 ^ h < M) (ha : a.maxv N σ < M) (hcm : cap.maxv N σ < M) : (pw2c a cap).maxv N σ < M := by
  simp only [pw2c, E.maxv, E.eval, hc]
  have : 2 ^ (if a.eval N σ < h then a.eval N σ else h) ≤ 2 ^ h :=
    Nat.pow_le_pow_right (by norm_num) (by split_ifs <;> omega)
  simp only [max_lt_iff]; omega
set_option maxRecDepth 20000 in
theorem csSum_exprs_maxv_proof (N B : ℕ) (σ : List ℕ) (t : ℕ) (hE : E) (S : E → E → E → BBody) (h : ℕ)
    (hσ : ∀ i ∈ σ, i < B) (hB : 10 < B) (hh : hE.eval N σ = h) (hhB : hE.maxv N σ < B)
    (h2 : 2 ^ h < B)
    (hS : ∀ p < 2, ∀ e ∈ BBody.exprs (S (.v (t + 2)) (.c p) (.v (t + 4))), e.maxv N σ < 2 * B + 2) :
    ∀ e ∈ BBody.exprs (csSumBody t hE S), e.maxv N σ < 2 * B + 2 := by
  have hv : ∀ i : ℕ, σ[i]?.getD 0 < B := by
    intro i
    cases hi : σ[i]? with
    | none => simp; omega
    | some a => simpa using hσ a (List.mem_of_getElem? hi)
  have v0 := hv t; have v1 := hv (t + 1); have v2 := hv (t + 2); have v3 := hv (t + 3); have v4 := hv (t + 4)
  have hdiv : (E.div (E.pow2 hE) (pw2c (E.v t) hE)).maxv N σ < 2 * B + 2 := by
    have := maxv_pw2c_lt N σ (E.v t) hE (2 * B + 2) h hh (by omega) (by simp [E.maxv]; omega) (by omega)
    simp only [E.maxv, E.eval, hh, List.getD_eq_getElem?_getD, max_lt_iff]; omega
  simp only [csSumBody, faBody, cpy, BBody.exprs, BRef.exprs, List.forall_mem_cons, List.forall_mem_append,
    List.cons_append, List.nil_append, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and]
  and_intros
  all_goals first
    | exact hdiv
    | exact hS 0 (by norm_num)
    | exact hS 1 (by norm_num)
    | (simp only [E.maxv, E.eval, List.getD_eq_getElem?_getD, max_lt_iff]; omega)
theorem csSum_dims_maxv_proof (N B : ℕ) (hE WE : E) (h : ℕ) (hh : hE.eval N [] = h)
    (hB : 10 < B) (hhB : hE.maxv N [] + 1 < B) (h2 : 2 ^ h < B) (hWB : WE.maxv N [] < B) :
    ∀ e ∈ csSumDims hE WE, e.maxv N [] < B := by
  have := Nat.lt_two_pow_self (n := h)
  simp only [csSumDims, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [E.maxv, E.eval, hh, max_lt_iff]
  omega
theorem csBin_exprs_maxv_proof (N B : ℕ) (σ : List ℕ) (t : ℕ) (LE WE : E) (X : E → E → BRef) (L : ℕ)
    (hσ : ∀ i ∈ σ, i < B) (hB : 10 < B) (hL : LE.eval N σ = L) (hLB : LE.maxv N σ < B)
    (h2 : 2 * 2 ^ L + 3 < B) (hWB : WE.maxv N σ < B)
    (hX : ∀ p < 2, ∀ e ∈ BRef.exprs (X (.c p) (.v (t + 2))), e.maxv N σ < 2 * B + 2) :
    ∀ e ∈ BBody.exprs (csBinBody t LE WE X), e.maxv N σ < 2 * B + 2 := by
  have hv : ∀ i : ℕ, σ[i]?.getD 0 < B := by
    intro i
    cases hi : σ[i]? with
    | none => simp; omega
    | some a => simpa using hσ a (List.mem_of_getElem? hi)
  have v0 := hv t; have v1 := hv (t + 1); have v2 := hv (t + 2)
  have hLl := Nat.lt_two_pow_self (n := L)
  have s1 := maxv_pw2c_lt N σ (E.sub (E.v t) (E.c 1)) LE (2 * B + 2) L hL (by omega)
    (by simp only [E.maxv, List.getD_eq_getElem?_getD, max_lt_iff]; omega) (by omega)
  have s2 := maxv_pw2c_lt N σ (E.sub (E.v t) (E.add LE (E.c 2))) LE (2 * B + 2) L hL (by omega)
    (by simp only [E.maxv, E.eval, hL, List.getD_eq_getElem?_getD, max_lt_iff]; omega) (by omega)
  simp only [csBinBody, cpy, BBody.exprs, BRef.exprs, List.forall_mem_cons, List.forall_mem_append,
    List.cons_append, List.nil_append, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, true_and]
  and_intros
  all_goals first
    | exact s1
    | exact s2
    | exact hX 0 (by norm_num)
    | exact hX 1 (by norm_num)
    | omega
    | (simp only [E.maxv, E.eval, hL, List.getD_eq_getElem?_getD, max_lt_iff]; omega)
theorem csBin_dims_maxv_proof (N B : ℕ) (LE WE : E) (L : ℕ) (hL : LE.eval N [] = L)
    (hB : 10 < B) (hLB : LE.maxv N [] < B) (h2 : 2 * L + 3 < B) (hWB : WE.maxv N [] < B) :
    ∀ e ∈ csBinDims LE WE, e.maxv N [] < B := by
  simp only [csBinDims, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  simp only [E.maxv, E.eval, hL, List.getD_eq_getElem?_getD, max_lt_iff]
  omega
end CommutativeRankNC.Approximation.UC.CS
end
section
namespace CommutativeRankNC.Approximation.UC.CS
open Blk
theorem csSum_exprs_maxv (N B : ℕ) (σ : List ℕ) (t : ℕ) (hE : E) (S : E → E → E → BBody) (h : ℕ)
    (hσ : ∀ i ∈ σ, i < B) (hB : 10 < B) (hh : hE.eval N σ = h) (hhB : hE.maxv N σ < B)
    (h2 : 2 ^ h < B)
    (hS : ∀ p < 2, ∀ e ∈ BBody.exprs (S (.v (t + 2)) (.c p) (.v (t + 4))), e.maxv N σ < 2 * B + 2) :
    ∀ e ∈ BBody.exprs (csSumBody t hE S), e.maxv N σ < 2 * B + 2  :=
  @CommutativeRankNC.Approximation.UC.CS.csSum_exprs_maxv_proof N B σ t hE S h hσ hB hh hhB h2 hS
theorem csSum_dims_maxv (N B : ℕ) (hE WE : E) (h : ℕ) (hh : hE.eval N [] = h)
    (hB : 10 < B) (hhB : hE.maxv N [] + 1 < B) (h2 : 2 ^ h < B) (hWB : WE.maxv N [] < B) :
    ∀ e ∈ csSumDims hE WE, e.maxv N [] < B  :=
  @CommutativeRankNC.Approximation.UC.CS.csSum_dims_maxv_proof N B hE WE h hh hB hhB h2 hWB
theorem csBin_exprs_maxv (N B : ℕ) (σ : List ℕ) (t : ℕ) (LE WE : E) (X : E → E → BRef) (L : ℕ)
    (hσ : ∀ i ∈ σ, i < B) (hB : 10 < B) (hL : LE.eval N σ = L) (hLB : LE.maxv N σ < B)
    (h2 : 2 * 2 ^ L + 3 < B) (hWB : WE.maxv N σ < B)
    (hX : ∀ p < 2, ∀ e ∈ BRef.exprs (X (.c p) (.v (t + 2))), e.maxv N σ < 2 * B + 2) :
    ∀ e ∈ BBody.exprs (csBinBody t LE WE X), e.maxv N σ < 2 * B + 2  :=
  @CommutativeRankNC.Approximation.UC.CS.csBin_exprs_maxv_proof N B σ t LE WE X L hσ hB hL hLB h2 hWB hX
theorem csBin_dims_maxv (N B : ℕ) (LE WE : E) (L : ℕ) (hL : LE.eval N [] = L)
    (hB : 10 < B) (hLB : LE.maxv N [] < B) (h2 : 2 * L + 3 < B) (hWB : WE.maxv N [] < B) :
    ∀ e ∈ csBinDims LE WE, e.maxv N [] < B  :=
  @CommutativeRankNC.Approximation.UC.CS.csBin_dims_maxv_proof N B LE WE L hL hB hLB h2 hWB
end CommutativeRankNC.Approximation.UC.CS
end


