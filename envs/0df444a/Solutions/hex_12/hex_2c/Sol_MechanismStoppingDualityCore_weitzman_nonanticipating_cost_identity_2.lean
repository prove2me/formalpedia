-- Prove2me | solution 2 for MechanismStoppingDualityCore.weitzman_nonanticipating_cost_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T02:10:40.081467+00:00
-- url     : https://prove2.me/submissions/44522a74-f344-4a1e-82a2-3f024291c085

import Mathlib
import Definitions.hex_1b.hex_49.Def_MechanismStoppingDualityCore_86GAEM

open MechanismStoppingDualityCore

theorem aux_add_congr {a a1 b b1 : RatQ} (ha : qEq a a1) (hb : qEq b b1) : qEq (qAdd a b) (qAdd a1 b1) := by
  simp only [qEq, qAdd] at *; push_cast
  linear_combination ((b.den:Int)*b1.den)*ha + ((a.den:Int)*a1.den)*hb
theorem aux_symm {a b : RatQ} (h : qEq a b) : qEq b a := by unfold qEq at *; exact h.symm
theorem aux_trans {a b c : RatQ} (h1 : qEq a b) (h2 : qEq b c) : qEq a c := by
  unfold qEq at *
  have hb : (b.den:Int) ≠ 0 := by have := b.den_pos; omega
  apply mul_right_cancel₀ hb
  linear_combination (c.den:Int)*h1 + (a.den:Int)*h2
theorem aux_refl (a : RatQ) : qEq a a := rfl
theorem aux_neg_congr {a a1 : RatQ} (ha : qEq a a1) : qEq (qNeg a) (qNeg a1) := by
  simp only [qEq, qNeg] at *; linear_combination (-1)*ha
theorem aux_sub_congr {a a1 b b1 : RatQ} (ha : qEq a a1) (hb : qEq b b1) : qEq (qSub a b) (qSub a1 b1) :=
  aux_add_congr ha (aux_neg_congr hb)
theorem aux_mul_congr {a a1 b b1 : RatQ} (ha : qEq a a1) (hb : qEq b b1) : qEq (qMul a b) (qMul a1 b1) := by
  simp only [qEq, qMul] at *; push_cast
  linear_combination (b.num*b1.den)*ha + (a1.num*a.den)*hb
theorem aux_mul_add (a b c : RatQ) : qEq (qMul a (qAdd b c)) (qAdd (qMul a b) (qMul a c)) := by
  simp only [qEq, qMul, qAdd]; push_cast; ring
theorem aux_add_mul (a b c : RatQ) : qEq (qMul (qAdd a b) c) (qAdd (qMul a c) (qMul b c)) := by
  simp only [qEq, qMul, qAdd]; push_cast; ring
theorem aux_mul_assoc (a b c : RatQ) : qEq (qMul (qMul a b) c) (qMul a (qMul b c)) := by
  simp only [qEq, qMul]; push_cast; ring
theorem aux_mul_sub (a b c : RatQ) : qEq (qMul a (qSub b c)) (qSub (qMul a b) (qMul a c)) := by
  simp only [qEq, qMul, qSub, qAdd, qNeg]; push_cast; ring
theorem aux_swap (A B C D : RatQ) : qEq (qAdd (qAdd A B) (qAdd C D)) (qAdd (qAdd A C) (qAdd B D)) := by
  simp only [qEq, qAdd]; push_cast; ring
theorem aux_sum_congr {f g : Nat → RatQ} (n : Nat)
    (h : ∀ k, k < n → qEq (f k) (g k)) : qEq (qSumFin f n) (qSumFin g n) := by
  induction n with
  | zero => exact aux_refl _
  | succ n ih => exact aux_add_congr (ih fun k hk => h k (by omega)) (h n (by omega))
theorem aux_sum_add (f g : Nat → RatQ) (n : Nat) :
    qEq (qSumFin (fun k => qAdd (f k) (g k)) n) (qAdd (qSumFin f n) (qSumFin g n)) := by
  induction n with
  | zero => simp [qEq, qSumFin, qAdd, qZero]
  | succ n ih => exact aux_trans (aux_add_congr ih (aux_refl _)) (aux_swap _ _ _ _)
theorem aux_sum_mul_right (f : Nat → RatQ) (c : RatQ) (n : Nat) :
    qEq (qSumFin (fun k => qMul (f k) c) n) (qMul (qSumFin f n) c) := by
  induction n with
  | zero => simp [qEq, qSumFin, qMul, qZero]
  | succ n ih => exact aux_trans (aux_add_congr ih (aux_refl _)) (aux_symm (aux_add_mul _ _ _))
theorem aux_sum_mul_left (c : RatQ) (f : Nat → RatQ) (n : Nat) :
    qEq (qSumFin (fun k => qMul c (f k)) n) (qMul c (qSumFin f n)) := by
  induction n with
  | zero => simp [qEq, qSumFin, qMul, qZero]
  | succ n ih => exact aux_trans (aux_add_congr ih (aux_refl _)) (aux_symm (aux_mul_add _ _ _))
theorem aux_sum_neg (g : Nat → RatQ) (n : Nat) :
    qEq (qSumFin (fun k => qNeg (g k)) n) (qNeg (qSumFin g n)) := by
  induction n with
  | zero => simp [qEq, qSumFin, qNeg, qZero]
  | succ n ih =>
    refine aux_trans (aux_add_congr ih (aux_refl _)) ?_
    simp only [qEq, qSumFin, qAdd, qNeg]; push_cast; ring
theorem aux_kappa (v s : RatQ) : qEq (kappa v s) (qSub v (qPosPart (qSub v s))) := by
  unfold kappa qMin qPosPart qMax qLeDec qSub qAdd qNeg qZero qEq
  by_cases h : v.num * (s.den:Int) ≤ s.num * (v.den:Int)
  · have h2 : (v.num * (s.den:Int) + -s.num * (v.den:Int)) * ((1:Nat):Int) ≤ (0:Int) * ((v.den * s.den : Nat):Int) := by
      push_cast; nlinarith
    simp [h, h2]
  · have h2 : ¬ ((v.num * (s.den:Int) + -s.num * (v.den:Int)) * ((1:Nat):Int) ≤ (0:Int) * ((v.den * s.den : Nat):Int)) := by
      push_cast; nlinarith
    simp [h, h2]
    push_cast; ring

theorem solution (dist : List (RatQ × RatQ))
    (σ c wOpen : RatQ)
    (hMass : qEq (distMass dist) qOne)
    (hFairCap : qEq (qSumFin (fun k => qMul (distProb dist k) (qPosPart (qSub (distVal dist k) σ))) dist.length) c) :
    qEq (qSumFin (fun k => qMul (qMul wOpen (distProb dist k)) c) dist.length)
        (qSumFin (fun k => qMul (qMul wOpen (distProb dist k)) (qPosPart (qSub (distVal dist k) σ))) dist.length)
    ∧ qEq (qSumFin (fun k => qMul (distProb dist k) (kappa (distVal dist k) σ)) dist.length)
          (qSub (qSumFin (fun k => qMul (distProb dist k) (distVal dist k)) dist.length) c) := by
  constructor
  · -- LHS ≡ (Σ w p_k) c ≡ w c ; RHS ≡ w * Σ p pos ≡ w c
    have hw : qEq (qSumFin (fun k => qMul wOpen (distProb dist k)) dist.length) wOpen := by
      refine aux_trans (aux_sum_mul_left wOpen _ _) ?_
      have : qEq (qMul wOpen (distMass dist)) (qMul wOpen qOne) := aux_mul_congr (aux_refl _) hMass
      refine aux_trans this ?_
      simp [qEq, qMul, qOne]
    have l1 := aux_sum_mul_right (fun k => qMul wOpen (distProb dist k)) c dist.length
    have l2 := aux_mul_congr hw (aux_refl c)
    have r1 : qEq (qSumFin (fun k => qMul (qMul wOpen (distProb dist k)) (qPosPart (qSub (distVal dist k) σ))) dist.length)
        (qSumFin (fun k => qMul wOpen (qMul (distProb dist k) (qPosPart (qSub (distVal dist k) σ)))) dist.length) :=
      aux_sum_congr _ (fun k _ => aux_mul_assoc _ _ _)
    have r2 := aux_trans r1 (aux_sum_mul_left wOpen _ _)
    have r3 := aux_mul_congr (aux_refl wOpen) hFairCap
    exact aux_trans (aux_trans l1 l2) (aux_symm (aux_trans r2 r3))
  · have s1 : qEq (qSumFin (fun k => qMul (distProb dist k) (kappa (distVal dist k) σ)) dist.length)
        (qSumFin (fun k => qAdd (qMul (distProb dist k) (distVal dist k))
          (qNeg (qMul (distProb dist k) (qPosPart (qSub (distVal dist k) σ))))) dist.length) :=
      aux_sum_congr _ (fun k _ => aux_trans (aux_mul_congr (aux_refl _) (aux_kappa _ _)) (aux_mul_sub _ _ _))
    refine aux_trans s1 (aux_trans (aux_sum_add _ _ _) ?_)
    exact aux_add_congr (aux_refl _) (aux_trans (aux_sum_neg _ _) (aux_neg_congr hFairCap))
