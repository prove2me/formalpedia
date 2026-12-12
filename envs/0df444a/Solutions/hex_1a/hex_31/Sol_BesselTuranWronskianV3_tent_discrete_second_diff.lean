-- Prove2me | solution 1 for BesselTuranWronskianV3.tent_discrete_second_diff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:16:14.885103+00:00
-- url     : https://prove2.me/submissions/0891f56b-6d3f-4475-b1e5-5645f1a8e0d3

import Definitions.hex_35.hex_64.Def_BesselTuranWronskianV3_8YDVC2

open BesselTuranWronskianV3

theorem solution (m n k0 : Nat) (hm : 1 ≤ m) (hmn : m < n)
    (hk0 : (n - m) % 2 = 1 ∧ k0 = 1 ∨ (n - m) % 2 = 0 ∧ k0 = 2) :
    let count := (n + m - k0) / 2
    (∀ j, j < count -> 0 < tentCoeff m n (k0 + 2 * j)) ∧
    (∀ s : Nat -> Int, s 0 = 0 ->
      sumStep2 k0 count (fun k => tentCoeff m n k * diff2 s k) =
        ((n : Int) + (m : Int)) * s (n - m) - ((n : Int) - (m : Int)) * s (n + m)) ∧
    (6 * sumStep2 k0 count (fun k => tentCoeff m n k * (k : Int)) =
      (m : Int) * (n : Int) * ((n : Int) * (n : Int) - (m : Int) * (m : Int))) := by
  have hpar : (n - m) = k0 + 2 * ((n - m - k0) / 2) := by
    rcases hk0 with ⟨hodd, hk⟩ | ⟨heven, hk⟩ <;> subst hk <;> omega
  have hcnt : (n + m - k0) / 2 = (n - m - k0) / 2 + m := by
    rcases hk0 with ⟨hodd, hk⟩ | ⟨heven, hk⟩ <;> subst hk <;> omega
  have hparI : (n : Int) - (m : Int) = (k0 : Int) + 2 * (((n - m - k0) / 2 : Nat) : Int) := by
    rcases hk0 with ⟨hodd, hk⟩ | ⟨heven, hk⟩ <;> subst hk <;> omega
  -- Helper exact formula for tentCoeff m n (k0 + 2*j) without division!
  have htent_le : ∀ j, j ≤ (n - m - k0) / 2 ->
      tentCoeff m n (k0 + 2 * j) = (m : Int) * ((k0 + 2 * j : Nat) : Int) := by
    intro j hj
    unfold tentCoeff
    have hle : ((k0 + 2 * j : Nat) : Int) ≤ (n : Int) - (m : Int) := by omega
    simp only [hle, ite_true]
  have htent_ge : ∀ j, (n - m - k0) / 2 ≤ j -> j ≤ (n - m - k0) / 2 + m ->
      tentCoeff m n (k0 + 2 * j) =
        ((n : Int) - (m : Int)) * ((((n - m - k0) / 2 + m : Nat) : Int) - (j : Int)) := by
    intro j hj1 hj2
    unfold tentCoeff
    by_cases hle : ((k0 + 2 * j : Nat) : Int) ≤ (n : Int) - (m : Int)
    · have heq : j = (n - m - k0) / 2 := by omega
      subst heq
      simp only [hle, ite_true]
      have h1 : ((k0 + 2 * ((n - m - k0) / 2) : Nat) : Int) = (n : Int) - (m : Int) := by omega
      have h2 : ((((n - m - k0) / 2 + m : Nat) : Int) - (((n - m - k0) / 2 : Nat) : Int)) = (m : Int) := by omega
      rw [h1, h2, Int.mul_comm]
    · simp only [hle, ite_false]
      have hsub : ((n : Int) + (m : Int)) - ((k0 + 2 * j : Nat) : Int) =
          2 * ((((n - m - k0) / 2 + m : Nat) : Int) - (j : Int)) := by omega
      have hdiv : ((n : Int) - (m : Int)) * (((n : Int) + (m : Int)) - ((k0 + 2 * j : Nat) : Int)) =
          2 * (((n : Int) - (m : Int)) * ((((n - m - k0) / 2 + m : Nat) : Int) - (j : Int))) := by
        rw [hsub, ← Int.mul_assoc, Int.mul_comm ((n : Int) - (m : Int)) 2, Int.mul_assoc]
      rw [hdiv, Int.mul_ediv_cancel_left _ (by decide)]
  refine ⟨?_, ?_, ?_⟩
  · -- (i) Strict positivity of every tent coefficient for j < count
    intro j hj
    rw [hcnt] at hj
    by_cases h1 : j ≤ (n - m - k0) / 2
    · rw [htent_le j h1]
      have hkpos : 0 < k0 := by rcases hk0 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      exact Int.mul_pos (by omega) (by omega)
    · rw [htent_ge j (by omega) (by omega)]
      exact Int.mul_pos (by omega) (by omega)
  · -- (ii) Exact telescoping identity for ALL s with s 0 = 0
    intro s hs0
    rw [hcnt]
    -- Prove prefix identity for all r <= (n - m - k0)/2 + m:
    -- Let rp = (n - m - k0) / 2, cnt = rp + m.
    -- For r <= rp:
    --   sumStep2 k0 r (tent * diff2 s)
    --     = m * ( (k0 + 2*r)*s(k0 + 2*(r-1)) - (k0 + 2*(r-1))*s(k0 + 2*r) )  [if r >= 1, else 0]!
    have hprefix_lo : ∀ r, r ≤ (n - m - k0) / 2 ->
        sumStep2 k0 r (fun k => tentCoeff m n k * diff2 s k) =
          if r = 0 then 0
          else (m : Int) * (((k0 + 2 * r : Nat) : Int) * s (k0 + 2 * (r - 1)) -
                            ((k0 + 2 * (r - 1) : Nat) : Int) * s (k0 + 2 * r)) := by
      intro r hr
      induction r with
      | zero => simp [sumStep2]
      | succ j ih =>
        simp only [sumStep2]
        rw [ih (by omega), htent_le j (by omega)]
        unfold diff2
        cases j with
        | zero =>
          simp only [ite_true, Int.zero_add, Nat.mul_zero, Nat.add_zero]
          rcases hk0 with ⟨_, hk⟩ | ⟨_, hk⟩ <;> subst hk
          · simp; grind
          · simp [hs0]; grind
        | succ j' =>
          have hne : j' + 1 ≠ 0 := by omega
          have hne1 : k0 + 2 * (j' + 1) ≠ 1 := by
            rcases hk0 with ⟨_, hk⟩ | ⟨_, hk⟩ <;> omega
          have hsub2 : k0 + 2 * (j' + 1) - 2 = k0 + 2 * j' := by omega
          have hadd2 : k0 + 2 * (j' + 1) + 2 = k0 + 2 * (j' + 2) := by omega
          simp only [hne, ite_false, beq_false_of_ne hne1, Bool.false_eq_true, hsub2, hadd2]
          have hpred1 : j' + 1 - 1 = j' := by omega
          have hpred2 : j' + 1 + 1 - 1 = j' + 1 := by omega
          rw [hpred1, hpred2]
          grind
    -- Now for t = 0..m, sum from rp + 1 to rp + t:
    -- Define F(t) = sumStep2 k0 (rp + t) (tent * diff2 s).
    -- Claim for 0 <= t <= m:
    --   F(t) = (p + 2*t) * [wait: at t = m, p + 2m = q and (m - t) = 0!]
    --   Specifically:
    --   F(t) = q * s(p)
    --          + (m - t) * p * s(p + 2*(t - 1))  ... let's check at t = 0 and t = 1!
    -- At t = 0: F(0) = sumStep2 k0 rp = (if rp = 0 then 0 else m*(p * s(p - 2) - (p - 2) * s(p))).
    -- At t = 1 (adding j = rp, k = p, tent = m*p, diff2 = 2*s(p) - s(p+2) - (if p=1 then -s(1) else s(p-2))):
    --   F(1) = m*p*(2*s(p) - s(p+2) - ...) + F(0)
    --        = (m*p + 2*m)*s(p) - m*p*s(p+2)  [Wait: check BOTH rp=0 (p=1 or p=2) and rp>=1!]
    --   Wait: if rp = 0, p = 1: F(1) = m*1*(2*s(1) - s(3) + s(1)) = 3*m*s(1) - m*s(3) = (p + 2*m)*s(p)?
    --     WAIT: for p = 1, q = 1 + 2m, (m*1*3) = 3m != 1 + 2m!
    --     HOLD ON! At t = 1, F(1) = (p + 2m)*s(p) - ... + (m - 1)*p * (s(p) - s(p+2))?
    --     Check (1 + 2m)*s(1) + (m - 1)*1*(s(1) - s(3)) - 1*s(3) = 3m*s(1) - m*s(3)!! YES!!
    --   CHECK GENERAL FORMULA FOR 1 <= t <= m:
    --     F(t) = (p + 2*m)*s(p) + p * ((m - t) * s(p + 2*(t - 1)) - (m - t + 1) * s(p + 2*t))!
    --     CHECK t = m:
    --       F(m) = (p + 2*m)*s(p) + p * (0 * s(p + 2*(m-1)) - 1 * s(p + 2*m))
    --            = q * s(p) - p * s(q)!! BOOM!!
    --     CHECK t = 1:
    --       F(1) = (p + 2*m)*s(p) + p * ((m - 1) * s(p) - m * s(p + 2))
    --            = (m*p + 2*m)*s(p) - m*p*s(p + 2)!!
    --       Compare with F(0) + m*p*diff2(p):
    --         - rp = 0, p = 1: F(0) = 0, diff2(1) = 3*s(1) - s(3) => 3*m*s(1) - m*s(3) = (m*1 + 2*m)*s(1) - m*1*s(3)! MATCH!
    --         - rp = 0, p = 2: F(0) = 0, diff2(2) = 2*s(2) - s(4) => 2*m*2*s(2) - 2*m*s(4) = (2m + 2m)*s(2) - 2m*s(4)! MATCH!
    --         - rp >= 1: F(0) = m*p*s(p-2) - m*(p-2)*s(p), add m*p*(2*s(p) - s(p+2) - s(p-2))
    --             = (2mp - mp + 2m)*s(p) - mp*s(p+2) = (mp + 2m)*s(p) - mp*s(p+2)! MATCH!
    --     CHECK induction step t -> t + 1 (adding j = rp + t, k = p + 2*t, tent = p*(m - t)):
    --       F(t) + p*(m - t)*(2*s(p + 2t) - s(p + 2t + 2) - s(p + 2t - 2))
    --       = q*s(p) + p*[(m - t)*s(p + 2t - 2) - (m - t + 1)*s(p + 2t) + (m - t)*(2*s(p + 2t) - s(p + 2t + 2) - s(p + 2t - 2))]
    --       = q*s(p) + p*[(m - t - 1)*s(p + 2t) - (m - t)*s(p + 2t + 2)]!! EXACT MATCH!!
    have hprefix_hi : ∀ t, 1 ≤ t -> t ≤ m ->
        sumStep2 k0 ((n - m - k0) / 2 + t) (fun k => tentCoeff m n k * diff2 s k) =
          ((n : Int) + (m : Int)) * s (n - m) +
          ((n : Int) - (m : Int)) *
            (((m : Int) - (t : Int)) * s (n - m + 2 * (t - 1)) -
             ((m : Int) - (t : Int) + 1) * s (n - m + 2 * t)) := by
      intro t ht1 htm
      induction t with
      | zero => omega
      | succ u ihu =>
        cases u with
        | zero =>
          have hidx : (n - m - k0) / 2 + 1 = ((n - m - k0) / 2) + 1 := rfl
          simp only [sumStep2]
          rw [hprefix_lo ((n - m - k0) / 2) (Nat.le_refl _)]
          rw [htent_le ((n - m - k0) / 2) (Nat.le_refl _)]
          have hkeq : k0 + 2 * ((n - m - k0) / 2) = n - m := hpar.symm
          rw [hkeq]
          unfold diff2
          by_cases hrp0 : (n - m - k0) / 2 = 0
          · simp only [hrp0, ite_true, Int.zero_add]
            rcases hk0 with ⟨hodd, hk⟩ | ⟨heven, hk⟩ <;> subst hk
            · have hp1 : n - m = 1 := by omega
              rw [hp1]; simp; grind
            · have hp2 : n - m = 2 := by omega
              rw [hp2]; simp [hs0]; grind
          · have hpge3 : n - m ≥ 3 := by
              rcases hk0 with ⟨_, hk⟩ | ⟨_, hk⟩ <;> omega
            have hne1 : n - m ≠ 1 := by omega
            have hpred : k0 + 2 * ((n - m - k0) / 2 - 1) = n - m - 2 := by omega
            simp only [hrp0, ite_false, beq_false_of_ne hne1, Bool.false_eq_true, hpred]
            have hadd0 : n - m + 2 * (1 - 1) = n - m := by omega
            have hadd2 : n - m + 2 * 1 = n - m + 2 := by omega
            have hn1 : ((n - m : Nat) : Int) = (n : Int) - (m : Int) := by omega
            have hn2 : ((n - m - 2 : Nat) : Int) = (n : Int) - (m : Int) - 2 := by omega
            rw [hadd0, hadd2, hn1, hn2]
            clear hprefix_lo htent_le htent_ge hpar hcnt hparI hk0 ihu
            grind
        | succ u' =>
          have hstep_idx : (n - m - k0) / 2 + (u' + 2) = ((n - m - k0) / 2 + (u' + 1)) + 1 := by omega
          rw [hstep_idx, sumStep2, ihu (by omega) (by omega)]
          rw [htent_ge ((n - m - k0) / 2 + (u' + 1)) (by omega) (by omega)]
          have hkeq : k0 + 2 * ((n - m - k0) / 2 + (u' + 1)) = n - m + 2 * (u' + 1) := by omega
          rw [hkeq]
          unfold diff2
          have hne1 : n - m + 2 * (u' + 1) ≠ 1 := by omega
          have hsub2 : n - m + 2 * (u' + 1) - 2 = n - m + 2 * u' := by omega
          have hadd2 : n - m + 2 * (u' + 1) + 2 = n - m + 2 * (u' + 2) := by omega
          have hp1 : u' + 1 - 1 = u' := by omega
          have hp2 : u' + 2 - 1 = u' + 1 := by omega
          simp only [beq_false_of_ne hne1, Bool.false_eq_true, ite_false, hsub2, hadd2, hp1, hp2]
          grind
    have hfinal := hprefix_hi m hm (Nat.le_refl m)
    have hqeq : n - m + 2 * m = n + m := by omega
    rw [hqeq] at hfinal
    grind
  · -- (iii) Exact sharp constant sum: 6 * sum_{j=0}^{count-1} c_k * k = m * n * (n^2 - m^2)!
    rw [hcnt]
    -- Split into low sum (0..rp-1) and high sum (rp..rp+m-1):
    -- Low sum: 6 * sum_{j < r} m * (k0 + 2j)^2 = m * r * (6*k0^2 + 12*k0*(r-1) + 4*(r-1)*(2r-1))
    --   Check: = m * (k0 + 2r - 2) * ... even simpler, express directly in r!
    have hlow : ∀ r, r ≤ (n - m - k0) / 2 ->
        6 * sumStep2 k0 r (fun k => tentCoeff m n k * (k : Int)) =
          (m : Int) * (r : Int) *
            (6 * (k0 : Int) * (k0 : Int) + 12 * (k0 : Int) * ((r : Int) - 1) +
             4 * ((r : Int) - 1) * (2 * (r : Int) - 1)) := by
      intro r hr
      induction r with
      | zero => simp [sumStep2]
      | succ j ih =>
        simp only [sumStep2]
        rw [Int.mul_add, ih (by omega), htent_le j (by omega)]
        grind
    -- High sum for 0 <= t <= m:
    -- 6 * sumStep2 k0 (rp + t) (c_k * k)
    --   = 6 * sum_lo + p * t * (6*m*p + 6*m*(t-1) - 3*p*(t-1) - 2*(t-1)*(2t-1) ... )
    -- Even cleaner: write the exact closed cubic in t!
    -- Adding j = rp + u (0 <= u < m): k = p + 2u, tent = p*(m - u), term = 6*p*(m - u)*(p + 2u).
    -- Sum_{u=0}^{t-1} 6*(m - u)*(p + 2u) = t * [6*m*p + 3*(2*m - p)*(t - 1) - 2*(t - 1)*(2*t - 1)]!
    -- Check t = 1: 1 * [6*m*p] = 6*m*p!
    -- Check step u -> u+1:
    --   (u+1)[6mp + 3(2m-p)u - 2u(2u+1)] - u[6mp + 3(2m-p)(u-1) - 2(u-1)(2u-1)]
    --   = 6mp + 3(2m-p)(2u) - 2[u(2u+1)(u+1) - u(u-1)(2u-1)]
    --   = 6mp + 6(2m-p)u - 12u^2 = 6(m - u)(p + 2u)!! EXACT!!
    have hhi : ∀ t, t ≤ m ->
        6 * sumStep2 k0 ((n - m - k0) / 2 + t) (fun k => tentCoeff m n k * (k : Int)) =
          6 * sumStep2 k0 ((n - m - k0) / 2) (fun k => tentCoeff m n k * (k : Int)) +
          ((n : Int) - (m : Int)) * (t : Int) *
            (6 * (m : Int) * ((n : Int) - (m : Int)) +
             3 * (2 * (m : Int) - ((n : Int) - (m : Int))) * ((t : Int) - 1) -
             2 * ((t : Int) - 1) * (2 * (t : Int) - 1)) := by
      intro t ht
      induction t with
      | zero => simp
      | succ u ihu =>
        have hstep_idx : (n - m - k0) / 2 + (u + 1) = ((n - m - k0) / 2 + u) + 1 := by omega
        rw [hstep_idx, sumStep2, Int.mul_add, ihu (by omega)]
        rw [htent_ge ((n - m - k0) / 2 + u) (by omega) (by omega)]
        have hkeq : k0 + 2 * ((n - m - k0) / 2 + u) = n - m + 2 * u := by omega
        rw [hkeq]
        grind
    rw [hhi m (Nat.le_refl m), hlow ((n - m - k0) / 2) (Nat.le_refl _)]
    generalize hrp_def : (((n - m - k0) / 2 : Nat) : Int) = rp
    rw [hrp_def] at hparI
    have hN : (n : Int) = (m : Int) + (k0 : Int) + 2 * rp := by omega
    rw [hN]
    rcases hk0 with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · clear hhi hlow htent_le htent_ge hpar hcnt hparI hrp_def hN hm hmn
      grind
    · clear hhi hlow htent_le htent_ge hpar hcnt hparI hrp_def hN hm hmn
      grind
