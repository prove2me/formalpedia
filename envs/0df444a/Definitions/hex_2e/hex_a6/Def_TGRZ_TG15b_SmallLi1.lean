-- Prove2me | Definitions.hex_2e.hex_a6.Def_TGRZ_TG15b_SmallLi1
-- name    : TGRZ_TG15b_SmallLi1
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-11T09:06:11.382115+00:00
-- url     : https://prove2.me/theorems/2ea65e6c-e6ac-543f-a27a-707759acd7e5
-- title:
--   SmallLiouville chunk 0-34
-- statement:
--   SmallLiouville structural defs (omTD/lamB/Pt/Qt/walk/chkStep lemmas) plus kernel-certified boundaries and chunk lemmas c_0..c_34.

import Definitions.hex_8a.hex_07.Def_TGRZ_TG15a_LiouCore
import Mathlib

/-!
# `|∑_{n ≤ k} λ(n)/n| log(k + 1) ≤ 0.99` for `1 ≤ k ≤ 10⁵`, checked by the kernel

`λ(n) = (−1)^{Ω(n)}`, with `Ω(n)` computed by trial division (`omTD`, proved correct). The kernel walks
`n = 1, …, 10⁵` keeping `P(k) = ∑_{n ≤ k, λ(n) = 1} ⌊10¹²/n⌋` and `Q(k)` (the same for `λ(n) = −1`),
so that `|10¹² ∑_{n ≤ k} λ(n)/n − (P(k) − Q(k))| ≤ k`, and checks
`100 (|P(k) − Q(k)| + k) u ≤ 99·10¹⁸` at every `k`, where `log(k + 1) < u/10⁶` on the chunk (`chkStep`).
The state `(P, Q)` is certified at the 105 chunk boundaries.
-/

open Finset ArithmeticFunction

namespace TernaryGoldbach.Prelim.SmallLiou

open TernaryGoldbach.Prelim (lam)
open TernaryGoldbach.Prelim.Small (chkStep log_lt_of_chk)

/-! ### `Ω` by trial division -/

/-- `Ω(m)` by trial division from `d` (`d = 2` or odd), or `none` when out of fuel. -/

def omTD : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | f + 1, m, d =>
    if m < 2 then some 0
    else if m < d * d then some 1
    else if m % d = 0 then (omTD f (m / d) d).map (· + 1)
    else omTD f m (if d = 2 then 3 else d + 2)


theorem omTD_spec : ∀ (f m d k : ℕ), 2 ≤ d → (d = 2 ∨ d % 2 = 1) →
    (∀ p, p.Prime → p ∣ m → d ≤ p) → omTD f m d = some k → cardFactors m = k := by
  intro f
  induction f with
  | zero => intro m d k _ _ _ h; simp [omTD] at h
  | succ f ih =>
    intro m d k hd hodd hinv h
    rw [omTD] at h
    split_ifs at h with h1 h2 h3 h4
    · cases h
      interval_cases m <;> simp
    · cases h
      have hm2 : 2 ≤ m := by omega
      have hp : m.Prime := by
        by_contra hnp
        have hmf := Nat.minFac_prime (show m ≠ 1 by omega)
        have hle := hinv _ hmf (Nat.minFac_dvd m)
        have hsq := Nat.minFac_sq_le_self (by omega) hnp
        have : d * d ≤ m.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul hle hle
        omega
      exact cardFactors_apply_prime hp
    · obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.1 h
      have hdm : d ∣ m := Nat.dvd_of_mod_eq_zero h3
      have hdp : d.Prime := by
        rw [Nat.prime_def_minFac]
        refine ⟨hd, ?_⟩
        have hmf := Nat.minFac_prime (show d ≠ 1 by omega)
        have h1' := hinv _ hmf ((Nat.minFac_dvd d).trans hdm)
        have h2' := Nat.minFac_le (show 0 < d by omega)
        omega
      have hq : m / d ≠ 0 := by
        have := Nat.div_pos (Nat.le_of_dvd (by omega) hdm) (by omega : 0 < d); omega
      have ih' := ih (m / d) d k' hd hodd (fun p hp hpd => hinv p hp (hpd.trans (Nat.div_dvd_of_dvd hdm))) hk'
      rw [← Nat.mul_div_cancel' hdm, cardFactors_mul (by omega) hq, cardFactors_apply_prime hdp, ih']
      ring
    · refine ih m 3 k (by norm_num) (by norm_num) ?_ h
      intro p hp hpm
      have hdp := hinv p hp hpm
      have hne : p ≠ d := fun e => h3 (Nat.mod_eq_zero_of_dvd (e ▸ hpm))
      omega
    · have h5 : d % 2 = 1 := by
        rcases hodd with h5 | h5
        · exact absurd h5 h4
        · exact h5
      refine ih m (d + 2) k (by omega) (Or.inr (by omega)) ?_ h
      intro p hp hpm
      have hdp := hinv p hp hpm
      have hne : p ≠ d := fun e => h3 (Nat.mod_eq_zero_of_dvd (e ▸ hpm))
      by_contra hlt
      have hp1 : p = d + 1 := by omega
      have hev : 2 ∣ p := by omega
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hev
      omega

/-- `λ(n) = 1` (`true`) or `−1` (`false`), by trial division. -/

def lamB (n : ℕ) : Option Bool := (omTD (n + 1) n 2).map (fun k => k % 2 == 0)


theorem lamB_spec {n : ℕ} (hn : 1 ≤ n) {b : Bool} (h : lamB n = some b) :
    lam n = if b then 1 else -1 := by
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
  have hΩ := omTD_spec _ n 2 k le_rfl (Or.inl rfl) (fun p hp _ => hp.two_le) hk
  have e : lam n = ((-1 : ℤ) ^ k : ℤ) := by
    rw [lam, intCoe_apply, liouville_apply (by omega), hΩ]
  rw [e]
  rcases Nat.even_or_odd k with he | ho
  · have : k % 2 = 0 := Nat.even_iff.1 he
    simp [this, he.neg_one_pow]
  · have : k % 2 = 1 := Nat.odd_iff.1 ho
    simp [this, ho.neg_one_pow]


theorem lam_eq_or {n : ℕ} (hn : 1 ≤ n) : lam n = 1 ∨ lam n = -1 := by
  rw [lam, intCoe_apply, liouville_apply (by omega)]
  rcases neg_one_pow_eq_or ℤ (cardFactors n) with h | h <;> simp [h]

/-! ### The walk -/

/-- `P(k) = ∑_{n ≤ k, λ(n) = 1} ⌊10¹²/n⌋`. -/

noncomputable def Pt (k : ℕ) : ℕ := ∑ m ∈ Icc 1 k, if lam m = 1 then 1000000000000 / m else 0

/-- `Q(k) = ∑_{n ≤ k, λ(n) ≠ 1} ⌊10¹²/n⌋`. -/

noncomputable def Qt (k : ℕ) : ℕ := ∑ m ∈ Icc 1 k, if lam m = 1 then 0 else 1000000000000 / m


theorem Pt_succ (k : ℕ) : Pt (k + 1) = Pt k + if lam (k + 1) = 1 then 1000000000000 / (k + 1) else 0 := by
  rw [Pt, Pt, sum_Icc_succ_top (by omega)]


theorem Qt_succ (k : ℕ) : Qt (k + 1) = Qt k + if lam (k + 1) = 1 then 0 else 1000000000000 / (k + 1) := by
  rw [Qt, Qt, sum_Icc_succ_top (by omega)]

/-- Processes `n + 1, …, n + len` from the state `(P, Q)` at `n`, checking each `k`. -/

def walk (u : ℕ) : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | _, P, Q, 0 => some (P, Q)
  | n, P, Q, len + 1 =>
    match lamB (n + 1) with
    | none => none
    | some b =>
      if 100 * (((if b then P + 1000000000000 / (n + 1) else P) - (if b then Q else Q + 1000000000000 / (n + 1))) +
          ((if b then Q else Q + 1000000000000 / (n + 1)) - (if b then P + 1000000000000 / (n + 1) else P)) +
          (n + 1)) * u ≤ 99 * 10 ^ 18 then
        walk u (n + 1) (if b then P + 1000000000000 / (n + 1) else P)
          (if b then Q else Q + 1000000000000 / (n + 1)) len
      else none


theorem walk_spec (u : ℕ) : ∀ (len n : ℕ) (r : ℕ × ℕ), walk u n (Pt n) (Qt n) len = some r →
    r = (Pt (n + len), Qt (n + len)) ∧ ∀ k, n < k → k ≤ n + len →
      100 * ((Pt k - Qt k) + (Qt k - Pt k) + k) * u ≤ 99 * 10 ^ 18 := by
  intro len
  induction len with
  | zero => intro n r h; simp only [walk, Option.some.injEq] at h; exact ⟨h.symm, fun k h1 h2 => by omega⟩
  | succ len ih =>
    intro n r h
    rw [walk] at h
    rcases hb : lamB (n + 1) with _ | b
    · rw [hb] at h; simp at h
    rw [hb] at h
    simp only at h
    have hl := lamB_spec (by omega) hb
    have hP : Pt (n + 1) = if b then Pt n + 1000000000000 / (n + 1) else Pt n := by
      rw [Pt_succ]; cases b <;> simp [hl]; norm_num
    have hQ : Qt (n + 1) = if b then Qt n else Qt n + 1000000000000 / (n + 1) := by
      rw [Qt_succ]; cases b <;> simp [hl]; norm_num
    rw [← hP, ← hQ] at h
    split_ifs at h with hc
    obtain ⟨h1, h2⟩ := ih (n + 1) r h
    refine ⟨by rw [h1, show n + 1 + len = n + (len + 1) by omega], fun k hk1 hk2 => ?_⟩
    rcases Nat.eq_or_lt_of_le (show n + 1 ≤ k by omega) with e | e
    · rw [← e]; exact hc
    · exact h2 k e (by omega)

/-- `|10¹² ∑_{n ≤ k} λ(n)/n − (P(k) − Q(k))| ≤ k`. -/

theorem sum_approx (k : ℕ) :
    |1000000000000 * ∑ n ∈ Icc 1 k, lam n / n - ((Pt k : ℝ) - Qt k)| ≤ (k : ℝ) := by
  induction k with
  | zero => simp [Pt, Qt]
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega), Pt_succ, Qt_succ]
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hf1 : (((1000000000000 / (k + 1) : ℕ) : ℝ)) ≤ 1000000000000 / ((k : ℝ) + 1) := by
      have := Nat.cast_div_le (α := ℝ) (m := 1000000000000) (n := k + 1)
      push_cast at this; exact this
    have hf2 : 1000000000000 / ((k : ℝ) + 1) < (((1000000000000 / (k + 1) : ℕ) : ℝ)) + 1 := by
      rw [div_lt_iff₀ hk]
      have h2 := Nat.lt_mul_div_succ 1000000000000 (show 0 < k + 1 by omega)
      have := (Nat.cast_lt (α := ℝ)).2 h2
      push_cast at this
      linarith
    rcases lam_eq_or (show 1 ≤ k + 1 by omega) with hl | hl
    · rw [hl, ite_eq_left rfl, ite_eq_left rfl]
      rw [abs_le] at ih ⊢
      push_cast
      have e : (1000000000000 : ℝ) * (1 / ((k : ℝ) + 1)) = 1000000000000 / ((k : ℝ) + 1) := by ring
      constructor <;> linarith [ih.1, ih.2]
    · rw [hl, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
      rw [abs_le] at ih ⊢
      push_cast
      have e : (1000000000000 : ℝ) * (-1 / ((k : ℝ) + 1)) = -(1000000000000 / ((k : ℝ) + 1)) := by ring
      constructor <;> linarith [ih.1, ih.2]


theorem natAbs_cast (a b : ℕ) : (((a - b) + (b - a) : ℕ) : ℝ) = |(a : ℝ) - b| := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (by
      have : (a : ℝ) ≤ b := by exact_mod_cast h
      linarith)]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by
      have : (b : ℝ) ≤ a := by exact_mod_cast h
      linarith)]

/-- The bound at `k` from the check at `k`. -/

theorem bound_of_chk {k u B : ℕ} (hk : 1 ≤ k) (hkB : k + 1 ≤ B)
    (hc : 100 * ((Pt k - Qt k) + (Qt k - Pt k) + k) * u ≤ 99 * 10 ^ 18)
    (hu : chkStep u (10 ^ 6) 1 B = true) :
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 := by
  have hlB := log_lt_of_chk (by norm_num) (by omega) hu
  push_cast at hlB
  have hl : Real.log ((k : ℝ) + 1) ≤ Real.log B :=
    Real.log_le_log (by positivity) (by exact_mod_cast hkB)
  have hl0 : 0 ≤ Real.log ((k : ℝ) + 1) := by
    have h : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact Real.log_nonneg (by linarith)
  have ha := sum_approx k
  have hc' : (100 : ℝ) * ((((Pt k - Qt k) + (Qt k - Pt k) : ℕ) : ℝ) + k) * u ≤ 99 * 10 ^ 18 := by
    exact_mod_cast hc
  rw [natAbs_cast] at hc'
  set S := ∑ n ∈ Icc 1 k, lam n / n
  have hS : |S| * 10 ^ 12 ≤ |(Pt k : ℝ) - Qt k| + k := by
    have := abs_sub_abs_le_abs_sub (1000000000000 * S) ((Pt k : ℝ) - Qt k)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1000000000000)] at this
    linarith
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have h1 : |S| * Real.log ((k : ℝ) + 1) ≤ |S| * ((u : ℝ) / 10 ^ 6) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have h2 : |S| * ((u : ℝ) / 10 ^ 6) ≤ (|(Pt k : ℝ) - Qt k| + k) / 10 ^ 12 * ((u : ℝ) / 10 ^ 6) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [le_div_iff₀ (by norm_num)]; exact hS
  have h3 : (|(Pt k : ℝ) - Qt k| + k) / 10 ^ 12 * ((u : ℝ) / 10 ^ 6) ≤ 0.99 := by
    have e : (|(Pt k : ℝ) - Qt k| + k) / 10 ^ 12 * ((u : ℝ) / 10 ^ 6) =
        100 * (|(Pt k : ℝ) - Qt k| + k) * u / (100 * 10 ^ 18) := by ring
    rw [e, div_le_iff₀ (by norm_num)]; linarith
  linarith

/-- One chunk: from the state at `n₀` to the state at `n₁`, with the check on `(n₀, n₁]`. -/

theorem chunk_ok {n₀ n₁ P₀ Q₀ P₁ Q₁ u : ℕ} (hw : walk u n₀ P₀ Q₀ (n₁ - n₀) = some (P₁, Q₁))
    (hu : chkStep u (10 ^ 6) 1 (n₁ + 1) = true) (h01 : n₀ ≤ n₁) (hs : Pt n₀ = P₀ ∧ Qt n₀ = Q₀) :
    (Pt n₁ = P₁ ∧ Qt n₁ = Q₁) ∧ ∀ k, n₀ < k → k ≤ n₁ →
      |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 := by
  rw [← hs.1, ← hs.2] at hw
  obtain ⟨h1, h2⟩ := walk_spec u _ _ _ hw
  rw [show n₀ + (n₁ - n₀) = n₁ by omega] at h1 h2
  simp only [Prod.mk.injEq] at h1
  exact ⟨⟨h1.1.symm, h1.2.symm⟩, fun k hk1 hk2 =>
    bound_of_chk (by omega) (by omega) (h2 k hk1 hk2) hu⟩


theorem w_0 : walk 693148 0 0 0 1 = some (1000000000000, 0) := by decide +kernel

theorem u_0 : chkStep 693148 (10 ^ 6) 1 2 = true := by decide +kernel

theorem w_1 : walk 1945911 1 1000000000000 0 5 = some (1416666666666, 1033333333333) := by decide +kernel

theorem u_1 : chkStep 1945911 (10 ^ 6) 1 7 = true := by decide +kernel

theorem w_2 : walk 2995733 6 1416666666666 1033333333333 13 = some (1828373015871, 1719366641268) := by decide +kernel

theorem u_2 : chkStep 2995733 (10 ^ 6) 1 20 = true := by decide +kernel

theorem w_3 : walk 4317489 19 1828373015871 1719366641268 55 = some (2477505067336, 2410517229857) := by decide +kernel

theorem u_3 : chkStep 4317489 (10 ^ 6) 1 75 = true := by decide +kernel

theorem w_4 : walk 6980077 74 2477505067336 2410517229857 1000 = some (3786133200820, 3770693215793) := by decide +kernel

theorem u_4 : chkStep 6980077 (10 ^ 6) 1 1075 = true := by decide +kernel

theorem w_5 : walk 7637717 1074 3786133200820 3770693215793 1000 = some (4116684851431, 4098006261995) := by decide +kernel

theorem u_5 : chkStep 7637717 (10 ^ 6) 1 2075 = true := by decide +kernel

theorem w_6 : walk 8031061 2074 4116684851431 4098006261995 1000 = some (4309788996379, 4298324236915) := by decide +kernel

theorem u_6 : chkStep 8031061 (10 ^ 6) 1 3075 = true := by decide +kernel

theorem w_7 : walk 8312627 3074 4309788996379 4298324236915 1000 = some (4448958589432, 4440760394837) := by decide +kernel

theorem u_7 : chkStep 8312627 (10 ^ 6) 1 4075 = true := by decide +kernel

theorem w_8 : walk 8532083 4074 4448958589432 4440760394837 1000 = some (4559288245479, 4549910695545) := by decide +kernel

theorem u_8 : chkStep 8532083 (10 ^ 6) 1 5075 = true := by decide +kernel

theorem w_9 : walk 8711938 5074 4559288245479 4549910695545 1000 = some (4649112566764, 4639958056690) := by decide +kernel

theorem u_9 : chkStep 8711938 (10 ^ 6) 1 6075 = true := by decide +kernel

theorem w_10 : walk 8864324 6074 4649112566764 4639958056690 1000 = some (4722345730546, 4719121980452) := by decide +kernel

theorem u_10 : chkStep 8864324 (10 ^ 6) 1 7075 = true := by decide +kernel

theorem w_11 : walk 8996529 7074 4722345730546 4719121980452 1000 = some (4792201999036, 4781479889320) := by decide +kernel

theorem u_11 : chkStep 8996529 (10 ^ 6) 1 8075 = true := by decide +kernel

theorem w_12 : walk 9113280 8074 4792201999036 4781479889320 1000 = some (4850174940652, 4840264281625) := by decide +kernel

theorem u_12 : chkStep 9113280 (10 ^ 6) 1 9075 = true := by decide +kernel

theorem w_13 : walk 9217813 9074 4850174940652 4840264281625 1000 = some (4899928051489, 4895050366783) := by decide +kernel

theorem u_13 : chkStep 9217813 (10 ^ 6) 1 10075 = true := by decide +kernel

theorem w_14 : walk 9312447 10074 4899928051489 4895050366783 1000 = some (4947131367342, 4942484739746) := by decide +kernel

theorem u_14 : chkStep 9312447 (10 ^ 6) 1 11075 = true := by decide +kernel

theorem w_15 : walk 9398893 11074 4947131367342 4942484739746 1000 = some (4991736503101, 4984330226063) := by decide +kernel

theorem u_15 : chkStep 9398893 (10 ^ 6) 1 12075 = true := by decide +kernel

theorem w_16 : walk 9478458 12074 4991736503101 4984330226063 1000 = some (5031701251877, 5023933454246) := by decide +kernel

theorem u_16 : chkStep 9478458 (10 ^ 6) 1 13075 = true := by decide +kernel

theorem w_17 : walk 9552156 13074 5031701251877 5023933454246 1000 = some (5068690747338, 5060644839353) := by decide +kernel

theorem u_17 : chkStep 9552156 (10 ^ 6) 1 14075 = true := by decide +kernel

theorem w_18 : walk 9620794 14074 5068690747338 5060644839353 1000 = some (5101973604045, 5096001907285) := by decide +kernel

theorem u_18 : chkStep 9620794 (10 ^ 6) 1 15075 = true := by decide +kernel

theorem w_19 : walk 9685022 15074 5101973604045 5096001907285 1000 = some (5132156739422, 5130048362262) := by decide +kernel

theorem u_19 : chkStep 9685022 (10 ^ 6) 1 16075 = true := by decide +kernel

theorem w_20 : walk 9745372 16074 5132156739422 5130048362262 1000 = some (5162575144609, 5159981913587) := by decide +kernel

theorem u_20 : chkStep 9745372 (10 ^ 6) 1 17075 = true := by decide +kernel

theorem w_21 : walk 9802286 17074 5162575144609 5159981913587 1000 = some (5191559891520, 5187913148863) := by decide +kernel

theorem u_21 : chkStep 9802286 (10 ^ 6) 1 18075 = true := by decide +kernel

theorem w_22 : walk 9856135 18074 5191559891520 5187913148863 1000 = some (5220186363161, 5213136936066) := by decide +kernel

theorem u_22 : chkStep 9856135 (10 ^ 6) 1 19075 = true := by decide +kernel

theorem w_23 : walk 9907232 19074 5220186363161 5213136936066 1000 = some (5245559241814, 5238862045318) := by decide +kernel

theorem u_23 : chkStep 9907232 (10 ^ 6) 1 20075 = true := by decide +kernel

theorem w_24 : walk 9955844 20074 5245559241814 5238862045318 1000 = some (5270401363267, 5262633349257) := by decide +kernel

theorem u_24 : chkStep 9955844 (10 ^ 6) 1 21075 = true := by decide +kernel

theorem w_25 : walk 10002202 21074 5270401363267 5262633349257 1000 = some (5292098974046, 5287295055345) := by decide +kernel

theorem u_25 : chkStep 10002202 (10 ^ 6) 1 22075 = true := by decide +kernel

theorem w_26 : walk 10046506 22074 5292098974046 5287295055345 1000 = some (5313905818360, 5309793226037) := by decide +kernel

theorem u_26 : chkStep 10046506 (10 ^ 6) 1 23075 = true := by decide +kernel

theorem w_27 : walk 10088930 23074 5313905818360 5309793226037 1000 = some (5334311877840, 5331812243416) := by decide +kernel

theorem u_27 : chkStep 10088930 (10 ^ 6) 1 24075 = true := by decide +kernel

theorem w_28 : walk 10129628 24074 5334311877840 5331812243416 1000 = some (5354810832011, 5352011493181) := by decide +kernel

theorem u_28 : chkStep 10129628 (10 ^ 6) 1 25075 = true := by decide +kernel

theorem w_29 : walk 10168733 25074 5354810832011 5352011493181 1000 = some (5374281191558, 5371647564906) := by decide +kernel

theorem u_29 : chkStep 10168733 (10 ^ 6) 1 26075 = true := by decide +kernel

theorem w_30 : walk 10206367 26074 5374281191558 5371647564906 1000 = some (5393251819111, 5390311437096) := by decide +kernel

theorem u_30 : chkStep 10206367 (10 ^ 6) 1 27075 = true := by decide +kernel

theorem w_31 : walk 10242636 27074 5393251819111 5390311437096 1000 = some (5411430367565, 5408402253677) := by decide +kernel

theorem u_31 : chkStep 10242636 (10 ^ 6) 1 28075 = true := by decide +kernel

theorem w_32 : walk 10277635 28074 5411430367565 5408402253677 1000 = some (5429420434689, 5425411996380) := by decide +kernel

theorem u_32 : chkStep 10277635 (10 ^ 6) 1 29075 = true := by decide +kernel

theorem w_33 : walk 10311451 29074 5429420434689 5425411996380 1000 = some (5446843094514, 5441805471354) := by decide +kernel

theorem u_33 : chkStep 10311451 (10 ^ 6) 1 30075 = true := by decide +kernel

theorem w_34 : walk 10344160 30074 5446843094514 5441805471354 1000 = some (5463781241090, 5457577234813) := by decide +kernel

theorem u_34 : chkStep 10344160 (10 ^ 6) 1 31075 = true := by decide +kernel

theorem s_0 : Pt 0 = 0 ∧ Qt 0 = 0 := by simp [Pt, Qt]


theorem c_0 : (Pt 1 = 1000000000000 ∧ Qt 1 = 0) ∧ ∀ k, 0 < k → k ≤ 1 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_0 u_0 (by norm_num) s_0

theorem c_1 : (Pt 6 = 1416666666666 ∧ Qt 6 = 1033333333333) ∧ ∀ k, 1 < k → k ≤ 6 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_1 u_1 (by norm_num) c_0.1

theorem c_2 : (Pt 19 = 1828373015871 ∧ Qt 19 = 1719366641268) ∧ ∀ k, 6 < k → k ≤ 19 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_2 u_2 (by norm_num) c_1.1

theorem c_3 : (Pt 74 = 2477505067336 ∧ Qt 74 = 2410517229857) ∧ ∀ k, 19 < k → k ≤ 74 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_3 u_3 (by norm_num) c_2.1

theorem c_4 : (Pt 1074 = 3786133200820 ∧ Qt 1074 = 3770693215793) ∧ ∀ k, 74 < k → k ≤ 1074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_4 u_4 (by norm_num) c_3.1

theorem c_5 : (Pt 2074 = 4116684851431 ∧ Qt 2074 = 4098006261995) ∧ ∀ k, 1074 < k → k ≤ 2074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_5 u_5 (by norm_num) c_4.1

theorem c_6 : (Pt 3074 = 4309788996379 ∧ Qt 3074 = 4298324236915) ∧ ∀ k, 2074 < k → k ≤ 3074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_6 u_6 (by norm_num) c_5.1

theorem c_7 : (Pt 4074 = 4448958589432 ∧ Qt 4074 = 4440760394837) ∧ ∀ k, 3074 < k → k ≤ 4074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_7 u_7 (by norm_num) c_6.1

theorem c_8 : (Pt 5074 = 4559288245479 ∧ Qt 5074 = 4549910695545) ∧ ∀ k, 4074 < k → k ≤ 5074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_8 u_8 (by norm_num) c_7.1

theorem c_9 : (Pt 6074 = 4649112566764 ∧ Qt 6074 = 4639958056690) ∧ ∀ k, 5074 < k → k ≤ 6074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_9 u_9 (by norm_num) c_8.1

theorem c_10 : (Pt 7074 = 4722345730546 ∧ Qt 7074 = 4719121980452) ∧ ∀ k, 6074 < k → k ≤ 7074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_10 u_10 (by norm_num) c_9.1

theorem c_11 : (Pt 8074 = 4792201999036 ∧ Qt 8074 = 4781479889320) ∧ ∀ k, 7074 < k → k ≤ 8074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_11 u_11 (by norm_num) c_10.1

theorem c_12 : (Pt 9074 = 4850174940652 ∧ Qt 9074 = 4840264281625) ∧ ∀ k, 8074 < k → k ≤ 9074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_12 u_12 (by norm_num) c_11.1

theorem c_13 : (Pt 10074 = 4899928051489 ∧ Qt 10074 = 4895050366783) ∧ ∀ k, 9074 < k → k ≤ 10074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_13 u_13 (by norm_num) c_12.1

theorem c_14 : (Pt 11074 = 4947131367342 ∧ Qt 11074 = 4942484739746) ∧ ∀ k, 10074 < k → k ≤ 11074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_14 u_14 (by norm_num) c_13.1

theorem c_15 : (Pt 12074 = 4991736503101 ∧ Qt 12074 = 4984330226063) ∧ ∀ k, 11074 < k → k ≤ 12074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_15 u_15 (by norm_num) c_14.1

theorem c_16 : (Pt 13074 = 5031701251877 ∧ Qt 13074 = 5023933454246) ∧ ∀ k, 12074 < k → k ≤ 13074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_16 u_16 (by norm_num) c_15.1

theorem c_17 : (Pt 14074 = 5068690747338 ∧ Qt 14074 = 5060644839353) ∧ ∀ k, 13074 < k → k ≤ 14074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_17 u_17 (by norm_num) c_16.1

theorem c_18 : (Pt 15074 = 5101973604045 ∧ Qt 15074 = 5096001907285) ∧ ∀ k, 14074 < k → k ≤ 15074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_18 u_18 (by norm_num) c_17.1

theorem c_19 : (Pt 16074 = 5132156739422 ∧ Qt 16074 = 5130048362262) ∧ ∀ k, 15074 < k → k ≤ 16074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_19 u_19 (by norm_num) c_18.1

theorem c_20 : (Pt 17074 = 5162575144609 ∧ Qt 17074 = 5159981913587) ∧ ∀ k, 16074 < k → k ≤ 17074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_20 u_20 (by norm_num) c_19.1

theorem c_21 : (Pt 18074 = 5191559891520 ∧ Qt 18074 = 5187913148863) ∧ ∀ k, 17074 < k → k ≤ 18074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_21 u_21 (by norm_num) c_20.1

theorem c_22 : (Pt 19074 = 5220186363161 ∧ Qt 19074 = 5213136936066) ∧ ∀ k, 18074 < k → k ≤ 19074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_22 u_22 (by norm_num) c_21.1

theorem c_23 : (Pt 20074 = 5245559241814 ∧ Qt 20074 = 5238862045318) ∧ ∀ k, 19074 < k → k ≤ 20074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_23 u_23 (by norm_num) c_22.1

theorem c_24 : (Pt 21074 = 5270401363267 ∧ Qt 21074 = 5262633349257) ∧ ∀ k, 20074 < k → k ≤ 21074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_24 u_24 (by norm_num) c_23.1

theorem c_25 : (Pt 22074 = 5292098974046 ∧ Qt 22074 = 5287295055345) ∧ ∀ k, 21074 < k → k ≤ 22074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_25 u_25 (by norm_num) c_24.1

theorem c_26 : (Pt 23074 = 5313905818360 ∧ Qt 23074 = 5309793226037) ∧ ∀ k, 22074 < k → k ≤ 23074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_26 u_26 (by norm_num) c_25.1

theorem c_27 : (Pt 24074 = 5334311877840 ∧ Qt 24074 = 5331812243416) ∧ ∀ k, 23074 < k → k ≤ 24074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_27 u_27 (by norm_num) c_26.1

theorem c_28 : (Pt 25074 = 5354810832011 ∧ Qt 25074 = 5352011493181) ∧ ∀ k, 24074 < k → k ≤ 25074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_28 u_28 (by norm_num) c_27.1

theorem c_29 : (Pt 26074 = 5374281191558 ∧ Qt 26074 = 5371647564906) ∧ ∀ k, 25074 < k → k ≤ 26074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_29 u_29 (by norm_num) c_28.1

theorem c_30 : (Pt 27074 = 5393251819111 ∧ Qt 27074 = 5390311437096) ∧ ∀ k, 26074 < k → k ≤ 27074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_30 u_30 (by norm_num) c_29.1

theorem c_31 : (Pt 28074 = 5411430367565 ∧ Qt 28074 = 5408402253677) ∧ ∀ k, 27074 < k → k ≤ 28074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_31 u_31 (by norm_num) c_30.1

theorem c_32 : (Pt 29074 = 5429420434689 ∧ Qt 29074 = 5425411996380) ∧ ∀ k, 28074 < k → k ≤ 29074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_32 u_32 (by norm_num) c_31.1

theorem c_33 : (Pt 30074 = 5446843094514 ∧ Qt 30074 = 5441805471354) ∧ ∀ k, 29074 < k → k ≤ 30074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_33 u_33 (by norm_num) c_32.1

theorem c_34 : (Pt 31074 = 5463781241090 ∧ Qt 31074 = 5457577234813) ∧ ∀ k, 30074 < k → k ≤ 31074 →
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 :=
  chunk_ok w_34 u_34 (by norm_num) c_33.1


