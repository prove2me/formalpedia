-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.aczel_all_N_lorentzian_cone_sos
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:19:31.518998+00:00
-- url     : https://prove2.me/submissions/ad114bb7-3aa7-4daf-a940-a765b08e7aeb

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution (a b : Nat → Int) (a₀ b₀ : Int) (N : Nat)
    (ha_cone : sum1 (fun i => a i ^ 2) N ≤ a₀ ^ 2) :
    let A₂ := sum1 (fun i => a i ^ 2) N;
    let B₂ := sum1 (fun i => b i ^ 2) N;
    let AB := sum1 (fun i => a i * b i) N;
    A₂ * ((a₀ * b₀ - AB) ^ 2 - (a₀ ^ 2 - A₂) * (b₀ ^ 2 - B₂))
      = (b₀ * A₂ - a₀ * AB) ^ 2 + (a₀ ^ 2 - A₂) * sumPairs (fun i j => (a i * b j - a j * b i) ^ 2) N ∧
    0 ≤ A₂ * ((a₀ * b₀ - AB) ^ 2 - (a₀ ^ 2 - A₂) * (b₀ ^ 2 - B₂)) ∧
    (0 ≤ a₀ → 0 ≤ b₀ → B₂ ≤ b₀ ^ 2 → AB ≤ a₀ * b₀) := by
  have sq : ∀ t : Int, 0 ≤ t ^ 2 := by
    intro t
    have e : t ^ 2 = t * t := by grind
    rw [e]
    rcases Int.le_total 0 t with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have sqz : ∀ t : Int, t ^ 2 = 0 → t = 0 := by
    intro t h
    have e : t * t = 0 := by grind
    rcases Int.mul_eq_zero.mp e with h | h <;> exact h
  have pz : ∀ p t : Int, 0 < p → p * t ^ 2 = 0 → t = 0 := by
    intro p t hp h
    rcases Int.mul_eq_zero.mp h with h | h
    · omega
    · exact sqz t h
  have aux : ∀ (α β : Int) (n : Nat), sum1 (fun i => (a i * β - α * b i) ^ 2) n
      = β ^ 2 * sum1 (fun i => a i ^ 2) n + α ^ 2 * sum1 (fun i => b i ^ 2) n - 2 * α * β * sum1 (fun i => a i * b i) n := by
    intro α β n
    induction n with
    | zero => simp [sum1]
    | succ n ih =>
      simp only [sum1]
      rw [ih]
      grind
  have hs : ∀ (f : Nat → Int) (n : Nat), (∀ k, 1 ≤ k → k ≤ n → 0 ≤ f k) → 0 ≤ sum1 f n := by
    intro f n
    induction n with
    | zero => intro _; simp [sum1]
    | succ n ih =>
      intro h
      simp only [sum1]
      have := ih (fun k h1 h2 => h k h1 (by omega))
      have := h (n + 1) (by omega) (Nat.le_refl _)
      omega
  have hsp : ∀ (g : Nat → Nat → Int) (n : Nat), (∀ i j, 0 ≤ g i j) → 0 ≤ sumPairs g n := by
    intro g n hg
    induction n with
    | zero => simp [sumPairs]
    | succ n ih =>
      simp only [sumPairs]
      have := hs (fun i => g i (n + 1)) n (fun k _ _ => hg k (n + 1))
      omega
  have key : ∀ n, sum1 (fun i => a i ^ 2) n * sum1 (fun i => b i ^ 2) n - (sum1 (fun i => a i * b i) n) ^ 2
      = sumPairs (fun i j => (a i * b j - a j * b i) ^ 2) n := by
    intro n
    induction n with
    | zero => simp [sum1, sumPairs]
    | succ n ih =>
      simp only [sum1, sumPairs]
      rw [aux, ← ih]
      grind
  have lag : (sum1 (fun i => a i * b i) N) ^ 2 ≤ sum1 (fun i => a i ^ 2) N * sum1 (fun i => b i ^ 2) N := by
    have := key N
    have := hsp (fun i j => (a i * b j - a j * b i) ^ 2) N (fun i j => sq _)
    omega
  have hA : 0 ≤ sum1 (fun i => a i ^ 2) N := hs _ N (fun k _ _ => sq _)
  have hB : 0 ≤ sum1 (fun i => b i ^ 2) N := hs _ N (fun k _ _ => sq _)
  have hk := key N
  have hsp0 := hsp (fun i j => (a i * b j - a j * b i) ^ 2) N (fun i j => sq _)
  intro A₂ B₂ AB
  simp only [A₂, B₂, AB]
  generalize sumPairs (fun i j => (a i * b j - a j * b i) ^ 2) N = P at *
  generalize sum1 (fun i => a i ^ 2) N = A at *
  generalize sum1 (fun i => b i ^ 2) N = B at *
  generalize sum1 (fun i => a i * b i) N = C at *
  have idt : A * ((a₀ * b₀ - C) ^ 2 - (a₀ ^ 2 - A) * (b₀ ^ 2 - B))
      = (b₀ * A - a₀ * C) ^ 2 + (a₀ ^ 2 - A) * P := by rw [← hk]; grind
  have t1 := sq (b₀ * A - a₀ * C)
  have t2 := Int.mul_nonneg (by omega : (0:Int) ≤ a₀ ^ 2 - A) hsp0
  refine ⟨idt, by omega, fun ha0 hb0 hBb => ?_⟩
  have m1 : A * B ≤ a₀ ^ 2 * B := Int.mul_le_mul_of_nonneg_right ha_cone hB
  have m2 : a₀ ^ 2 * B ≤ a₀ ^ 2 * b₀ ^ 2 := Int.mul_le_mul_of_nonneg_left hBb (sq a₀)
  have e : a₀ ^ 2 * b₀ ^ 2 = (a₀ * b₀) ^ 2 := by grind
  have hP0 : 0 ≤ a₀ * b₀ := Int.mul_nonneg ha0 hb0
  rcases Int.lt_or_le (a₀ * b₀) C with hc | hc
  · have h1 := Int.mul_pos (by omega : (0:Int) < C - a₀ * b₀) (by omega : (0:Int) < C + a₀ * b₀)
    have e2 : (C - a₀ * b₀) * (C + a₀ * b₀) = C ^ 2 - (a₀ * b₀) ^ 2 := by grind
    omega
  · exact hc
