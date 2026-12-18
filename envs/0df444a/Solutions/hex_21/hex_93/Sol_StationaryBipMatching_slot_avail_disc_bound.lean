-- Prove2me | solution 1 for StationaryBipMatching.slot_avail_disc_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:32:50.983869+00:00
-- url     : https://prove2.me/submissions/fec0b698-824a-446f-b76f-c7d9de828ce7

import Definitions.hex_bf.hex_97.Def_StationaryBipMatching_CMPSlot

open scoped Classical
open Finset

namespace T3A

/-- prepend a state to a path -/
def pcons {X : Type*} (a : X) (ξ : ℕ → X) : ℕ → X
  | 0 => a
  | t+1 => ξ t

/-- kernel operator -/
noncomputable def Top {X : Type*} [Fintype X] (K : X → X → ℝ) (g : X → ℝ) (x : X) : ℝ :=
  ∑ x', K x x' * g x'

/-- path expectation over `n` steps -/
noncomputable def PS {X : Type*} [Fintype X] (K : X → X → ℝ) : ℕ → X → ((ℕ → X) → ℝ) → ℝ
  | 0, x0, Φ => Φ (fun _ => x0)
  | n+1, x0, Φ => ∑ x', K x0 x' * PS K n x' (fun ξ => Φ (pcons x0 ξ))

section PSlemmas
variable {X : Type*} [Fintype X] (K : X → X → ℝ)

theorem PS_add (n : ℕ) : ∀ (x0 : X) (Φ Ψ : (ℕ → X) → ℝ),
    PS K n x0 (fun ξ => Φ ξ + Ψ ξ) = PS K n x0 Φ + PS K n x0 Ψ := by
  induction n with
  | zero => intro x0 Φ Ψ; rfl
  | succ n ih =>
    intro x0 Φ Ψ
    simp only [PS]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [ih x' (fun ξ => Φ (pcons x0 ξ)) (fun ξ => Ψ (pcons x0 ξ))]; ring

theorem PS_mul_left (n : ℕ) : ∀ (x0 : X) (c : ℝ) (Φ : (ℕ → X) → ℝ),
    PS K n x0 (fun ξ => c * Φ ξ) = c * PS K n x0 Φ := by
  induction n with
  | zero => intro x0 c Φ; rfl
  | succ n ih =>
    intro x0 c Φ
    simp only [PS]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [ih x' c (fun ξ => Φ (pcons x0 ξ))]; ring

theorem PS_zero (n : ℕ) : ∀ (x0 : X), PS K n x0 (fun _ => 0) = 0 := by
  intro x0
  have := PS_mul_left K n x0 0 (fun _ => 0)
  simpa using this

theorem PS_sum {ι : Type*} (s : Finset ι) (n : ℕ) (x0 : X) (Φ : ι → (ℕ → X) → ℝ) :
    PS K n x0 (fun ξ => ∑ a ∈ s, Φ a ξ) = ∑ a ∈ s, PS K n x0 (Φ a) := by
  induction s using Finset.induction_on with
  | empty => simpa using PS_zero K n x0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [PS_add, ih]

theorem PS_sub (n : ℕ) (x0 : X) (Φ Ψ : (ℕ → X) → ℝ) :
    PS K n x0 (fun ξ => Φ ξ - Ψ ξ) = PS K n x0 Φ - PS K n x0 Ψ := by
  have h1 := PS_add K n x0 Φ (fun ξ => (-1) * Ψ ξ)
  rw [PS_mul_left] at h1
  have : (fun ξ => Φ ξ - Ψ ξ) = (fun ξ => Φ ξ + (-1) * Ψ ξ) := by funext ξ; ring
  rw [this, h1]; ring

theorem PS_mono (hK : ∀ x x', 0 ≤ K x x') (n : ℕ) : ∀ (x0 : X) (Φ Ψ : (ℕ → X) → ℝ),
    (∀ ξ, Φ ξ ≤ Ψ ξ) → PS K n x0 Φ ≤ PS K n x0 Ψ := by
  induction n with
  | zero => intro x0 Φ Ψ h; exact h _
  | succ n ih =>
    intro x0 Φ Ψ h
    simp only [PS]
    refine Finset.sum_le_sum fun x' _ => ?_
    exact mul_le_mul_of_nonneg_left (ih x' _ _ fun ξ => h _) (hK x0 x')

theorem PS_start (n : ℕ) (x0 : X) (f : X → ℝ) (Φ : (ℕ → X) → ℝ) :
    PS K n x0 (fun ξ => f (ξ 0) * Φ ξ) = f x0 * PS K n x0 Φ := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [PS]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    have := PS_mul_left K n x' (f x0) (fun ξ => Φ (pcons x0 ξ))
    simp only [pcons] at this ⊢
    rw [this]; ring

theorem PS_eval (n : ℕ) : ∀ (x0 : X) (g : X → ℝ),
    PS K n x0 (fun ξ => g (ξ n)) = (Top K)^[n] g x0 := by
  induction n with
  | zero => intro x0 g; rfl
  | succ n ih =>
    intro x0 g
    rw [Function.iterate_succ_apply']
    simp only [PS, Top]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [← ih x' g]; rfl

theorem PS_two (t : ℕ) : ∀ (n : ℕ) (x0 : X) (f g : X → ℝ), t ≤ n →
    PS K n x0 (fun ξ => f (ξ t) * g (ξ n)) =
      (Top K)^[t] (fun x => f x * (Top K)^[n - t] g x) x0 := by
  induction t with
  | zero =>
    intro n x0 f g _
    rw [PS_start K n x0 f (fun ξ => g (ξ n)), PS_eval]; rfl
  | succ t ih =>
    intro n x0 f g htn
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [Function.iterate_succ_apply']
    simp only [PS, Top]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [show n' + 1 - (t + 1) = n' - t by omega, ← ih n' x' f g (by omega)]
    rfl

theorem PS_const (hK : ∀ x, ∑ x', K x x' = 1) (n : ℕ) : ∀ (x0 : X) (c : ℝ),
    PS K n x0 (fun _ => c) = c := by
  induction n with
  | zero => intro x0 c; rfl
  | succ n ih =>
    intro x0 c
    simp only [PS]
    simp only [ih, ← Finset.sum_mul, hK, one_mul]

end PSlemmas

section Toplemmas
variable {X : Type*} [Fintype X] (K : X → X → ℝ)

theorem Top_affine (hK : ∀ x, ∑ x', K x x' = 1) {ι : Type*} (s : Finset ι) (c0 : ℝ)
    (c : ι → ℝ) (g : ι → X → ℝ) (x : X) :
    Top K (fun a => c0 + ∑ j ∈ s, c j * g j a) x = c0 + ∑ j ∈ s, c j * Top K (g j) x := by
  simp only [Top, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [← Finset.sum_mul, hK, one_mul, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun x' _ => ?_
  ring

theorem Top_iter_affine (hK : ∀ x, ∑ x', K x x' = 1) {ι : Type*} (s : Finset ι) (c0 : ℝ)
    (c : ι → ℝ) (n : ℕ) : ∀ (g : ι → X → ℝ) (x : X),
    (Top K)^[n] (fun a => c0 + ∑ j ∈ s, c j * g j a) x =
      c0 + ∑ j ∈ s, c j * (Top K)^[n] (g j) x := by
  induction n with
  | zero => intro g x; rfl
  | succ n ih =>
    intro g x
    rw [Function.iterate_succ_apply]
    have : Top K (fun a => c0 + ∑ j ∈ s, c j * g j a) =
        (fun a => c0 + ∑ j ∈ s, c j * Top K (g j) a) := by
      funext a; exact Top_affine K hK s c0 c g a
    rw [this, ih]
    simp only [Function.iterate_succ_apply]

end Toplemmas

/-- flip kernel row sums -/
theorem flipProb_sum (p q : ℝ) (b : Bool) : ∑ b', StationaryBipMatching.flipProb p q b b' = 1 := by
  cases b <;> simp [StationaryBipMatching.flipProb]

theorem flipProb_nonneg {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (b b' : Bool) : 0 ≤ StationaryBipMatching.flipProb p q b b' := by
  cases b <;> cases b' <;> simp [StationaryBipMatching.flipProb] <;> linarith

/-- sum over configurations of a product of slot factors -/
theorem sum_prod_slots {m L : ℕ} (g : Fin m → Fin L → Bool → ℝ) :
    ∑ z : Fin m → Fin L → Bool, ∏ i, ∏ l, g i l (z i l) = ∏ i, ∏ l, ∑ b, g i l b := by
  calc ∑ z : Fin m → Fin L → Bool, ∏ i, ∏ l, g i l (z i l)
      = ∏ i, ∑ zi : Fin L → Bool, ∏ l, g i l (zi l) :=
        (Fintype.prod_sum (fun i (zi : Fin L → Bool) => ∏ l, g i l (zi l))).symm
    _ = ∏ i, ∏ l, ∑ b, g i l b :=
        Finset.prod_congr rfl fun i _ => (Fintype.prod_sum (fun l b => g i l b)).symm

end T3A


open scoped Classical
open Finset

namespace T3A
open StationaryBipMatching

/-- backward value of one binary slot along a path -/
noncomputable def BV {X : Type*} (p : ℝ) (κ : X → ℝ) : ℕ → (ℕ → X) → (Bool → ℝ) → Bool → ℝ
  | 0, _, φ, b => φ b
  | n+1, ξ, φ, b => ∑ b', flipProb p (κ (ξ 0)) b b' * BV p κ n (fun t => ξ (t+1)) φ b'

/-- indicator of the empty slot -/
def offI : Bool → ℝ := fun b => if b then 0 else 1

section BVsec
variable {X : Type*} (p : ℝ) (κ : X → ℝ)

theorem BV_one (n : ℕ) : ∀ (ξ : ℕ → X) (b : Bool), BV p κ n ξ (fun _ => 1) b = 1 := by
  induction n with
  | zero => intro ξ b; rfl
  | succ n ih =>
    intro ξ b
    simp only [BV, ih, mul_one]
    exact flipProb_sum _ _ b

theorem BV_succ_false (n : ℕ) (ξ : ℕ → X) (φ : Bool → ℝ) :
    BV p κ (n+1) ξ φ false = (1 - p) * BV p κ n (fun t => ξ (t+1)) φ false +
      p * BV p κ n (fun t => ξ (t+1)) φ true := by
  simp only [BV, Fintype.sum_bool, flipProb]; ring

theorem BV_succ_true (n : ℕ) (ξ : ℕ → X) (φ : Bool → ℝ) :
    BV p κ (n+1) ξ φ true = κ (ξ 0) * BV p κ n (fun t => ξ (t+1)) φ false +
      (1 - κ (ξ 0)) * BV p κ n (fun t => ξ (t+1)) φ true := by
  simp only [BV, Fintype.sum_bool, flipProb]; ring

/-- survival product -/
noncomputable def Qs (n : ℕ) (ξ : ℕ → X) : ℝ := ∏ m ∈ range n, (1 - κ (ξ m))

/-- last-fill sum -/
noncomputable def Ss (n : ℕ) (ξ : ℕ → X) : ℝ :=
  ∑ u ∈ range n, ∏ m ∈ Ico (n - u) n, (1 - κ (ξ m))

theorem Qs_succ (n : ℕ) (ξ : ℕ → X) :
    Qs κ (n+1) ξ = (1 - κ (ξ 0)) * Qs κ n (fun t => ξ (t+1)) := by
  simp only [Qs]; rw [Finset.prod_range_succ']; ring

theorem Ss_succ (n : ℕ) (ξ : ℕ → X) :
    Ss κ (n+1) ξ = Ss κ n (fun t => ξ (t+1)) + Qs κ n (fun t => ξ (t+1)) := by
  simp only [Ss, Qs]
  rw [Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun u hu => ?_
    have hu' := Finset.mem_range.mp hu
    rw [Finset.prod_Ico_eq_prod_range, Finset.prod_Ico_eq_prod_range]
    rw [show n + 1 - (n + 1 - u) = u by omega, show n - (n - u) = u by omega]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [show n + 1 - u + r = n - u + r + 1 by omega]
  · rw [Finset.prod_Ico_eq_prod_range, show n + 1 - (n + 1 - n) = n by omega,
      show n + 1 - n = 1 by omega]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [add_comm 1 r]

variable (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hk0 : ∀ x, 0 ≤ κ x) (hk1 : ∀ x, κ x ≤ 1)
include hp0 hp1 hk0 hk1
set_option linter.unusedSectionVars false

theorem Qs_nonneg (n : ℕ) (ξ : ℕ → X) : 0 ≤ Qs κ n ξ :=
  Finset.prod_nonneg fun m _ => by linarith [hk1 (ξ m)]

theorem Ss_nonneg (n : ℕ) (ξ : ℕ → X) : 0 ≤ Ss κ n ξ :=
  Finset.sum_nonneg fun u _ => Finset.prod_nonneg fun m _ => by linarith [hk1 (ξ m)]

theorem BV_off_bounds (n : ℕ) : ∀ ξ : ℕ → X,
    (0 ≤ BV p κ n ξ offI false ∧ BV p κ n ξ offI false ≤ 1) ∧
    (0 ≤ BV p κ n ξ offI true ∧ BV p κ n ξ offI true ≤ 1) ∧
    (1 - n * p) * p * Ss κ n ξ ≤ 1 - BV p κ n ξ offI false ∧
    Qs κ n ξ ≤ 1 - BV p κ n ξ offI true := by
  induction n with
  | zero =>
    intro ξ
    simp [BV, offI, Ss, Qs]
  | succ n ih =>
    intro ξ
    obtain ⟨⟨a0, a1⟩, ⟨c0, c1⟩, hE, hF⟩ := ih (fun t => ξ (t+1))
    rw [BV_succ_false, BV_succ_true, Ss_succ, Qs_succ]
    set a := BV p κ n (fun t => ξ (t+1)) offI false
    set c := BV p κ n (fun t => ξ (t+1)) offI true
    set S := Ss κ n (fun t => ξ (t+1))
    set Q := Qs κ n (fun t => ξ (t+1))
    have hS : 0 ≤ S := Ss_nonneg p κ hp0 hp1 hk0 hk1 n _
    have hQ : 0 ≤ Q := Qs_nonneg p κ hp0 hp1 hk0 hk1 n _
    have k0 := hk0 (ξ 0); have k1 := hk1 (ξ 0)
    refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩, ?_, ?_⟩
    · push_cast
      have e1 : (1 - p) * ((1 - n * p) * p * S) ≤ (1 - p) * (1 - a) :=
        mul_le_mul_of_nonneg_left hE (by linarith)
      have e2 : p * Q ≤ p * (1 - c) := mul_le_mul_of_nonneg_left hF hp0
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
      have e3 : 0 ≤ p * S * (n * p ^ 2) + (n + 1) * p ^ 2 * Q := by positivity
      nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left hF (by linarith : (0:ℝ) ≤ 1 - κ (ξ 0)),
        mul_nonneg k0 (by linarith : (0:ℝ) ≤ 1 - a)]

end BVsec

/-- `Π (1 + x) ≥ 1 + Σ x` for nonnegative `x`. -/
theorem one_add_sum_le_prod {ι : Type*} (s : Finset ι) (x : ι → ℝ) (hx : ∀ i ∈ s, 0 ≤ x i) :
    1 + ∑ i ∈ s, x i ≤ ∏ i ∈ s, (1 + x i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have ih' := ih fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hxa := hx a (Finset.mem_insert_self a s)
    have hs : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi => hx i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- linearized product lower bound -/
theorem prod_lower {ι : Type*} (s : Finset ι) (f B : ι → ℝ) (θ h : ℝ) (hθ : 0 ≤ θ)
    (hB : ∀ i ∈ s, 0 ≤ h * B i) (hf : ∀ i ∈ s, θ * (1 + h * B i) ≤ f i) :
    θ ^ s.card * (1 + h * ∑ i ∈ s, B i) ≤ ∏ i ∈ s, f i := by
  calc θ ^ s.card * (1 + h * ∑ i ∈ s, B i)
      = θ ^ s.card * (1 + ∑ i ∈ s, h * B i) := by rw [Finset.mul_sum]
    _ ≤ θ ^ s.card * ∏ i ∈ s, (1 + h * B i) :=
        mul_le_mul_of_nonneg_left (one_add_sum_le_prod s _ hB) (pow_nonneg hθ _)
    _ = ∏ i ∈ s, (θ * (1 + h * B i)) := by rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ ≤ ∏ i ∈ s, f i := Finset.prod_le_prod
        (fun i hi => mul_nonneg hθ (by linarith [hB i hi])) hf

/-- chord bound for `exp(-y)` -/
theorem exp_neg_le_chord {y M : ℝ} (hy : 0 ≤ y) (hyM : y ≤ M) :
    Real.exp (-y) ≤ 1 - expChord M * y := by
  rcases eq_or_lt_of_le (hy.trans hyM) with hM | hM
  · subst hM
    have : y = 0 := le_antisymm hyM hy
    subst this; simp [expChord]
  · have hMne : M ≠ 0 := ne_of_gt hM
    simp only [expChord, hMne, if_false]
    set t := y / M
    have ht0 : 0 ≤ t := div_nonneg hy hM.le
    have ht1 : t ≤ 1 := (div_le_one hM).mpr hyM
    have hc := convexOn_exp.2 (Set.mem_univ (-M)) (Set.mem_univ 0) ht0 (by linarith : 0 ≤ 1 - t)
      (by ring : t + (1 - t) = 1)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hc
    have hty : t * -M = -y := by simp only [t]; field_simp
    rw [hty] at hc
    have : (1 - Real.exp (-M)) / M * y = t * (1 - Real.exp (-M)) := by simp only [t]; ring
    rw [this]; linarith

/-- `(1-θ)² Σ_{u<N} u θ^u ≤ θ` -/
theorem geom_u_bound (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) (N : ℕ) :
    (1 - θ) ^ 2 * ∑ u ∈ range N, (u : ℝ) * θ ^ u ≤ θ := by
  have key : ∀ N : ℕ, (1 - θ) ^ 2 * ∑ u ∈ range N, (u : ℝ) * θ ^ u =
      θ - N * θ ^ N + (N - 1) * θ ^ (N + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring
  rw [key]
  rcases N with _ | n
  · simp; linarith
  · push_cast
    have : (n : ℝ) * θ ^ (n + 1 + 1) ≤ (n + 1) * θ ^ (n + 1) := by
      rw [pow_succ]
      have h1 : 0 ≤ θ ^ (n+1) := pow_nonneg hθ0 _
      have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith [mul_le_mul_of_nonneg_left hθ1 (mul_nonneg hn h1)]
    linarith

end T3A


open scoped Classical
open Finset

namespace T3A
open StationaryBipMatching

section Slot
variable {m k : ℕ} (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop) (L : ℕ) (h : ℝ)

noncomputable def pS (i : Fin m) : ℝ := h * lam i / (2 * L)

noncomputable def κS (i : Fin m) (x : Fin m → Fin L → Bool) : ℝ :=
  h * (mu i + cmpDepl gam E (slotCount x) i)

theorem topKernel_sum (x : Fin m → Fin L → Bool) : ∑ x', topKernel lam mu gam E L h x x' = 1 := by
  refine (sum_prod_slots (fun i l b' =>
    flipProb (h * lam i / (2 * L)) (h * cmpNu mu gam E i) (x i l) b')).trans ?_
  simp only [flipProb_sum, Finset.prod_const_one]

theorem botKernel_sum (x z : Fin m → Fin L → Bool) : ∑ z', botKernel lam mu gam E L h x z z' = 1 := by
  refine (sum_prod_slots (fun i l b' =>
    flipProb (h * lam i / (2 * L)) (h * (mu i + cmpDepl gam E (slotCount x) i)) (z i l) b')).trans ?_
  simp only [flipProb_sum, Finset.prod_const_one]

theorem slot_row_sum (σ : SlotCfg m L) :
    ∑ σ' : SlotCfg m L, topKernel lam mu gam E L h σ.1 σ'.1 * botKernel lam mu gam E L h σ.1 σ.2 σ'.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, botKernel_sum, mul_one, topKernel_sum]

theorem joint (n : ℕ) (G : (Fin m → Fin L → Bool) → ℝ) (φ : Fin m → Fin L → Bool → ℝ) :
    ∀ (x0 z0 : Fin m → Fin L → Bool),
    (slotStep lam mu gam E L h)^[n] (fun σ => G σ.1 * ∏ i, ∏ l, φ i l (σ.2 i l)) (x0, z0) =
      PS (topKernel lam mu gam E L h) n x0
        (fun ξ => G (ξ n) * ∏ i, ∏ l, BV (pS lam L h i) (κS mu gam E L h i) n ξ (φ i l) (z0 i l)) := by
  induction n with
  | zero => intro x0 z0; rfl
  | succ n ih =>
    intro x0 z0
    rw [Function.iterate_succ_apply']
    have hfun : (slotStep lam mu gam E L h)^[n] (fun σ => G σ.1 * ∏ i, ∏ l, φ i l (σ.2 i l)) =
        fun σ => PS (topKernel lam mu gam E L h) n σ.1
          (fun ξ => G (ξ n) * ∏ i, ∏ l,
            BV (pS lam L h i) (κS mu gam E L h i) n ξ (φ i l) (σ.2 i l)) := by
      funext σ; exact ih σ.1 σ.2
    rw [hfun]
    simp only [slotStep, PS]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x' _ => ?_
    have e1 : ∀ z' : Fin m → Fin L → Bool,
        topKernel lam mu gam E L h x0 x' * botKernel lam mu gam E L h x0 z0 z' *
          PS (topKernel lam mu gam E L h) n x' (fun ξ => G (ξ n) * ∏ i, ∏ l,
            BV (pS lam L h i) (κS mu gam E L h i) n ξ (φ i l) (z' i l)) =
        topKernel lam mu gam E L h x0 x' *
          PS (topKernel lam mu gam E L h) n x' (fun ξ => botKernel lam mu gam E L h x0 z0 z' *
            (G (ξ n) * ∏ i, ∏ l, BV (pS lam L h i) (κS mu gam E L h i) n ξ (φ i l) (z' i l))) := by
      intro z'; rw [PS_mul_left]; ring
    simp only []
    rw [Finset.sum_congr rfl fun z' _ => e1 z', ← Finset.mul_sum, ← PS_sum]
    congr 2
    funext ξ
    show _ = G (ξ n) * ∏ i, ∏ l, ∑ b', flipProb (pS lam L h i) (κS mu gam E L h i x0) (z0 i l) b' *
      BV (pS lam L h i) (κS mu gam E L h i) n ξ (φ i l) b'
    calc ∑ z' : Fin m → Fin L → Bool, botKernel lam mu gam E L h x0 z0 z' *
          (G (ξ n) * ∏ i, ∏ l, BV (pS lam L h i) (κS mu gam E L h i) n ξ (φ i l) (z' i l))
        = G (ξ n) * ∑ z' : Fin m → Fin L → Bool, ∏ i, ∏ l,
            (flipProb (pS lam L h i) (κS mu gam E L h i x0) (z0 i l) (z' i l) *
              BV (pS lam L h i) (κS mu gam E L h i) n ξ (φ i l) (z' i l)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z' _ => ?_
          simp only [botKernel, Finset.prod_mul_distrib, pS, κS]
          ring
      _ = _ := by
          congr 1
          exact sum_prod_slots (fun i l b =>
            flipProb (pS lam L h i) (κS mu gam E L h i x0) (z0 i l) b *
              BV (pS lam L h i) (κS mu gam E L h i) n ξ (φ i l) b)

end Slot

theorem slotCount_eq_zero {m L : ℕ} (x : Fin m → Fin L → Bool) (i : Fin m) :
    slotCount x i = 0 ↔ ∀ l, x i l = false := by
  simp [slotCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]

/-- per-type slot test for unavailability of `j` -/
noncomputable def φj {m k L : ℕ} (E : Fin m → Fin k → Prop) (j : Fin k) :
    Fin m → Fin L → Bool → ℝ :=
  fun i _ => if E i j then offI else fun _ => 1

/-- unavailability indicator of `j` -/
noncomputable def Uj {m k L : ℕ} (E : Fin m → Fin k → Prop) (j : Fin k) (σ : SlotCfg m L) : ℝ :=
  cmpTE E (slotCount σ.1) j * ∏ i, ∏ l, φj E j i l (σ.2 i l)

theorem Uj_eq {m k L : ℕ} (E : Fin m → Fin k → Prop) (j : Fin k) (σ : SlotCfg m L) :
    Uj E j σ = if (∀ i, E i j → slotCount σ.1 i = 0 ∧ slotCount σ.2 i = 0) then 1 else 0 := by
  unfold Uj
  split_ifs with hc
  · have h1 : cmpTE E (slotCount σ.1) j = 1 := by
      unfold cmpTE; rw [if_pos fun i hi => (hc i hi).1]
    rw [h1, one_mul]
    refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun l _ => ?_
    by_cases hE : E i j
    · have := (slotCount_eq_zero σ.2 i).1 (hc i hE).2 l
      simp [φj, hE, this, offI]
    · simp [φj, hE]
  · push_neg at hc
    obtain ⟨i, hE, hi⟩ := hc
    by_cases h0 : slotCount σ.1 i = 0
    · have h2 := hi h0
      have : ∃ l, σ.2 i l = true := by
        by_contra hn; push_neg at hn
        exact h2 ((slotCount_eq_zero σ.2 i).2 fun l => by simpa using hn l)
      obtain ⟨l, hl⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ i)
        (Finset.prod_eq_zero (Finset.mem_univ l) (by simp [φj, hE, hl, offI])), mul_zero]
    · have : cmpTE E (slotCount σ.1) j = 0 := by
        unfold cmpTE; rw [if_neg]; intro hall; exact h0 (hall i hE)
      rw [this, zero_mul]

theorem avail_eq {m k L : ℕ} (w : Fin k → ℝ) (E : Fin m → Fin k → Prop) (σ : SlotCfg m L) :
    slotAvail w E σ = (∑ j, w j) + ∑ j, (-w j) * Uj E j σ := by
  rw [← Finset.sum_add_distrib]
  simp only [slotAvail, cmpAvail]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Uj_eq]
  by_cases hc : ∀ i, E i j → slotCount σ.1 i = 0 ∧ slotCount σ.2 i = 0
  · rw [if_pos hc, if_neg]
    · ring
    · rintro ⟨i, hE, h1 | ⟨s, h2⟩⟩
      · have := (hc i hE).1; omega
      · have := (hc i hE).2; omega
  · rw [if_neg hc, if_pos]
    · ring
    · push_neg at hc
      obtain ⟨i, hE, hi⟩ := hc
      refine ⟨i, hE, ?_⟩
      by_cases h0 : slotCount σ.1 i = 0
      · right; exact ⟨0, by have := hi h0; omega⟩
      · left; omega

end T3A


open scoped Classical
open Finset

namespace T3A
open StationaryBipMatching

section Bounds
variable {m k : ℕ} (lam mu : Fin m → ℝ) (gam : Fin k → ℝ) (E : Fin m → Fin k → Prop) (L : ℕ) (h : ℝ)

theorem cmpTE_nonneg (t : Fin m → ℕ) (j : Fin k) : 0 ≤ cmpTE E t j := by
  unfold cmpTE; split_ifs <;> norm_num

theorem cmpTE_le_one (t : Fin m → ℕ) (j : Fin k) : cmpTE E t j ≤ 1 := by
  unfold cmpTE; split_ifs <;> norm_num

noncomputable def Bf (i : Fin m) (x : Fin m → Fin L → Bool) : ℝ :=
  ∑ kk ∈ univ.filter (fun kk => E i kk), gam kk * (1 - cmpTE E (slotCount x) kk)

noncomputable def ρS (N : ℕ) (i : Fin m) : ℝ := 1 - N * h * lam i / (2 * L)

noncomputable def θS (i : Fin m) : ℝ := 1 - h * cmpNu mu gam E i

noncomputable def baseS (N : ℕ) (i : Fin m) : ℝ :=
  h * (lam i / 2) * ∑ u ∈ range N, θS mu gam E h i ^ u

noncomputable def YiS (N : ℕ) (i : Fin m) (ξ : ℕ → Fin m → Fin L → Bool) : ℝ :=
  h * (lam i / 2) * ∑ u ∈ range N, θS mu gam E h i ^ u *
    (h * ∑ n ∈ Ico (N - u) N, Bf gam E L i (ξ n))

variable {lam mu gam}

theorem Bf_nonneg (hgam : ∀ j, 0 < gam j) (i : Fin m) (x : Fin m → Fin L → Bool) :
    0 ≤ Bf gam E L i x :=
  sum_nonneg fun kk _ => mul_nonneg (hgam kk).le (by linarith [cmpTE_le_one E (slotCount x) kk])

theorem Bf_le (hgam : ∀ j, 0 < gam j) (i : Fin m) (x : Fin m → Fin L → Bool) :
    Bf gam E L i x ≤ cmpGamma gam E i := by
  unfold Bf cmpGamma
  refine sum_le_sum fun kk _ => ?_
  nlinarith [cmpTE_nonneg E (slotCount x) kk, hgam kk]

theorem one_sub_κS (i : Fin m) (x : Fin m → Fin L → Bool) :
    1 - κS mu gam E L h i x = (1 - h * cmpNu mu gam E i) + h * Bf gam E L i x := by
  unfold κS cmpNu Bf cmpDepl cmpGamma
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib]; ring

variable (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hgam : ∀ j, 0 < gam j) (hL : 1 ≤ L)
  (hh : 0 < h) (N : ℕ) (hnu : ∀ i, h * cmpNu mu gam E i ≤ 1)
  (hp : ∀ i, ((N : ℝ) + 1) * h * lam i ≤ 2 * L)
include hlam hmu hgam hL hh hnu hp

set_option linter.unusedSectionVars false

theorem nu_pos (i : Fin m) : 0 < cmpNu mu gam E i := by
  unfold cmpNu cmpGamma
  have := hmu i
  have : 0 ≤ ∑ kk ∈ univ.filter (fun kk => E i kk), gam kk := sum_nonneg fun kk _ => (hgam kk).le
  linarith

theorem gam_le_nu (i : Fin m) : cmpGamma gam E i ≤ cmpNu mu gam E i := by
  unfold cmpNu; linarith [hmu i]

theorem Nh_le (i : Fin m) : (N : ℝ) * h * lam i ≤ 2 * L := by
  have := hp i; have := hlam i; nlinarith

theorem pS_nonneg (i : Fin m) : 0 ≤ pS lam L h i := by
  unfold pS
  have : (0:ℝ) < L := by exact_mod_cast hL
  exact div_nonneg (mul_nonneg hh.le (hlam i).le) (by positivity)

theorem pS_le_one (i : Fin m) : pS lam L h i ≤ 1 := by
  unfold pS
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  rw [div_le_one (by positivity)]
  have := hp i; have := hlam i
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith [mul_nonneg (mul_nonneg hN hh.le) (hlam i).le]

theorem κS_bounds (i : Fin m) (x : Fin m → Fin L → Bool) :
    0 ≤ κS mu gam E L h i x ∧ κS mu gam E L h i x ≤ 1 := by
  have e := one_sub_κS (mu := mu) (gam := gam) E L h i x
  have b0 := Bf_nonneg E L hgam i x
  have b1 := Bf_le E L hgam i x
  have h1 := hnu i
  have h2 := gam_le_nu E L h hlam hmu hgam hL hh N hnu hp i
  have h3 := mul_le_mul_of_nonneg_left b1 hh.le
  have h4 := mul_le_mul_of_nonneg_left h2 hh.le
  have h5 := mul_nonneg hh.le b0
  constructor <;> nlinarith

theorem ρS_nonneg (i : Fin m) : 0 ≤ ρS lam L h N i := by
  unfold ρS
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  rw [sub_nonneg, div_le_one (by positivity)]
  exact Nh_le E L h hlam hmu hgam hL hh N hnu hp i

theorem ρS_le_one (i : Fin m) : ρS lam L h N i ≤ 1 := by
  unfold ρS
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  have : 0 ≤ (N:ℝ) * h * lam i / (2 * L) :=
    div_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hh.le) (hlam i).le) (by positivity)
  linarith

theorem θS_bounds (i : Fin m) : 0 ≤ θS mu gam E h i ∧ θS mu gam E h i ≤ 1 := by
  unfold θS
  have := nu_pos E L h hlam hmu hgam hL hh N hnu hp i
  constructor
  · linarith [hnu i]
  · nlinarith

theorem type_bound (i : Fin m) (ξ : ℕ → Fin m → Fin L → Bool) :
    (BV (pS lam L h i) (κS mu gam E L h i) N ξ offI false) ^ L ≤
      Real.exp (-(ρS lam L h N i * baseS lam mu gam E h N i +
        ρS lam L h N i * YiS lam mu gam E L h N i ξ)) := by
  obtain ⟨⟨a0, a1⟩, -, hE, -⟩ := BV_off_bounds (pS lam L h i) (κS mu gam E L h i)
    (pS_nonneg E L h hlam hmu hgam hL hh N hnu hp i) (pS_le_one E L h hlam hmu hgam hL hh N hnu hp i)
    (fun x => (κS_bounds E L h hlam hmu hgam hL hh N hnu hp i x).1)
    (fun x => (κS_bounds E L h hlam hmu hgam hL hh N hnu hp i x).2) N ξ
  set a := BV (pS lam L h i) (κS mu gam E L h i) N ξ offI false
  obtain ⟨hθ0, hθ1⟩ := θS_bounds E L h hlam hmu hgam hL hh N hnu hp i
  have hS : ∑ u ∈ range N, θS mu gam E h i ^ u * (1 + h * ∑ n ∈ Ico (N - u) N, Bf gam E L i (ξ n))
      ≤ Ss (κS mu gam E L h i) N ξ := by
    unfold Ss
    refine sum_le_sum fun u hu => ?_
    have hu' := mem_range.mp hu
    have hc : (Ico (N - u) N).card = u := by rw [Nat.card_Ico]; omega
    have := prod_lower (Ico (N - u) N) (fun n => 1 - κS mu gam E L h i (ξ n))
      (fun n => Bf gam E L i (ξ n)) (θS mu gam E h i) h hθ0
      (fun n _ => mul_nonneg hh.le (Bf_nonneg E L hgam i _)) (fun n _ => by
        rw [one_sub_κS]
        have hb := mul_nonneg hh.le (Bf_nonneg E L hgam i (ξ n))
        have : θS mu gam E h i = 1 - h * cmpNu mu gam E i := rfl
        rw [← this]; nlinarith)
    rwa [hc] at this
  have hρ0 := ρS_nonneg E L h hlam hmu hgam hL hh N hnu hp i
  have hlam2 : 0 ≤ h * (lam i / 2) := mul_nonneg hh.le (by linarith [hlam i])
  have hL0 : (0:ℝ) < L := by exact_mod_cast hL
  have hLp : (L:ℝ) * pS lam L h i = h * (lam i / 2) := by unfold pS; field_simp
  have hρp : 1 - (N:ℝ) * pS lam L h i = ρS lam L h N i := by unfold pS ρS; ring
  have hsplit : ρS lam L h N i * baseS lam mu gam E h N i + ρS lam L h N i * YiS lam mu gam E L h N i ξ
      = ρS lam L h N i * (h * (lam i / 2)) * ∑ u ∈ range N,
          θS mu gam E h i ^ u * (1 + h * ∑ n ∈ Ico (N - u) N, Bf gam E L i (ξ n)) := by
    unfold baseS YiS
    rw [show ∑ u ∈ range N, θS mu gam E h i ^ u * (1 + h * ∑ n ∈ Ico (N - u) N, Bf gam E L i (ξ n))
        = ∑ u ∈ range N, θS mu gam E h i ^ u + ∑ u ∈ range N, θS mu gam E h i ^ u *
          (h * ∑ n ∈ Ico (N - u) N, Bf gam E L i (ξ n)) by
      rw [← sum_add_distrib]; exact sum_congr rfl fun u _ => by ring]
    ring
  have key : ρS lam L h N i * baseS lam mu gam E h N i + ρS lam L h N i * YiS lam mu gam E L h N i ξ
      ≤ L * (1 - a) := by
    rw [hsplit]
    calc ρS lam L h N i * (h * (lam i / 2)) * ∑ u ∈ range N,
          θS mu gam E h i ^ u * (1 + h * ∑ n ∈ Ico (N - u) N, Bf gam E L i (ξ n))
        ≤ ρS lam L h N i * (h * (lam i / 2)) * Ss (κS mu gam E L h i) N ξ :=
          mul_le_mul_of_nonneg_left hS (mul_nonneg hρ0 hlam2)
      _ = L * ((1 - (N:ℝ) * pS lam L h i) * pS lam L h i * Ss (κS mu gam E L h i) N ξ) := by
          rw [hρp, ← hLp]; ring
      _ ≤ L * (1 - a) := mul_le_mul_of_nonneg_left hE hL0.le
  calc a ^ L ≤ (Real.exp (-(1 - a))) ^ L :=
        pow_le_pow_left₀ a0 (by linarith [Real.one_sub_le_exp_neg (1 - a)]) L
    _ = Real.exp (-(L * (1 - a))) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem Y_bound (i : Fin m) (ξ : ℕ → Fin m → Fin L → Bool) :
    0 ≤ ρS lam L h N i * YiS lam mu gam E L h N i ξ ∧
    ρS lam L h N i * YiS lam mu gam E L h N i ξ ≤ lam i / 2 / cmpNu mu gam E i := by
  obtain ⟨hθ0, hθ1⟩ := θS_bounds E L h hlam hmu hgam hL hh N hnu hp i
  have hρ0 := ρS_nonneg E L h hlam hmu hgam hL hh N hnu hp i
  have hρ1 := ρS_le_one E L h hlam hmu hgam hL hh N hnu hp i
  have hν := nu_pos E L h hlam hmu hgam hL hh N hnu hp i
  have hΓν := gam_le_nu E L h hlam hmu hgam hL hh N hnu hp i
  have hlam2 : 0 ≤ h * (lam i / 2) := mul_nonneg hh.le (by linarith [hlam i])
  have hY0 : 0 ≤ YiS lam mu gam E L h N i ξ := by
    unfold YiS
    refine mul_nonneg hlam2 (sum_nonneg fun u _ => mul_nonneg (pow_nonneg hθ0 u)
      (mul_nonneg hh.le (sum_nonneg fun n _ => Bf_nonneg E L hgam i _)))
  refine ⟨mul_nonneg hρ0 hY0, ?_⟩
  have hsumB : ∀ u ∈ range N, ∑ n ∈ Ico (N - u) N, Bf gam E L i (ξ n) ≤ u * cmpGamma gam E i := by
    intro u hu
    have hu' := mem_range.mp hu
    calc ∑ n ∈ Ico (N - u) N, Bf gam E L i (ξ n) ≤ ∑ n ∈ Ico (N - u) N, cmpGamma gam E i :=
          sum_le_sum fun n _ => Bf_le E L hgam i _
      _ = u * cmpGamma gam E i := by
          rw [sum_const, nsmul_eq_mul, Nat.card_Ico, show N - (N - u) = u by omega]
  set S2 := ∑ u ∈ range N, (u : ℝ) * θS mu gam E h i ^ u
  have hS2 : 0 ≤ S2 := sum_nonneg fun u _ => mul_nonneg (Nat.cast_nonneg u) (pow_nonneg hθ0 u)
  have h1 : YiS lam mu gam E L h N i ξ ≤ lam i / 2 * cmpGamma gam E i * (h ^ 2 * S2) := by
    unfold YiS
    calc h * (lam i / 2) * ∑ u ∈ range N, θS mu gam E h i ^ u *
          (h * ∑ n ∈ Ico (N - u) N, Bf gam E L i (ξ n))
        ≤ h * (lam i / 2) * ∑ u ∈ range N, θS mu gam E h i ^ u * (h * (u * cmpGamma gam E i)) :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun u hu => mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hsumB u hu) hh.le) (pow_nonneg hθ0 u)) hlam2
      _ = lam i / 2 * cmpGamma gam E i * (h ^ 2 * S2) := by
          simp only [S2, Finset.mul_sum]
          exact sum_congr rfl fun u _ => by ring
  have hg := geom_u_bound (θS mu gam E h i) hθ0 hθ1 N
  have h1θ : 1 - θS mu gam E h i = h * cmpNu mu gam E i := by unfold θS; ring
  rw [h1θ] at hg
  have h3 : h ^ 2 * S2 * cmpNu mu gam E i ^ 2 ≤ 1 := by
    have : h ^ 2 * S2 * cmpNu mu gam E i ^ 2 = (h * cmpNu mu gam E i) ^ 2 * S2 := by ring
    rw [this]; linarith
  have h4 : cmpGamma gam E i * (h ^ 2 * S2) * cmpNu mu gam E i ≤ 1 := by
    have hp0 : 0 ≤ h ^ 2 * S2 * cmpNu mu gam E i := by positivity
    nlinarith [mul_le_mul_of_nonneg_right hΓν hp0]
  have h5 : lam i / 2 * cmpGamma gam E i * (h ^ 2 * S2) ≤ lam i / 2 / cmpNu mu gam E i := by
    rw [le_div_iff₀ hν]
    have := hlam i
    nlinarith
  calc ρS lam L h N i * YiS lam mu gam E L h N i ξ ≤ YiS lam mu gam E L h N i ξ := by nlinarith
    _ ≤ _ := h1.trans h5

end Bounds

end T3A


open scoped Classical
open Finset

namespace T3A
open StationaryBipMatching

section Main
variable {m k : ℕ} {lam mu : Fin m → ℝ} {gam : Fin k → ℝ} (E : Fin m → Fin k → Prop) (L : ℕ) (h : ℝ)
  (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i) (hgam : ∀ j, 0 < gam j) (hL : 1 ≤ L)
  (hh : 0 < h) (N : ℕ) (hnu : ∀ i, h * cmpNu mu gam E i ≤ 1)
  (hp : ∀ i, ((N : ℝ) + 1) * h * lam i ≤ 2 * L)
include hlam hmu hgam hL hh hnu hp
set_option linter.unusedSectionVars false

theorem topKernel_nonneg (x x' : Fin m → Fin L → Bool) : 0 ≤ topKernel lam mu gam E L h x x' := by
  unfold topKernel
  refine prod_nonneg fun i _ => prod_nonneg fun l _ => flipProb_nonneg ?_ ?_ ?_ ?_ _ _
  · exact pS_nonneg E L h hlam hmu hgam hL hh N hnu hp i
  · exact pS_le_one E L h hlam hmu hgam hL hh N hnu hp i
  · exact mul_nonneg hh.le (nu_pos E L h hlam hmu hgam hL hh N hnu hp i).le
  · exact hnu i

theorem prod_rewrite (j : Fin k) (ξ : ℕ → Fin m → Fin L → Bool) :
    ∏ i, ∏ l : Fin L, BV (pS lam L h i) (κS mu gam E L h i) N ξ (φj E j i l)
        ((fun _ _ => false : Fin m → Fin L → Bool) i l) =
      ∏ i ∈ univ.filter (fun i => E i j), (BV (pS lam L h i) (κS mu gam E L h i) N ξ offI false) ^ L := by
  rw [Finset.prod_filter]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hE : E i j
  · simp only [φj, hE, if_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · simp only [φj, hE, if_false, BV_one, Finset.prod_const_one]

theorem u_bound (j : Fin k) :
    (slotStep lam mu gam E L h)^[N] (Uj E j) (slotEmpty m L) ≤ slotDiscBound lam mu gam E L h N j := by
  set x0 : Fin m → Fin L → Bool := fun _ _ => false with hx0
  set K := topKernel lam mu gam E L h with hK
  set Nj := univ.filter (fun i => E i j) with hNj
  set TE : Fin k → (Fin m → Fin L → Bool) → ℝ := fun j' x => cmpTE E (slotCount x) j' with hTE
  set e := Real.exp (-(∑ i ∈ Nj, ρS lam L h N i * baseS lam mu gam E h N i)) with he
  set c := expChord (cmpLoad lam mu gam E j / 2) with hc
  set Y : (ℕ → Fin m → Fin L → Bool) → ℝ :=
    fun ξ => ∑ i ∈ Nj, ρS lam L h N i * YiS lam mu gam E L h N i ξ with hY
  have hstart : (slotStep lam mu gam E L h)^[N] (Uj E j) (slotEmpty m L) =
      PS K N x0 (fun ξ => cmpTE E (slotCount (ξ N)) j * ∏ i, ∏ l,
        BV (pS lam L h i) (κS mu gam E L h i) N ξ (φj E j i l) (x0 i l)) :=
    joint lam mu gam E L h N (fun x => cmpTE E (slotCount x) j) (φj E j) x0 x0
  have hKnn : ∀ x x', 0 ≤ K x x' := topKernel_nonneg E L h hlam hmu hgam hL hh N hnu hp
  -- pointwise bound
  have hpt : ∀ ξ : ℕ → Fin m → Fin L → Bool,
      cmpTE E (slotCount (ξ N)) j * ∏ i, ∏ l,
        BV (pS lam L h i) (κS mu gam E L h i) N ξ (φj E j i l) (x0 i l) ≤
      e * TE j (ξ N) - (e * c) * (TE j (ξ N) * Y ξ) := by
    intro ξ
    rw [prod_rewrite E L h hlam hmu hgam hL hh N hnu hp j ξ]
    have hY0 : 0 ≤ Y ξ := sum_nonneg fun i _ => (Y_bound E L h hlam hmu hgam hL hh N hnu hp i ξ).1
    have hYM : Y ξ ≤ cmpLoad lam mu gam E j / 2 := by
      unfold cmpLoad
      rw [Finset.sum_div]
      refine sum_le_sum fun i _ => ?_
      have := (Y_bound E L h hlam hmu hgam hL hh N hnu hp i ξ).2
      calc ρS lam L h N i * YiS lam mu gam E L h N i ξ ≤ lam i / 2 / cmpNu mu gam E i := this
        _ = lam i / cmpNu mu gam E i / 2 := by ring
    have hprod : ∏ i ∈ Nj, (BV (pS lam L h i) (κS mu gam E L h i) N ξ offI false) ^ L ≤
        e * (1 - c * Y ξ) := by
      calc ∏ i ∈ Nj, (BV (pS lam L h i) (κS mu gam E L h i) N ξ offI false) ^ L
          ≤ ∏ i ∈ Nj, Real.exp (-(ρS lam L h N i * baseS lam mu gam E h N i +
              ρS lam L h N i * YiS lam mu gam E L h N i ξ)) := by
            refine Finset.prod_le_prod (fun i _ => pow_nonneg ?_ _) fun i _ =>
              type_bound E L h hlam hmu hgam hL hh N hnu hp i ξ
            exact (BV_off_bounds _ _ (pS_nonneg E L h hlam hmu hgam hL hh N hnu hp i)
              (pS_le_one E L h hlam hmu hgam hL hh N hnu hp i)
              (fun x => (κS_bounds E L h hlam hmu hgam hL hh N hnu hp i x).1)
              (fun x => (κS_bounds E L h hlam hmu hgam hL hh N hnu hp i x).2) N ξ).1.1
        _ = e * Real.exp (-Y ξ) := by
            rw [← Real.exp_sum, he, hY, ← Real.exp_add]
            congr 1
            rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
            exact sum_congr rfl fun i _ => by ring
        _ ≤ e * (1 - c * Y ξ) :=
            mul_le_mul_of_nonneg_left (exp_neg_le_chord hY0 hYM) (Real.exp_pos _).le
    have hT0 : 0 ≤ cmpTE E (slotCount (ξ N)) j := cmpTE_nonneg E _ j
    calc cmpTE E (slotCount (ξ N)) j *
          ∏ i ∈ Nj, (BV (pS lam L h i) (κS mu gam E L h i) N ξ offI false) ^ L
        ≤ cmpTE E (slotCount (ξ N)) j * (e * (1 - c * Y ξ)) :=
          mul_le_mul_of_nonneg_left hprod hT0
      _ = _ := by simp only [hTE]; ring
  -- linear evaluation
  have hTN : PS K N x0 (fun ξ => TE j (ξ N)) =
      (topStep lam mu gam E L h)^[N] (fun x => cmpTE E (slotCount x) j) x0 :=
    PS_eval K N x0 (TE j)
  have hPSpair : ∀ n ∈ Ico 0 N, ∀ kk : Fin k,
      PS K N x0 (fun ξ => TE j (ξ N) - TE kk (ξ n) * TE j (ξ N)) =
        (topStep lam mu gam E L h)^[N] (fun x => cmpTE E (slotCount x) j) x0 -
        (topStep lam mu gam E L h)^[n] (fun x => cmpTE E (slotCount x) kk *
          (topStep lam mu gam E L h)^[N - n] (fun x => cmpTE E (slotCount x) j) x) x0 := by
    intro n hn kk
    rw [PS_sub, hTN]
    congr 1
    exact PS_two K n N x0 (TE kk) (TE j) (by have := (mem_Ico.mp hn).2; omega)
  have hYfun : (fun ξ => TE j (ξ N) * Y ξ) = fun ξ => ∑ i ∈ Nj, ∑ u ∈ range N,
      ∑ n ∈ Ico (N - u) N, ∑ kk ∈ univ.filter (fun kk => E i kk),
        (ρS lam L h N i * (h * (lam i / 2)) * θS mu gam E h i ^ u * h * gam kk) *
          (TE j (ξ N) - TE kk (ξ n) * TE j (ξ N)) := by
    funext ξ
    simp only [hY, YiS, Bf, Finset.mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun u _ => sum_congr rfl fun n _ =>
      sum_congr rfl fun kk _ => ?_
    simp only [hTE]; ring
  have hPSY : PS K N x0 (fun ξ => TE j (ξ N) * Y ξ) = ∑ i ∈ Nj, ∑ u ∈ range N,
      ∑ n ∈ Ico (N - u) N, ∑ kk ∈ univ.filter (fun kk => E i kk),
        (ρS lam L h N i * (h * (lam i / 2)) * θS mu gam E h i ^ u * h * gam kk) *
          ((topStep lam mu gam E L h)^[N] (fun x => cmpTE E (slotCount x) j) x0 -
          (topStep lam mu gam E L h)^[n] (fun x => cmpTE E (slotCount x) kk *
            (topStep lam mu gam E L h)^[N - n] (fun x => cmpTE E (slotCount x) j) x) x0) := by
    rw [hYfun]
    simp only [PS_sum, PS_mul_left]
    refine sum_congr rfl fun i _ => sum_congr rfl fun u _ => sum_congr rfl fun n hn =>
      sum_congr rfl fun kk _ => ?_
    rw [hPSpair n (by have := (mem_Ico.mp hn).2; exact mem_Ico.mpr ⟨Nat.zero_le _, this⟩) kk]
  have hRHS : PS K N x0 (fun ξ => e * TE j (ξ N) - (e * c) * (TE j (ξ N) * Y ξ)) =
      e * (topStep lam mu gam E L h)^[N] (fun x => cmpTE E (slotCount x) j) x0 -
        (e * c) * PS K N x0 (fun ξ => TE j (ξ N) * Y ξ) := by
    rw [PS_sub, PS_mul_left, PS_mul_left, hTN]
  have hdef : slotDiscBound lam mu gam E L h N j = e *
      ((topStep lam mu gam E L h)^[N] (fun x => cmpTE E (slotCount x) j) x0 - c *
        ∑ i ∈ Nj, ρS lam L h N i * (h * (lam i / 2) * ∑ u ∈ range N, θS mu gam E h i ^ u *
          (h * ∑ n ∈ Ico (N - u) N, ∑ kk ∈ univ.filter (fun kk => E i kk), gam kk *
            ((topStep lam mu gam E L h)^[N] (fun x => cmpTE E (slotCount x) j) x0 -
            (topStep lam mu gam E L h)^[n] (fun x => cmpTE E (slotCount x) kk *
              (topStep lam mu gam E L h)^[N - n] (fun x => cmpTE E (slotCount x) j) x) x0)))) := rfl
  rw [hstart]
  refine (PS_mono K hKnn N x0 _ _ hpt).trans (le_of_eq ?_)
  rw [hRHS, hPSY, hdef]
  have hS : (∑ i ∈ Nj, ∑ u ∈ range N, ∑ n ∈ Ico (N - u) N, ∑ kk ∈ univ.filter (fun kk => E i kk),
        (ρS lam L h N i * (h * (lam i / 2)) * θS mu gam E h i ^ u * h * gam kk) *
          ((topStep lam mu gam E L h)^[N] (fun x => cmpTE E (slotCount x) j) x0 -
          (topStep lam mu gam E L h)^[n] (fun x => cmpTE E (slotCount x) kk *
            (topStep lam mu gam E L h)^[N - n] (fun x => cmpTE E (slotCount x) j) x) x0)) =
      ∑ i ∈ Nj, ρS lam L h N i * (h * (lam i / 2) * ∑ u ∈ range N, θS mu gam E h i ^ u *
          (h * ∑ n ∈ Ico (N - u) N, ∑ kk ∈ univ.filter (fun kk => E i kk), gam kk *
            ((topStep lam mu gam E L h)^[N] (fun x => cmpTE E (slotCount x) j) x0 -
            (topStep lam mu gam E L h)^[n] (fun x => cmpTE E (slotCount x) kk *
              (topStep lam mu gam E L h)^[N - n] (fun x => cmpTE E (slotCount x) j) x) x0))) := by
    simp only [Finset.mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun u _ => sum_congr rfl fun n _ =>
      sum_congr rfl fun kk _ => ?_
    ring
  rw [hS]; ring

end Main

end T3A

theorem solution {m k : ℕ} (lam mu : Fin m → ℝ) (gam w : Fin k → ℝ)
    (E : Fin m → Fin k → Prop) (hlam : ∀ i, 0 < lam i) (hmu : ∀ i, 0 < mu i)
    (hgam : ∀ j, 0 < gam j) (hw : ∀ j, 0 ≤ w j) (L : ℕ) (hL : 1 ≤ L) (h : ℝ) (hh : 0 < h)
    (N : ℕ) (hnu : ∀ i, h * StationaryBipMatching.cmpNu mu gam E i ≤ 1)
    (hp : ∀ i, ((N : ℝ) + 1) * h * lam i ≤ 2 * L) :
    ∑ j, w j * (1 - StationaryBipMatching.slotDiscBound lam mu gam E L h N j) ≤
      (StationaryBipMatching.slotStep lam mu gam E L h)^[N]
        (StationaryBipMatching.slotAvail w E) (StationaryBipMatching.slotEmpty m L) := by
  classical
  open StationaryBipMatching T3A in
  have hSS : slotStep lam mu gam E L h = Top (fun σ σ' : SlotCfg m L =>
      topKernel lam mu gam E L h σ.1 σ'.1 * botKernel lam mu gam E L h σ.1 σ.2 σ'.2) := rfl
  open StationaryBipMatching T3A in
  have hav : slotAvail w E = fun σ : SlotCfg m L => (∑ j, w j) + ∑ j, (-w j) * Uj E j σ :=
    funext (avail_eq w E)
  open StationaryBipMatching T3A in
  rw [hav, hSS, Top_iter_affine _ (slot_row_sum lam mu gam E L h), ← hSS]
  open StationaryBipMatching T3A in
  have hu := fun j => u_bound E L h hlam hmu hgam hL hh N hnu hp j
  have hsplit : ∑ j, w j * (1 - StationaryBipMatching.slotDiscBound lam mu gam E L h N j) =
      ∑ j, w j + ∑ j, (-w j) * StationaryBipMatching.slotDiscBound lam mu gam E L h N j := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro j _
  nlinarith [hu j, hw j]
