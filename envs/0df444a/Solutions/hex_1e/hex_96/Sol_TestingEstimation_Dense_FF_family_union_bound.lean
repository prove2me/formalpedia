-- Prove2me | solution 1 for TestingEstimation.Dense.FF.family_union_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:10:40.335792+00:00
-- url     : https://prove2.me/submissions/8b5034c5-9ca0-44e2-bb11-1ed830ca134b

import Theorems.hex_d3.hex_a8.Thm_TestingEstimation_Dense_FF_mcdiarmid_uniform
import Theorems.hex_8b.hex_17.Thm_TestingEstimation_Dense_FF_kernel_concentration

noncomputable section
open TestingEstimation.Dense

namespace G3FUB

theorem mean_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    mean (fun a => f (e a)) = mean f := by
  unfold mean
  rw [Equiv.sum_comp e f, Fintype.card_congr e]

theorem mean_prod {α β : Type} [Fintype α] [Fintype β] (g : α × β → ℝ) :
    mean g = mean (fun a => mean (fun b => g (a, b))) := by
  unfold mean
  rw [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div,
    mul_comm]

theorem mean_const {α : Type} [Fintype α] [Nonempty α] (c : ℝ) :
    mean (fun _ : α => c) = c := by
  unfold mean
  have : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem mean_mono {α : Type} [Fintype α] (f g : α → ℝ) (h : ∀ a, f a ≤ g a) :
    mean f ≤ mean g := by
  unfold mean
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun a _ => h a)) (Nat.cast_nonneg _)

theorem mean_le_const {α : Type} [Fintype α] [Nonempty α] (f : α → ℝ) (c : ℝ)
    (h : ∀ a, f a ≤ c) : mean f ≤ c := by
  calc mean f ≤ mean (fun _ : α => c) := mean_mono _ _ h
    _ = c := mean_const c

theorem mean_nonneg {α : Type} [Fintype α] (f : α → ℝ) (h : ∀ a, 0 ≤ f a) : 0 ≤ mean f := by
  unfold mean
  exact div_nonneg (Finset.sum_nonneg (fun a _ => h a)) (Nat.cast_nonneg _)

theorem mean_add {α : Type} [Fintype α] (f g : α → ℝ) :
    mean (fun a => f a + g a) = mean f + mean g := by
  unfold mean
  rw [Finset.sum_add_distrib, add_div]

theorem mean_sub {α : Type} [Fintype α] (f g : α → ℝ) :
    mean (fun a => f a - g a) = mean f - mean g := by
  unfold mean
  rw [Finset.sum_sub_distrib, sub_div]

theorem mean_sum {α ι : Type} [Fintype α] [Fintype ι] (f : ι → α → ℝ) :
    mean (fun a => ∑ j, f j a) = ∑ j, mean (f j) := by
  unfold mean
  rw [Finset.sum_comm, Finset.sum_div]

theorem mean_swap {α β : Type} [Fintype α] [Fintype β] (f : α → β → ℝ) :
    mean (fun a => mean (fun b => f a b)) = mean (fun b => mean (fun a => f a b)) := by
  rw [← mean_prod (fun p : α × β => f p.1 p.2), ← mean_prod (fun p : β × α => f p.2 p.1)]
  exact (mean_equiv (Equiv.prodComm β α) (fun p : α × β => f p.1 p.2)).symm

theorem mean_comp_inj {κ X Y : Type} [Fintype κ] [DecidableEq κ] [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y]
    (x : κ → X) (hx : Function.Injective x) (h : (κ → Y) → ℝ) :
    mean (fun ρ : X → Y => h (fun r => ρ (x r))) = mean h := by
  classical
  let e1 : κ ⊕ ((Set.range x)ᶜ : Set X) ≃ X :=
    (Equiv.sumCongr (Equiv.ofInjective x hx) (Equiv.refl _)).trans
      (Equiv.Set.sumCompl (Set.range x))
  let E : (X → Y) ≃ (κ → Y) × (((Set.range x)ᶜ : Set X) → Y) :=
    (Equiv.arrowCongr e1.symm (Equiv.refl Y)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hE : ∀ ρ, (E ρ).1 = fun r => ρ (x r) := by
    intro ρ; funext r
    simp [E, e1, Equiv.arrowCongr, Equiv.sumArrowEquivProdArrow]
  calc mean (fun ρ : X → Y => h (fun r => ρ (x r))) = mean (fun ρ => h (E ρ).1) := by
        simp_rw [hE]
    _ = mean (fun p : (κ → Y) × (((Set.range x)ᶜ : Set X) → Y) => h p.1) :=
        mean_equiv E (fun p => h p.1)
    _ = mean (fun a => mean (fun _b : ((Set.range x)ᶜ : Set X) → Y => h a)) := mean_prod _
    _ = mean h := by simp_rw [mean_const]

theorem mean_coord {k N : ℕ} (hN : 0 < N) (r : Fin k) (g : Fin N → ℝ) :
    mean (fun i : Fin k → Fin N => g (i r)) = mean g := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have h1 := mean_comp_inj (κ := Unit) (X := Fin k) (Y := Fin N) (fun _ => r)
    (fun a b _ => rfl) (fun j => g (j ()))
  simp only at h1
  rw [h1]
  exact mean_equiv (Equiv.funUnique Unit (Fin N)) g

theorem mean_mem {N : ℕ} (D : Finset (Fin N)) :
    mean (fun p : Fin N => if p ∈ D then (1:ℝ) else 0) = D.card / N := by
  unfold mean
  rw [Finset.sum_boole]
  simp

def mixD {X : Type} {N : ℕ} (D : Finset (Fin N)) (w u : Fin N → X) : Fin N → X :=
  fun p => if p ∈ D then w p else u p

section Main
variable {X A J : Type} [Fintype X] [Nonempty X] [Fintype A]
    [Fintype J] [Nonempty J] (k N T : ℕ)
    (P : (Fin k → X) → (Fin k → A) → ℝ) (D : Finset (Fin N)) (b : Fin N → Fin T)

def gk (φ : Fin T → X → A) (i : Fin k → Fin N) (x : Fin k → X) : ℝ :=
  if (∀ r, i r ∉ D) then P x (fun r => φ (b (i r)) (x r)) else 0

def FF (φ : Fin T → X → A) (u : Fin N → X) : ℝ :=
  mean (fun i : Fin k → Fin N => gk k N T P D b φ i (u ∘ i))

def Bd (t : ℝ) (φ : Fin T → X → A) (u : Fin N → X) : ℝ :=
  if t ≤ FF k N T P D b φ u - mean (FF k N T P D b φ) then 1 else 0

variable {k N T P D b}

theorem gk_bounds (hP : ∀ v ζ, 0 ≤ P v ζ ∧ P v ζ ≤ 1) (φ : Fin T → X → A) i x :
    0 ≤ gk k N T P D b φ i x ∧ gk k N T P D b φ i x ≤ 1 := by
  unfold gk
  split_ifs
  · exact hP _ _
  · exact ⟨le_refl _, zero_le_one⟩

theorem selector (hP : ∀ v ζ, 0 ≤ P v ζ ∧ P v ζ ≤ 1)
    (hP0 : ∀ v ζ, ¬ Function.Injective v → P v ζ = 0)
    (O : ℝ) (hO : ∀ φ : X → A, mean (fun v : Fin k → X => P v (φ ∘ v)) ≤ O)
    (hN : 0 < N) (φ : Fin T → X → A) :
    mean (fun i : Fin k → Fin N => mean (fun x => gk k N T P D b φ i x)) ≤ O := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have h1 : ∀ i x, gk k N T P D b φ i x ≤ P x (fun r => φ (b (i r)) (x r)) := by
    intro i x; unfold gk; split_ifs
    · exact le_refl _
    · exact (hP _ _).1
  calc mean (fun i : Fin k → Fin N => mean (fun x => gk k N T P D b φ i x))
      ≤ mean (fun i : Fin k → Fin N => mean (fun x => P x (fun r => φ (b (i r)) (x r)))) :=
        mean_mono _ _ (fun i => mean_mono _ _ (fun x => h1 i x))
    _ = mean (fun x : Fin k → X => mean (fun i : Fin k → Fin N =>
          P x (fun r => φ (b (i r)) (x r)))) := mean_swap _
    _ = mean (fun x : Fin k → X => mean (fun ρ : X → Fin N =>
          P x (fun r => φ (b (ρ (x r))) (x r)))) := by
        congr 1; funext x
        by_cases hx : Function.Injective x
        · exact (mean_comp_inj x hx (fun i => P x (fun r => φ (b (i r)) (x r)))).symm
        · simp only [hP0 x _ hx]; unfold mean; simp
    _ = mean (fun ρ : X → Fin N => mean (fun x : Fin k → X =>
          P x ((fun y => φ (b (ρ y)) y) ∘ x))) := mean_swap _
    _ ≤ O := mean_le_const _ _ (fun ρ => hO _)

theorem FF_le_one (hP : ∀ v ζ, 0 ≤ P v ζ ∧ P v ζ ≤ 1) (φ : Fin T → X → A) u :
    FF k N T P D b φ u ≤ 1 := by
  unfold FF
  unfold mean
  rcases Nat.eq_zero_or_pos (Fintype.card (Fin k → Fin N)) with h | h
  · rw [h]; simp
  · rw [div_le_one (by exact_mod_cast h)]
    calc _ ≤ ∑ _i : Fin k → Fin N, (1:ℝ) :=
          Finset.sum_le_sum (fun i _ => (gk_bounds hP φ i _).2)
      _ = _ := by simp

theorem FF_mix (φ : Fin T → X → A) (w u : Fin N → X) :
    FF k N T P D b φ (mixD D w u) = FF k N T P D b φ u := by
  unfold FF
  congr 1; funext i
  unfold gk
  by_cases hi : ∀ r, i r ∉ D
  · have : (mixD D w u) ∘ i = u ∘ i := by
      funext r; simp [mixD, hi r]
    rw [this]
  · simp only [hi, if_false]

theorem mean_mix (H : (Fin N → X) → ℝ) :
    mean H = mean (fun w : Fin N → X => mean (fun u : Fin N → X => H (mixD D w u))) := by
  have hinv : Function.Involutive (fun p : (Fin N → X) × (Fin N → X) =>
      (mixD D p.1 p.2, mixD D p.2 p.1)) := by
    intro p
    ext q
    · simp only [mixD]; split_ifs <;> rfl
    · simp only [mixD]; split_ifs <;> rfl
  let σ := hinv.toPerm
  have h1 : mean (fun p : (Fin N → X) × (Fin N → X) => H (σ p).1) =
      mean (fun p : (Fin N → X) × (Fin N → X) => H p.1) := mean_equiv σ (fun p => H p.1)
  rw [mean_prod, mean_prod] at h1
  simp only [σ, Function.Involutive.coe_toPerm] at h1
  rw [h1]
  simp_rw [mean_const]

theorem tail_bound (hP : ∀ v ζ, 0 ≤ P v ζ ∧ P v ζ ≤ 1) (hN : 0 < N) (t : ℝ) (ht : 0 < t)
    (φ : Fin T → X → A) :
    mean (Bd k N T P D b t φ) ≤ Real.exp (-2 * t ^ 2 * N / (k:ℝ) ^ 2) := by
  obtain ⟨hbd, -, -⟩ := FF.kernel_concentration N k hN (gk k N T P D b φ) (gk_bounds hP φ)
  have hmc := (FF.mcdiarmid_uniform N (FF k N T P D b φ) ((k:ℝ) / N) (fun x i a => hbd x i a)
    t ht).1
  have heq : -2 * t ^ 2 / ((N:ℝ) * ((k:ℝ) / N) ^ 2) = -2 * t ^ 2 * N / (k:ℝ) ^ 2 := by
    have hNr : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · have hkr : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      field_simp
  rw [heq] at hmc
  exact hmc

theorem F_bound (hP : ∀ v ζ, 0 ≤ P v ζ ∧ P v ζ ≤ 1)
    (hP0 : ∀ v ζ, ¬ Function.Injective v → P v ζ = 0)
    (O : ℝ) (hO : ∀ φ : X → A, mean (fun v : Fin k → X => P v (φ ∘ v)) ≤ O)
    (hO0 : 0 ≤ O) (hN : 0 < N) (t : ℝ) (ht : 0 < t) (φ : Fin T → X → A) (u : Fin N → X) :
    FF k N T P D b φ u ≤ O + (k:ℝ) ^ 2 / N + t + Bd k N T P D b t φ u := by
  obtain ⟨-, hbias, -⟩ := FF.kernel_concentration N k hN (gk k N T P D b φ) (gk_bounds hP φ)
  have hsel := selector hP hP0 O hO hN φ (D := D) (b := b)
  have hmF : mean (FF k N T P D b φ) ≤ O + (k:ℝ) ^ 2 / N := by
    have := (abs_le.1 hbias).2
    unfold FF
    linarith
  have hk2 : 0 ≤ (k:ℝ) ^ 2 / N := by positivity
  unfold Bd
  split_ifs with h
  · have := FF_le_one hP φ u (D := D) (b := b)
    linarith
  · push Not at h
    linarith

theorem pointwise (hP : ∀ v ζ, 0 ≤ P v ζ ∧ P v ζ ≤ 1) (hN : 0 < N)
    (φ : Fin T → X → A) (u : Fin N → X) :
    mean (fun i : Fin k → Fin N => P (u ∘ i) (fun r => φ (b (i r)) (u (i r)))) ≤
      k * D.card / N + FF k N T P D b φ u := by
  have h1 : ∀ i : Fin k → Fin N, P (u ∘ i) (fun r => φ (b (i r)) (u (i r))) ≤
      (∑ r : Fin k, (if i r ∈ D then (1:ℝ) else 0)) + gk k N T P D b φ i (u ∘ i) := by
    intro i
    unfold gk
    by_cases hi : ∀ r, i r ∉ D
    · rw [if_pos hi]
      have : (∑ r : Fin k, (if i r ∈ D then (1:ℝ) else 0)) = 0 :=
        Finset.sum_eq_zero (fun r _ => by simp [hi r])
      rw [this]; simp
    · rw [if_neg hi]
      push Not at hi
      obtain ⟨r0, hr0⟩ := hi
      have hle : (1:ℝ) ≤ ∑ r : Fin k, (if i r ∈ D then (1:ℝ) else 0) := by
        calc (1:ℝ) = (if i r0 ∈ D then (1:ℝ) else 0) := by simp [hr0]
          _ ≤ _ := Finset.single_le_sum (f := fun r => if i r ∈ D then (1:ℝ) else 0)
                (fun r _ => by split_ifs <;> norm_num) (Finset.mem_univ r0)
      have := (hP (u ∘ i) (fun r => φ (b (i r)) (u (i r)))).2
      linarith
  calc _ ≤ mean (fun i : Fin k → Fin N =>
        (∑ r : Fin k, (if i r ∈ D then (1:ℝ) else 0)) + gk k N T P D b φ i (u ∘ i)) :=
        mean_mono _ _ h1
    _ = (∑ r : Fin k, mean (fun i : Fin k → Fin N => if i r ∈ D then (1:ℝ) else 0)) +
          FF k N T P D b φ u := by
        rw [mean_add, mean_sum]; rfl
    _ = k * D.card / N + FF k N T P D b φ u := by
        congr 1
        have hc : ∀ r : Fin k, mean (fun i : Fin k → Fin N => if i r ∈ D then (1:ℝ) else 0)
            = D.card / N := fun r => by
          rw [mean_coord hN r (fun p => if p ∈ D then (1:ℝ) else 0), mean_mem]
        simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

end Main

end G3FUB

open G3FUB

theorem solution {X A J : Type} [Fintype X] [Nonempty X] [Fintype A]
    [Fintype J] [Nonempty J] (k N T : ℕ) (hN : 0 < N)
    (P : (Fin k → X) → (Fin k → A) → ℝ) (hP : ∀ v ζ, 0 ≤ P v ζ ∧ P v ζ ≤ 1)
    (hP0 : ∀ v ζ, ¬ Function.Injective v → P v ζ = 0)
    (O : ℝ) (hO : ∀ φ : X → A, mean (fun v : Fin k → X => P v (φ ∘ v)) ≤ O)
    (D : Finset (Fin N)) (b : Fin N → Fin T)
    (Φ : (Fin N → X) → J → Fin T → X → A)
    (hΦ : ∀ u u' : Fin N → X, (∀ p ∈ D, u p = u' p) → Φ u = Φ u')
    (sel : (Fin N → X) → J) (t : ℝ) (ht : 0 < t) :
    mean (fun u : Fin N → X => mean (fun i : Fin k → Fin N =>
        P (u ∘ i) (fun r => Φ u (sel u) (b (i r)) (u (i r))))) ≤
      O + (k:ℝ) ^ 2 / N + t + Fintype.card J * Real.exp (-2 * t ^ 2 * N / (k:ℝ) ^ 2) +
        k * D.card / N := by
  have hNe : Nonempty (Fin N → X) := inferInstance

  have x0 : X := Classical.arbitrary X
  have hO0 : 0 ≤ O := by
    let φ0 : X → A := Φ (fun _ => x0) (Classical.arbitrary J) (b ⟨0, hN⟩)
    exact le_trans (mean_nonneg _ (fun v => (hP _ _).1)) (hO φ0)
  set E := Real.exp (-2 * t ^ 2 * N / (k:ℝ) ^ 2) with hE

  have hpt : ∀ u : Fin N → X,
      mean (fun i : Fin k → Fin N => P (u ∘ i) (fun r => Φ u (sel u) (b (i r)) (u (i r)))) ≤
        (k * D.card / N + (O + (k:ℝ) ^ 2 / N + t)) +
          ∑ j : J, Bd k N T P D b t (Φ u j) u := by
    intro u
    have h1 := pointwise hP hN (Φ u (sel u)) u (D := D) (b := b)
    have h2 := F_bound hP hP0 O hO hO0 hN t ht (Φ u (sel u)) u (D := D) (b := b)
    have h3 : Bd k N T P D b t (Φ u (sel u)) u ≤ ∑ j : J, Bd k N T P D b t (Φ u j) u :=
      Finset.single_le_sum (f := fun j => Bd k N T P D b t (Φ u j) u)
        (fun j _ => by unfold Bd; split_ifs <;> norm_num) (Finset.mem_univ _)
    linarith
  have hmix : ∀ j : J, mean (fun u : Fin N → X => Bd k N T P D b t (Φ u j) u) ≤ E := by
    intro j
    rw [mean_mix (D := D)]
    have : ∀ w u : Fin N → X, Bd k N T P D b t (Φ (mixD D w u) j) (mixD D w u) =
        Bd k N T P D b t (Φ w j) u := by
      intro w u
      have hΦw : Φ (mixD D w u) = Φ w := hΦ _ _ (fun p hp => by simp [mixD, hp])
      rw [hΦw]
      unfold Bd
      rw [FF_mix]
    simp_rw [this]
    exact mean_le_const _ _ (fun w => tail_bound hP hN t ht (Φ w j))
  calc _ ≤ mean (fun u : Fin N → X => (k * D.card / N + (O + (k:ℝ) ^ 2 / N + t)) +
          ∑ j : J, Bd k N T P D b t (Φ u j) u) := mean_mono _ _ hpt
    _ = (k * D.card / N + (O + (k:ℝ) ^ 2 / N + t)) +
          ∑ j : J, mean (fun u : Fin N → X => Bd k N T P D b t (Φ u j) u) := by
        rw [mean_add, mean_const, mean_sum]
    _ ≤ (k * D.card / N + (O + (k:ℝ) ^ 2 / N + t)) + ∑ _j : J, E := by
        gcongr with j; exact hmix j
    _ = _ := by simp; ring
