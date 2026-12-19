-- Prove2me | solution 1 for GnpColoring.lemma_3_4
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-19T04:50:33.22519+00:00
-- url     : https://prove2.me/submissions/3accc2d9-d66e-4284-80f4-22b909e97337

import Mathlib
import Definitions.hex_e5.hex_4e.Def_GnpColoring_bochnerOp
import Definitions.hex_22.hex_bf.Def_GnpColoring_blockGen
import Definitions.hex_73.hex_67.Def_GnpColoring_IsValidPartition
import Definitions.hex_83.hex_1a.Def_GnpColoring_KernelOnlyConstants
import Definitions.hex_65.hex_cb.Def_GnpColoring_alphaW
import Definitions.hex_61.hex_6a.Def_mm_spectral
import Definitions.hex_9f.hex_de.Def_SpinGirth5_heatBath

open scoped Classical
open Finset

namespace GnpColoring

private lemma properColoringDist_nonneg {n q : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → Fin q) :
    0 ≤ MarkovMixing.properColoringDist G q x := by
  dsimp [MarkovMixing.properColoringDist]
  split_ifs
  · positivity
  · rfl

private lemma properColoringDist_pos_iff {n q : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → Fin q) :
    0 < MarkovMixing.properColoringDist G q x ↔ MarkovMixing.IsProperColoring G x := by
  dsimp [MarkovMixing.properColoringDist]
  split_ifs with h
  · constructor
    · intro _; exact h
    · intro _
      have hcard : 0 < Fintype.card {c : Fin n → Fin q // MarkovMixing.IsProperColoring G c} :=
        Fintype.card_pos_iff.mpr ⟨⟨x, h⟩⟩
      positivity
  · constructor
    · intro hlt; linarith
    · intro hx; exact False.elim (h hx)

private lemma innerPi_eq_sum_pos {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (f g : (V → Fin q) → ℝ) :
    MarkovMixing.innerPi μ f g =
      ∑ x : {x : V → Fin q // 0 < μ x}, f x.1 * g x.1 * μ x.1 := by
  classical
  rw [MarkovMixing.innerPi, ← Fintype.sum_subtype_add_sum_subtype (fun x => 0 < μ x)]
  have hzero : (∑ x : {x : V → Fin q // ¬ 0 < μ x}, f x.1 * g x.1 * μ x.1) = 0 := by
    refine sum_eq_zero fun x _ => ?_
    have h0 : μ x.1 = 0 := le_antisymm (not_lt.mp x.2) (hμ x.1)
    simp [h0]
  rw [hzero, add_zero]

private lemma condExp_congr_pos {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Λ : Finset V)
    (f g : (V → Fin q) → ℝ) (hfg : ∀ x, 0 < μ x → f x = g x) (x : V → Fin q) :
    SpinGirth5.condExp μ Λ f x = SpinGirth5.condExp μ Λ g x := by
  simp only [SpinGirth5.condExp]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  by_cases hy : 0 < μ y
  · rw [hfg y hy]
  · have h0 : μ y = 0 := le_antisymm (not_lt.mp hy) (hμ y)
    simp [h0]

private lemma condExp_add {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (Λ : Finset V) (f g : (V → Fin q) → ℝ) (x : V → Fin q) :
    SpinGirth5.condExp μ Λ (fun y => f y + g y) x =
      SpinGirth5.condExp μ Λ f x + SpinGirth5.condExp μ Λ g x := by
  simp only [SpinGirth5.condExp, mul_add, sum_add_distrib, add_div]

private lemma condExp_smul {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (Λ : Finset V) (c : ℝ) (f : (V → Fin q) → ℝ) (x : V → Fin q) :
    SpinGirth5.condExp μ Λ (fun y => c * f y) x = c * SpinGirth5.condExp μ Λ f x := by
  simp only [SpinGirth5.condExp]
  have : (∑ y ∈ univ.filter (fun y : V → Fin q => ∀ w ∈ Λ, y w = x w), μ y * (c * f y)) =
      c * ∑ y ∈ univ.filter (fun y : V → Fin q => ∀ w ∈ Λ, y w = x w), μ y * f y := by
    rw [mul_sum]
    refine sum_congr rfl fun y _ => by ring
  rw [this, mul_div_assoc]

private lemma innerPi_condExp_eq_double_sum {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Λ : Finset V) (f g : (V → Fin q) → ℝ) :
    MarkovMixing.innerPi μ f (SpinGirth5.condExp μ Λ g) =
      ∑ x : V → Fin q, ∑ y : V → Fin q,
        if ∀ w ∈ Λ, y w = x w then
          f x * g y * μ x * μ y /
            ∑ z ∈ univ.filter (fun z : V → Fin q => ∀ w ∈ Λ, z w = x w), μ z
        else 0 := by
  simp only [MarkovMixing.innerPi]
  refine sum_congr rfl fun x _ => ?_
  set F := univ.filter (fun z : V → Fin q => ∀ w ∈ Λ, z w = x w)
  set Z := ∑ z ∈ F, μ z
  by_cases hZ : Z = 0
  · have hμx : μ x = 0 := by
      have hxF : x ∈ F := by simp [F]
      linarith [single_le_sum (fun z _ => hμ z) hxF, hμ x]
    simp [hμx, Z]
  · have hsplit : (∑ y : V → Fin q, if ∀ w ∈ Λ, y w = x w then
        f x * g y * μ x * μ y / Z else 0) =
        ∑ y ∈ F, f x * g y * μ x * μ y / Z := by
      rw [← sum_filter]
    rw [hsplit]
    have hpull : (∑ y ∈ F, f x * g y * μ x * μ y / Z) =
        (f x * μ x) * ((∑ y ∈ F, μ y * g y) / Z) := by
      have : ∀ y ∈ F, f x * g y * μ x * μ y / Z = (f x * μ x / Z) * (μ y * g y) := by
        intro y _; ring
      rw [sum_congr rfl this, ← mul_sum]; ring
    rw [hpull]
    simp only [SpinGirth5.condExp, F, Z]
    ring

private lemma innerPi_condExp_symm {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Λ : Finset V) (f g : (V → Fin q) → ℝ) :
    MarkovMixing.innerPi μ f (SpinGirth5.condExp μ Λ g) =
      MarkovMixing.innerPi μ (SpinGirth5.condExp μ Λ f) g := by
  have hswap : MarkovMixing.innerPi μ (SpinGirth5.condExp μ Λ f) g =
      MarkovMixing.innerPi μ g (SpinGirth5.condExp μ Λ f) := by
    simp only [MarkovMixing.innerPi]
    refine sum_congr rfl fun x _ => by ring
  rw [hswap, innerPi_condExp_eq_double_sum μ hμ Λ f g, innerPi_condExp_eq_double_sum μ hμ Λ g f, sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  by_cases hxy : ∀ w ∈ Λ, y w = x w
  · have hyx : ∀ w ∈ Λ, x w = y w := fun w hw => (hxy w hw).symm
    have hfilt : (univ.filter fun z : V → Fin q => ∀ w ∈ Λ, z w = y w) =
        univ.filter fun z : V → Fin q => ∀ w ∈ Λ, z w = x w := by
      ext z; simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun hz w hw => (hz w hw).trans (hxy w hw), fun hz w hw => (hz w hw).trans (hyx w hw)⟩
    rw [if_pos hxy, if_pos hyx, hfilt]
    ring
  · have hyx : ¬ ∀ w ∈ Λ, x w = y w := fun h => hxy fun w hw => (h w hw).symm
    rw [if_neg hxy, if_neg hyx]

private lemma condExp_mul_fiber_const {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (Λ : Finset V) (h f : (V → Fin q) → ℝ)
    (hh : ∀ x y, (∀ w ∈ Λ, y w = x w) → h y = h x) (x : V → Fin q) :
    SpinGirth5.condExp μ Λ (fun y => h y * f y) x = h x * SpinGirth5.condExp μ Λ f x := by
  simp only [SpinGirth5.condExp]
  have hnum : (∑ y ∈ univ.filter (fun y : V → Fin q => ∀ w ∈ Λ, y w = x w), μ y * (h y * f y)) =
      h x * ∑ y ∈ univ.filter (fun y : V → Fin q => ∀ w ∈ Λ, y w = x w), μ y * f y := by
    rw [mul_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [mem_filter] at hy
    rw [hh x y hy.2]; ring
  rw [hnum, mul_div_assoc]

private lemma condExp_condExp_self {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Λ : Finset V) (f : (V → Fin q) → ℝ)
    {x : V → Fin q} (hx : 0 < μ x) :
    SpinGirth5.condExp μ Λ (SpinGirth5.condExp μ Λ f) x = SpinGirth5.condExp μ Λ f x := by
  set F := univ.filter (fun y : V → Fin q => ∀ w ∈ Λ, y w = x w)
  set Z := ∑ y ∈ F, μ y
  have hZ : Z ≠ 0 := by
    have hxF : x ∈ F := by simp [F]
    have hle : μ x ≤ Z := single_le_sum (fun z _ => hμ z) hxF
    linarith
  have hfilt : ∀ y ∈ F, SpinGirth5.condExp μ Λ f y = SpinGirth5.condExp μ Λ f x := by
    intro y hy
    rw [mem_filter] at hy
    have hfe : (univ.filter fun z : V → Fin q => ∀ w ∈ Λ, z w = y w) = F := by
      ext z; simp only [F, mem_filter, mem_univ, true_and]
      exact ⟨fun hz w hw => (hz w hw).trans (hy.2 w hw), fun hz w hw => (hz w hw).trans (hy.2 w hw).symm⟩
    dsimp only [SpinGirth5.condExp]
    rw [hfe]
  have hnum : (∑ y ∈ F, μ y * SpinGirth5.condExp μ Λ f y) =
      Z * SpinGirth5.condExp μ Λ f x := by
    calc (∑ y ∈ F, μ y * SpinGirth5.condExp μ Λ f y)
        = ∑ y ∈ F, μ y * SpinGirth5.condExp μ Λ f x :=
          sum_congr rfl fun y hy => by rw [hfilt y hy]
      _ = Z * SpinGirth5.condExp μ Λ f x := by rw [← sum_mul]
  dsimp only [SpinGirth5.condExp]
  change (∑ y ∈ F, μ y * SpinGirth5.condExp μ Λ f y) / Z = (∑ y ∈ F, μ y * f y) / Z
  rw [hnum, mul_div_cancel_left₀ _ hZ]
  rfl

private lemma innerPi_mul_sub_condExp {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Λ : Finset V)
    (h f : (V → Fin q) → ℝ)
    (hh : ∀ x y, (∀ w ∈ Λ, y w = x w) → h y = h x) :
    MarkovMixing.innerPi μ f (fun x => h x * (f x - SpinGirth5.condExp μ Λ f x)) =
      ∑ x : V → Fin q, h x * (f x - SpinGirth5.condExp μ Λ f x) ^ 2 * μ x := by
  have h0 : MarkovMixing.innerPi μ (fun x => h x * SpinGirth5.condExp μ Λ f x)
      (fun x => f x - SpinGirth5.condExp μ Λ f x) = 0 := by
    have hsplit : MarkovMixing.innerPi μ (fun x => h x * SpinGirth5.condExp μ Λ f x)
        (fun x => f x - SpinGirth5.condExp μ Λ f x) =
        MarkovMixing.innerPi μ (fun x => h x * SpinGirth5.condExp μ Λ f x) f -
          MarkovMixing.innerPi μ (fun x => h x * SpinGirth5.condExp μ Λ f x)
            (SpinGirth5.condExp μ Λ f) := by
      simp only [MarkovMixing.innerPi, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => by ring
    rw [hsplit]
    have hsym := innerPi_condExp_symm μ hμ Λ (fun x => h x * SpinGirth5.condExp μ Λ f x) f
    rw [hsym, innerPi_eq_sum_pos μ hμ, innerPi_eq_sum_pos μ hμ]
    suffices heq : (∑ x : {x : V → Fin q // 0 < μ x},
        (h x.1 * SpinGirth5.condExp μ Λ f x.1) * f x.1 * μ x.1) =
        ∑ x : {x : V → Fin q // 0 < μ x},
          SpinGirth5.condExp μ Λ (fun y => h y * SpinGirth5.condExp μ Λ f y) x.1 * f x.1 * μ x.1 by
      linarith
    refine sum_congr rfl fun x _ => ?_
    rw [condExp_mul_fiber_const μ Λ h _ hh x.1, condExp_condExp_self μ hμ Λ f x.2]
  have hdiff : MarkovMixing.innerPi μ f (fun x => h x * (f x - SpinGirth5.condExp μ Λ f x)) -
      ∑ x : V → Fin q, h x * (f x - SpinGirth5.condExp μ Λ f x) ^ 2 * μ x =
      MarkovMixing.innerPi μ (fun x => h x * SpinGirth5.condExp μ Λ f x)
        (fun x => f x - SpinGirth5.condExp μ Λ f x) := by
    simp only [MarkovMixing.innerPi, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => by ring
  linarith

private lemma innerPi_mul_sub_condExp_symm {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Λ : Finset V)
    (h f g : (V → Fin q) → ℝ)
    (hh : ∀ x y, (∀ w ∈ Λ, y w = x w) → h y = h x) :
    MarkovMixing.innerPi μ f (fun x => h x * (g x - SpinGirth5.condExp μ Λ g x)) =
      MarkovMixing.innerPi μ (fun x => h x * (f x - SpinGirth5.condExp μ Λ f x)) g := by
  have h1 : MarkovMixing.innerPi μ f (fun x => h x * (g x - SpinGirth5.condExp μ Λ g x)) =
      MarkovMixing.innerPi μ (fun x => h x * f x) g -
        MarkovMixing.innerPi μ (fun x => h x * f x) (SpinGirth5.condExp μ Λ g) := by
    simp only [MarkovMixing.innerPi, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => by ring
  have h2 : MarkovMixing.innerPi μ (fun x => h x * (f x - SpinGirth5.condExp μ Λ f x)) g =
      MarkovMixing.innerPi μ (fun x => h x * f x) g -
        MarkovMixing.innerPi μ (fun x => h x * SpinGirth5.condExp μ Λ f x) g := by
    simp only [MarkovMixing.innerPi, ← sum_sub_distrib]
    refine sum_congr rfl fun x _ => by ring
  rw [h1, h2]
  congr 1
  rw [innerPi_condExp_symm μ hμ Λ (fun x => h x * f x) g]
  rw [innerPi_eq_sum_pos μ hμ, innerPi_eq_sum_pos μ hμ]
  refine sum_congr rfl fun x _ => ?_
  rw [condExp_mul_fiber_const μ Λ h f hh x.1]

private lemma innerPi_sub_condExp_one {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Λ : Finset V) (f : (V → Fin q) → ℝ) :
    MarkovMixing.innerPi μ f (fun x => f x - SpinGirth5.condExp μ Λ f x) =
      ∑ x : V → Fin q, (f x - SpinGirth5.condExp μ Λ f x) ^ 2 * μ x := by
  simpa only [one_mul] using innerPi_mul_sub_condExp μ hμ Λ (fun _ => 1) f (fun _ _ _ => rfl)

private lemma innerPi_sub_condExp_one_symm {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Λ : Finset V) (f g : (V → Fin q) → ℝ) :
    MarkovMixing.innerPi μ f (fun x => g x - SpinGirth5.condExp μ Λ g x) =
      MarkovMixing.innerPi μ (fun x => f x - SpinGirth5.condExp μ Λ f x) g := by
  simpa only [one_mul] using innerPi_mul_sub_condExp_symm μ hμ Λ (fun _ => 1) f g (fun _ _ _ => rfl)

private lemma availCount_fiber_eq {n q : ℕ} (G : SimpleGraph (Fin n)) (s : Fin n)
    {x y : Fin n → Fin q} (hxy : ∀ w ∈ univ.erase s, y w = x w) :
    availCount G y s = availCount G x s := by
  simp only [availCount]
  congr 1
  ext c
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hc u hu
    have hus : u ≠ s := (G.ne_of_adj hu).symm
    rw [← hxy u (mem_erase.mpr ⟨hus, mem_univ u⟩)]
    exact hc u hu
  · intro hc u hu
    have hus : u ≠ s := (G.ne_of_adj hu).symm
    rw [hxy u (mem_erase.mpr ⟨hus, mem_univ u⟩)]
    exact hc u hu

private lemma one_le_availCount_of_proper {n q : ℕ} (G : SimpleGraph (Fin n))
    {x : Fin n → Fin q} (hx : MarkovMixing.IsProperColoring G x) (s : Fin n) :
    1 ≤ availCount G x s := by
  dsimp [availCount]
  exact Finset.card_pos.mpr ⟨x s, mem_filter.mpr ⟨mem_univ _, fun u hu => (hx s u hu).symm⟩⟩

private lemma availCount_le {n q : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → Fin q) (s : Fin n) :
    availCount G x s ≤ q := by
  dsimp only [availCount]
  simpa [Fintype.card_fin] using (card_filter_le (univ : Finset (Fin q)) fun c => ∀ u, G.Adj s u → x u ≠ c)

private lemma innerPi_blockGen_eq {n q : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (f : (Fin n → Fin q) → ℝ) :
    MarkovMixing.innerPi (MarkovMixing.properColoringDist G q) f (blockGen G q S f) =
      ∑ s ∈ S, ∑ x : Fin n → Fin q,
        (f x - SpinGirth5.condExp (MarkovMixing.properColoringDist G q) (univ.erase s) f x) ^ 2 *
          MarkovMixing.properColoringDist G q x +
      ∑ B ∈ blocks G S, ∑ x : Fin n → Fin q,
        (f x - SpinGirth5.condExp (MarkovMixing.properColoringDist G q) (univ \ B) f x) ^ 2 *
          MarkovMixing.properColoringDist G q x := by
  set μ := MarkovMixing.properColoringDist G q
  have hμ := properColoringDist_nonneg (q := q) G
  have hsplit : MarkovMixing.innerPi μ f (blockGen G q S f) =
      ∑ s ∈ S, MarkovMixing.innerPi μ f (SpinGirth5.singleLap μ s f) +
      ∑ B ∈ blocks G S, MarkovMixing.innerPi μ f (blockLap μ B f) := by
    simp only [MarkovMixing.innerPi, blockGen]
    have hx : ∀ x, f x * (∑ s ∈ S, SpinGirth5.singleLap μ s f x + ∑ B ∈ blocks G S, blockLap μ B f x) * μ x =
        (∑ s ∈ S, f x * SpinGirth5.singleLap μ s f x * μ x) +
          (∑ B ∈ blocks G S, f x * blockLap μ B f x * μ x) := fun x => by
      rw [mul_add, add_mul]
      simp_rw [mul_sum, sum_mul]
    rw [sum_congr rfl fun x _ => hx x, sum_add_distrib]
    congr 1 <;> exact sum_comm
  rw [hsplit]
  congr 1
  · refine sum_congr rfl fun s _ => ?_
    exact innerPi_sub_condExp_one μ hμ (univ.erase s) f
  · refine sum_congr rfl fun B _ => ?_
    exact innerPi_sub_condExp_one μ hμ (univ \ B) f

private lemma innerPi_accelGen_eq {n q : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (f : (Fin n → Fin q) → ℝ) :
    MarkovMixing.innerPi (MarkovMixing.properColoringDist G q) f (accelGen G q S f) =
      ∑ s ∈ S, ∑ x : Fin n → Fin q,
        (availCount G x s : ℝ) *
          (f x - SpinGirth5.condExp (MarkovMixing.properColoringDist G q) (univ.erase s) f x) ^ 2 *
          MarkovMixing.properColoringDist G q x +
      (q : ℝ) * ∑ B ∈ blocks G S, ∑ x : Fin n → Fin q,
        (f x - SpinGirth5.condExp (MarkovMixing.properColoringDist G q) (univ \ B) f x) ^ 2 *
          MarkovMixing.properColoringDist G q x := by
  set μ := MarkovMixing.properColoringDist G q
  have hμ := properColoringDist_nonneg (q := q) G
  have hsplit : MarkovMixing.innerPi μ f (accelGen G q S f) =
      ∑ s ∈ S, MarkovMixing.innerPi μ f (accelSingle G q s f) +
      (q : ℝ) * ∑ B ∈ blocks G S, MarkovMixing.innerPi μ f (blockLap μ B f) := by
    simp only [MarkovMixing.innerPi, accelGen]
    have hx : ∀ x, f x * (∑ s ∈ S, accelSingle G q s f x + (q : ℝ) * ∑ B ∈ blocks G S, blockLap μ B f x) * μ x =
        (∑ s ∈ S, f x * accelSingle G q s f x * μ x) +
          (q : ℝ) * (∑ B ∈ blocks G S, f x * blockLap μ B f x * μ x) := fun x => by
      rw [mul_add, add_mul]
      simp_rw [mul_sum, sum_mul]
      congr 1
      refine sum_congr rfl fun B _ => by ring
    rw [sum_congr rfl fun x _ => hx x, sum_add_distrib, ← mul_sum]
    congr 1
    · exact sum_comm
    · congr 1; exact sum_comm
  rw [hsplit]
  congr 1
  · refine sum_congr rfl fun s _ => ?_
    exact innerPi_mul_sub_condExp μ hμ (univ.erase s) (fun x => (availCount G x s : ℝ)) f
      (fun x y hxy => by exact_mod_cast availCount_fiber_eq G s hxy)
  · congr 1
    refine sum_congr rfl fun B _ => ?_
    exact innerPi_sub_condExp_one μ hμ (univ \ B) f

private lemma innerPi_accelGen_symm {n q : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (f g : (Fin n → Fin q) → ℝ) :
    MarkovMixing.innerPi (MarkovMixing.properColoringDist G q) f (accelGen G q S g) =
      MarkovMixing.innerPi (MarkovMixing.properColoringDist G q) (accelGen G q S f) g := by
  set μ := MarkovMixing.properColoringDist G q
  have hμ := properColoringDist_nonneg (q := q) G
  have hsplit1 : MarkovMixing.innerPi μ f (accelGen G q S g) =
      ∑ s ∈ S, MarkovMixing.innerPi μ f (accelSingle G q s g) +
      (q : ℝ) * ∑ B ∈ blocks G S, MarkovMixing.innerPi μ f (blockLap μ B g) := by
    simp only [MarkovMixing.innerPi, accelGen]
    have hx : ∀ x, f x * (∑ s ∈ S, accelSingle G q s g x + (q : ℝ) * ∑ B ∈ blocks G S, blockLap μ B g x) * μ x =
        (∑ s ∈ S, f x * accelSingle G q s g x * μ x) +
          (q : ℝ) * (∑ B ∈ blocks G S, f x * blockLap μ B g x * μ x) := fun x => by
      rw [mul_add, add_mul]
      simp_rw [mul_sum, sum_mul]
      congr 1
      refine sum_congr rfl fun B _ => by ring
    rw [sum_congr rfl fun x _ => hx x, sum_add_distrib, ← mul_sum]
    congr 1
    · exact sum_comm
    · congr 1; exact sum_comm
  have hsplit2 : MarkovMixing.innerPi μ (accelGen G q S f) g =
      ∑ s ∈ S, MarkovMixing.innerPi μ (accelSingle G q s f) g +
      (q : ℝ) * ∑ B ∈ blocks G S, MarkovMixing.innerPi μ (blockLap μ B f) g := by
    simp only [MarkovMixing.innerPi, accelGen]
    have hx : ∀ x, (∑ s ∈ S, accelSingle G q s f x + (q : ℝ) * ∑ B ∈ blocks G S, blockLap μ B f x) * g x * μ x =
        (∑ s ∈ S, accelSingle G q s f x * g x * μ x) +
          (q : ℝ) * (∑ B ∈ blocks G S, blockLap μ B f x * g x * μ x) := fun x => by
      rw [add_mul, add_mul]
      simp_rw [mul_sum, sum_mul]
      congr 1
      refine sum_congr rfl fun B _ => by ring
    rw [sum_congr rfl fun x _ => hx x, sum_add_distrib, ← mul_sum]
    congr 1
    · exact sum_comm
    · congr 1; exact sum_comm
  rw [hsplit1, hsplit2]
  congr 1
  · refine sum_congr rfl fun s _ => ?_
    exact innerPi_mul_sub_condExp_symm μ hμ (univ.erase s) (fun x => (availCount G x s : ℝ)) f g
      (fun x y hxy => by exact_mod_cast availCount_fiber_eq G s hxy)
  · congr 1
    refine sum_congr rfl fun B _ => ?_
    exact innerPi_sub_condExp_one_symm μ hμ (univ \ B) f g

private lemma accelGen_congr_pos {n q : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (f g : (Fin n → Fin q) → ℝ)
    (hfg : ∀ x, 0 < MarkovMixing.properColoringDist G q x → f x = g x)
    {x : Fin n → Fin q} (hx : 0 < MarkovMixing.properColoringDist G q x) :
    accelGen G q S f x = accelGen G q S g x := by
  set μ := MarkovMixing.properColoringDist G q
  have hμ := properColoringDist_nonneg (q := q) G
  simp only [accelGen, accelSingle, SpinGirth5.singleLap, SpinGirth5.heatBath, blockLap]
  congr 1
  · refine sum_congr rfl fun s _ => ?_
    rw [hfg x hx, condExp_congr_pos μ hμ (univ.erase s) f g hfg x]
  · congr 1
    refine sum_congr rfl fun B _ => ?_
    rw [hfg x hx, condExp_congr_pos μ hμ (univ \ B) f g hfg x]

private lemma accelGen_add {n q : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (f g : (Fin n → Fin q) → ℝ) (x : Fin n → Fin q) :
    accelGen G q S (fun y => f y + g y) x = accelGen G q S f x + accelGen G q S g x := by
  simp only [accelGen, accelSingle, SpinGirth5.singleLap, SpinGirth5.heatBath, blockLap, condExp_add]
  have h1 : (∑ s ∈ S, (availCount G x s : ℝ) *
      (f x + g x - (SpinGirth5.condExp (MarkovMixing.properColoringDist G q) (univ.erase s) f x +
        SpinGirth5.condExp (MarkovMixing.properColoringDist G q) (univ.erase s) g x))) =
      ∑ s ∈ S, (availCount G x s : ℝ) *
        (f x - SpinGirth5.condExp (MarkovMixing.properColoringDist G q) (univ.erase s) f x) +
      ∑ s ∈ S, (availCount G x s : ℝ) *
        (g x - SpinGirth5.condExp (MarkovMixing.properColoringDist G q) (univ.erase s) g x) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun s _ => by ring
  have h2 : (∑ B ∈ blocks G S,
      (f x + g x - (SpinGirth5.condExp (MarkovMixing.properColoringDist G q) (univ \ B) f x +
        SpinGirth5.condExp (MarkovMixing.properColoringDist G q) (univ \ B) g x))) =
      ∑ B ∈ blocks G S, (f x - SpinGirth5.condExp (MarkovMixing.properColoringDist G q) (univ \ B) f x) +
      ∑ B ∈ blocks G S, (g x - SpinGirth5.condExp (MarkovMixing.properColoringDist G q) (univ \ B) g x) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun B _ => by ring
  rw [h1, h2]; ring

private lemma accelGen_smul {n q : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (c : ℝ) (f : (Fin n → Fin q) → ℝ) (x : Fin n → Fin q) :
    accelGen G q S (fun y => c * f y) x = c * accelGen G q S f x := by
  simp only [accelGen, accelSingle, SpinGirth5.singleLap, SpinGirth5.heatBath, blockLap, condExp_smul]
  have h2 : (∑ B ∈ blocks G S, (c * f x - c * SpinGirth5.condExp (MarkovMixing.properColoringDist G q) (univ \ B) f x)) =
      c * ∑ B ∈ blocks G S, (f x - SpinGirth5.condExp (MarkovMixing.properColoringDist G q) (univ \ B) f x) := by
    rw [mul_sum]; refine sum_congr rfl fun B _ => by ring
  have h3 : (∑ s ∈ S, (availCount G x s : ℝ) * (c * f x - c * SpinGirth5.condExp (MarkovMixing.properColoringDist G q) (univ.erase s) f x)) =
      c * ∑ s ∈ S, (availCount G x s : ℝ) * (f x - SpinGirth5.condExp (MarkovMixing.properColoringDist G q) (univ.erase s) f x) := by
    rw [mul_sum]; refine sum_congr rfl fun s _ => by ring
  rw [h3, h2]; ring

private lemma accelGen_sum {n q : ℕ} {ι : Type*} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (s : Finset ι) (f : ι → (Fin n → Fin q) → ℝ) (x : Fin n → Fin q) :
    accelGen G q S (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, accelGen G q S (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    simpa using accelGen_smul G S 0 (fun _ => 0) x
  | @insert a t ha ih =>
    simp_rw [sum_insert ha]
    rw [accelGen_add, ih]

private lemma blockGen_le_accelGen {n q : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (f : (Fin n → Fin q) → ℝ) :
    MarkovMixing.innerPi (MarkovMixing.properColoringDist G q) f (blockGen G q S f) ≤
      MarkovMixing.innerPi (MarkovMixing.properColoringDist G q) f (accelGen G q S f) := by
  rw [innerPi_blockGen_eq, innerPi_accelGen_eq]
  apply add_le_add
  · refine sum_le_sum fun s _ => sum_le_sum fun x _ => ?_
    by_cases hx : 0 < MarkovMixing.properColoringDist G q x
    · have h1 : (1 : ℝ) ≤ (availCount G x s : ℝ) := by
        exact_mod_cast one_le_availCount_of_proper G ((properColoringDist_pos_iff G x).mp hx) s
      have hsq : 0 ≤ (f x - SpinGirth5.condExp (MarkovMixing.properColoringDist G q) (univ.erase s) f x) ^ 2 *
          MarkovMixing.properColoringDist G q x := mul_nonneg (sq_nonneg _) hx.le
      calc (f x - SpinGirth5.condExp (MarkovMixing.properColoringDist G q) (univ.erase s) f x) ^ 2 *
            MarkovMixing.properColoringDist G q x
          = 1 * ((f x - SpinGirth5.condExp (MarkovMixing.properColoringDist G q) (univ.erase s) f x) ^ 2 *
              MarkovMixing.properColoringDist G q x) := (one_mul _).symm
        _ ≤ (availCount G x s : ℝ) *
              ((f x - SpinGirth5.condExp (MarkovMixing.properColoringDist G q) (univ.erase s) f x) ^ 2 *
                MarkovMixing.properColoringDist G q x) := mul_le_mul_of_nonneg_right h1 hsq
        _ = (availCount G x s : ℝ) *
              (f x - SpinGirth5.condExp (MarkovMixing.properColoringDist G q) (univ.erase s) f x) ^ 2 *
                MarkovMixing.properColoringDist G q x := by ring
    · have h0 : MarkovMixing.properColoringDist G q x = 0 :=
        le_antisymm (not_lt.mp hx) (properColoringDist_nonneg G x)
      simp [h0]
  · rw [mul_sum]
    refine sum_le_sum fun B hB => ?_
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    by_cases hx : 0 < MarkovMixing.properColoringDist G q x
    · rcases mem_image.mp hB with ⟨v, _, _⟩
      have hq : 1 ≤ (q : ℝ) := by exact_mod_cast Fin.pos (x v)
      have hsq : 0 ≤ (f x - SpinGirth5.condExp (MarkovMixing.properColoringDist G q) (univ \ B) f x) ^ 2 *
          MarkovMixing.properColoringDist G q x := mul_nonneg (sq_nonneg _) hx.le
      simpa using mul_le_mul_of_nonneg_right hq hsq
    · have h0 : MarkovMixing.properColoringDist G q x = 0 :=
        le_antisymm (not_lt.mp hx) (properColoringDist_nonneg G x)
      simp [h0]

private lemma accelGen_le_q_mul_blockGen {n q : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (f : (Fin n → Fin q) → ℝ) :
    MarkovMixing.innerPi (MarkovMixing.properColoringDist G q) f (accelGen G q S f) ≤
      (q : ℝ) * MarkovMixing.innerPi (MarkovMixing.properColoringDist G q) f (blockGen G q S f) := by
  rw [innerPi_accelGen_eq, innerPi_blockGen_eq, mul_add]
  apply add_le_add
  · rw [mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    by_cases hx : 0 < MarkovMixing.properColoringDist G q x
    · have hle : (availCount G x s : ℝ) ≤ (q : ℝ) := by exact_mod_cast availCount_le G x s
      have hsq : 0 ≤ (f x - SpinGirth5.condExp (MarkovMixing.properColoringDist G q) (univ.erase s) f x) ^ 2 *
          MarkovMixing.properColoringDist G q x := mul_nonneg (sq_nonneg _) hx.le
      calc (availCount G x s : ℝ) *
            (f x - SpinGirth5.condExp (MarkovMixing.properColoringDist G q) (univ.erase s) f x) ^ 2 *
              MarkovMixing.properColoringDist G q x
          = (availCount G x s : ℝ) *
              ((f x - SpinGirth5.condExp (MarkovMixing.properColoringDist G q) (univ.erase s) f x) ^ 2 *
                MarkovMixing.properColoringDist G q x) := by ring
        _ ≤ (q : ℝ) *
              ((f x - SpinGirth5.condExp (MarkovMixing.properColoringDist G q) (univ.erase s) f x) ^ 2 *
                MarkovMixing.properColoringDist G q x) := mul_le_mul_of_nonneg_right hle hsq
    · have h0 : MarkovMixing.properColoringDist G q x = 0 :=
        le_antisymm (not_lt.mp hx) (properColoringDist_nonneg G x)
      simp [h0]
  · rfl

theorem lemma_3_4 {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) (d η A C D κ : ℝ)
    (S : Finset (Fin n)) (hd : 0 < d) (hη : 0 < η) (hη2 : η < 1 / 2) (hA : 0 < A) (hC : 0 < C)
    (hα : 1 < alphaW C d)
    (hS : IsValidPartition G d η A C D S)
    (hBochner : ∀ f : (Fin n → Fin q) → ℝ,
      0 ≤ MarkovMixing.innerPi (MarkovMixing.properColoringDist G q) f (bochnerOp G q S κ f))
    (hker : KernelOnlyConstants (MarkovMixing.properColoringDist G q) (blockGen G q S)) :
    SpinGirth5.PoincareIneq (MarkovMixing.properColoringDist G q) (blockGen G q S) κ := by
  have _ := hd; have _ := hη; have _ := hη2; have _ := hA; have _ := hC; have _ := hα; have _ := hS
  set μ := MarkovMixing.properColoringDist G q
  have hμ : ∀ x, 0 ≤ μ x := properColoringDist_nonneg G
  intro f hf_cent
  by_cases hne : Nonempty {x : Fin n → Fin q // 0 < μ x}
  swap
  · have hμ0 : ∀ x, μ x = 0 := fun x =>
      le_antisymm (not_lt.mp fun hx => hne ⟨⟨x, hx⟩⟩) (hμ x)
    simp [MarkovMixing.innerPi, μ, hμ0]
  by_cases hq0 : q = 0
  · subst hq0
    rcases hne with ⟨⟨x₀, hx₀⟩⟩
    have hn0 : n = 0 := by
      by_contra hn
      exact Fin.elim0 (x₀ ⟨0, Nat.pos_of_ne_zero hn⟩)
    subst hn0
    have hsub : Subsingleton (Fin 0 → Fin 0) := inferInstance
    rw [Subsingleton.elim x₀ default] at hx₀
    have hf0 : f default = 0 := by
      have hcent : f default * 1 * μ default = 0 := by
        simpa [SpinGirth5.IsCentered, MarkovMixing.innerPi, Fintype.sum_subsingleton _ default] using hf_cent
      rcases mul_eq_zero.mp hcent with h1 | h2
      · simpa using h1
      · linarith
    simp [MarkovMixing.innerPi, hf0]
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hq0
  let V := {x : Fin n → Fin q // 0 < μ x}
  let _instNV : Nonempty V := hne
  let w : V → ℝ := fun a => Real.sqrt (μ a.1)
  have hw_pos : ∀ a : V, 0 < w a := fun a => Real.sqrt_pos.mpr a.2
  let e : V → (Fin n → Fin q) → ℝ := fun b y => if y = b.1 then (w b)⁻¹ else 0
  let M : Matrix V V ℝ := fun a b => w a * accelGen G q S (e b) a.1
  have hM_mulVec : ∀ (g : (Fin n → Fin q) → ℝ) (a : V),
      Matrix.mulVec M (fun b => w b * g b.1) a = w a * accelGen G q S g a.1 := by
    intro g a
    simp only [Matrix.mulVec, dotProduct, M]
    have hsum : (∑ b : V, w a * accelGen G q S (e b) a.1 * (w b * g b.1)) =
        w a * ∑ b : V, accelGen G q S (fun y => (w b * g b.1) * e b y) a.1 := by
      rw [mul_sum]
      refine sum_congr rfl fun b _ => ?_
      rw [accelGen_smul]; ring
    rw [hsum, ← accelGen_sum]
    congr 1
    refine accelGen_congr_pos G S _ g (fun y hy => ?_) a.2
    have heq : (∑ b : V, (w b * g b.1) * e b y) =
        ∑ b : V, if b = ⟨y, hy⟩ then g y else 0 := by
      refine sum_congr rfl fun b _ => ?_
      by_cases hb : b = ⟨y, hy⟩
      · subst hb
        simp only [e, if_pos rfl, if_pos True.intro]
        rw [mul_assoc, mul_comm (g y), ← mul_assoc, mul_inv_cancel₀ (hw_pos _).ne', one_mul]
      · have hne' : y ≠ b.1 := fun h => hb (Subtype.ext h.symm)
        simp [e, hb, hne']
    rw [heq, sum_ite_eq']
    simp only [mem_univ, ↓reduceIte]
  have hM_symm : M.IsHermitian := by
    ext a b
    simp only [Matrix.conjTranspose_apply, star_trivial]
    have he_inner : ∀ u v : V,
        w u * accelGen G q S (e v) u.1 =
          MarkovMixing.innerPi μ (e u) (accelGen G q S (e v)) := by
      intro u v
      rw [innerPi_eq_sum_pos μ hμ]
      have hterm : (∑ x : V, e u x.1 * accelGen G q S (e v) x.1 * μ x.1) =
          ∑ x : V, if x = u then w u * accelGen G q S (e v) u.1 else 0 := by
        refine sum_congr rfl fun x _ => ?_
        by_cases hx : x = u
        · subst hx
          rw [if_pos rfl]
          have hww : (w x)⁻¹ * (w x * w x) = w x := by field_simp [(hw_pos x).ne']
          have hmu : μ x.1 = w x * w x := (Real.mul_self_sqrt x.2.le).symm
          change (if x.1 = x.1 then (w x)⁻¹ else 0) * accelGen G q S (e v) x.1 * μ x.1 =
            w x * accelGen G q S (e v) x.1
          rw [if_pos rfl, hmu]
          calc (w x)⁻¹ * accelGen G q S (e v) x.1 * (w x * w x)
              = ((w x)⁻¹ * (w x * w x)) * accelGen G q S (e v) x.1 := by ring
            _ = w x * accelGen G q S (e v) x.1 := by rw [hww]
        · have hne' : x.1 ≠ u.1 := fun h => hx (Subtype.ext h)
          rw [if_neg hx]
          change (if x.1 = u.1 then (w u)⁻¹ else 0) * accelGen G q S (e v) x.1 * μ x.1 = 0
          rw [if_neg hne', zero_mul, zero_mul]
      rw [hterm, sum_ite_eq', if_pos (mem_univ _)]
    change M b a = M a b
    dsimp only [M]
    rw [he_inner b a, he_inner a b]
    dsimp only [μ]
    rw [innerPi_accelGen_symm G S (e b) (e a)]
    simp only [MarkovMixing.innerPi]
    refine sum_congr rfl fun x _ => by ring
  let b := hM_symm.eigenvectorBasis
  let lam := hM_symm.eigenvalues
  have hinner_vec : ∀ g₁ g₂ : (Fin n → Fin q) → ℝ,
      MarkovMixing.innerPi μ g₁ g₂ =
        ∑ x : V, (w x * g₁ x.1) * (w x * g₂ x.1) := by
    intro g₁ g₂
    rw [innerPi_eq_sum_pos μ hμ]
    refine sum_congr rfl fun x _ => ?_
    rw [show μ x.1 = w x * w x from (Real.mul_self_sqrt x.2.le).symm]
    ring
  have hblock_nonneg : ∀ g : (Fin n → Fin q) → ℝ,
      0 ≤ MarkovMixing.innerPi μ g (blockGen G q S g) := by
    intro g
    rw [innerPi_blockGen_eq]
    exact add_nonneg (sum_nonneg fun s _ => sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (hμ x))
      (sum_nonneg fun B _ => sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (hμ x))
  have heig_fun : ∀ j : V,
      0 ≤ lam j ∧
      (lam j = 0 → dotProduct (b j).ofLp (fun x : V => w x * f x.1) = 0) ∧
      (lam j ≠ 0 → κ * (q : ℝ) ≤ lam j) := by
    intro j
    let g : (Fin n → Fin q) → ℝ := fun y => if hy : 0 < μ y then (b j).ofLp ⟨y, hy⟩ / w ⟨y, hy⟩ else 0
    have hwg : ∀ x : V, w x * g x.1 = (b j).ofLp x := fun x => by
      have hx_sub : (⟨x.1, x.2⟩ : V) = x := Subtype.eta x x.2
      simp only [g, dif_pos x.2, hx_sub]
      field_simp [(hw_pos x).ne']
    have hMg : ∀ x : V, w x * accelGen G q S g x.1 = lam j * (b j).ofLp x := by
      intro x
      rw [← hM_mulVec g x]
      have hvec : (fun c : V => w c * g c.1) = (b j).ofLp := funext hwg
      rw [hvec]
      have hmul := congr_fun (hM_symm.mulVec_eigenvectorBasis j) x
      exact hmul
    have hLg : ∀ x : V, accelGen G q S g x.1 = lam j * g x.1 := fun x => by
      have h1 := hMg x
      rw [← hwg x] at h1
      have h2 : w x * accelGen G q S g x.1 = w x * (lam j * g x.1) := by linarith
      exact mul_left_cancel₀ (hw_pos x).ne' h2
    have hnorm_g : MarkovMixing.innerPi μ g g = 1 := by
      rw [hinner_vec g g]
      simp_rw [hwg]
      have h1 : inner ℝ (b j) (b j) = 1 := by
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow]
      have h2 : inner ℝ (b j) (b j) = ∑ x : V, (b j).ofLp x * (b j).ofLp x := by
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      linarith
    have hinner_Lg : MarkovMixing.innerPi μ g (accelGen G q S g) = lam j := by
      rw [hinner_vec g (accelGen G q S g)]
      have : (∑ x : V, (w x * g x.1) * (w x * accelGen G q S g x.1)) =
          lam j * ∑ x : V, (w x * g x.1) * (w x * g x.1) := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [hLg x]; ring
      rw [this, ← hinner_vec g g, hnorm_g, mul_one]
    have hlam_nonneg : 0 ≤ lam j := by
      have hle := blockGen_le_accelGen G S g
      have hbg := hblock_nonneg g
      linarith
    refine ⟨hlam_nonneg, ?_, ?_⟩
    · intro hlam0
      have hL0 : MarkovMixing.innerPi μ g (accelGen G q S g) = 0 := by rw [hinner_Lg, hlam0]
      have hB0 : MarkovMixing.innerPi μ g (blockGen G q S g) = 0 := by
        have hle := blockGen_le_accelGen G S g
        have hbg := hblock_nonneg g
        linarith
      have hker_g : ∀ x, 0 < μ x → blockGen G q S g x = 0 := by
        intro x hx
        rw [innerPi_blockGen_eq] at hB0
        change ∑ s ∈ S, ∑ y, (g y - SpinGirth5.condExp μ (univ.erase s) g y) ^ 2 * μ y +
          ∑ B ∈ blocks G S, ∑ y, (g y - SpinGirth5.condExp μ (univ \ B) g y) ^ 2 * μ y = 0 at hB0
        have hsum_s_nonneg : ∀ s ∈ S, 0 ≤ ∑ y, (g y - SpinGirth5.condExp μ (univ.erase s) g y) ^ 2 * μ y :=
          fun _ _ => sum_nonneg fun y _ => mul_nonneg (sq_nonneg _) (hμ y)
        have hsum_B_nonneg : ∀ B ∈ blocks G S, 0 ≤ ∑ y, (g y - SpinGirth5.condExp μ (univ \ B) g y) ^ 2 * μ y :=
          fun _ _ => sum_nonneg fun y _ => mul_nonneg (sq_nonneg _) (hμ y)
        have hS_total_nn : 0 ≤ ∑ s ∈ S, ∑ y, (g y - SpinGirth5.condExp μ (univ.erase s) g y) ^ 2 * μ y :=
          sum_nonneg hsum_s_nonneg
        have hB_total_nn : 0 ≤ ∑ B ∈ blocks G S, ∑ y, (g y - SpinGirth5.condExp μ (univ \ B) g y) ^ 2 * μ y :=
          sum_nonneg hsum_B_nonneg
        simp only [blockGen, SpinGirth5.singleLap, SpinGirth5.heatBath, blockLap]
        have hS_zero : ∑ s ∈ S, (g x - SpinGirth5.condExp μ (univ.erase s) g x) = 0 := by
          refine sum_eq_zero fun s hs => ?_
          have hnn := hsum_s_nonneg s hs
          have hs_le := single_le_sum hsum_s_nonneg hs
          have hsum_s0 : (∑ y, (g y - SpinGirth5.condExp μ (univ.erase s) g y) ^ 2 * μ y) = 0 := by linarith
          have hx_le := single_le_sum (f := fun y => (g y - SpinGirth5.condExp μ (univ.erase s) g y) ^ 2 * μ y)
            (fun y _ => mul_nonneg (sq_nonneg _) (hμ y)) (mem_univ x)
          have hx_nn := mul_nonneg (sq_nonneg (g x - SpinGirth5.condExp μ (univ.erase s) g x)) (hμ x)
          have hsq0 : (g x - SpinGirth5.condExp μ (univ.erase s) g x) ^ 2 * μ x = 0 := by linarith
          rcases mul_eq_zero.mp hsq0 with h1 | h2
          · exact sq_eq_zero_iff.mp h1
          · linarith
        have hB_zero : ∑ B ∈ blocks G S, (g x - SpinGirth5.condExp μ (univ \ B) g x) = 0 := by
          refine sum_eq_zero fun B hB => ?_
          have hnn := hsum_B_nonneg B hB
          have hB_le := single_le_sum hsum_B_nonneg hB
          have hsum_B0 : (∑ y, (g y - SpinGirth5.condExp μ (univ \ B) g y) ^ 2 * μ y) = 0 := by linarith
          have hx_le := single_le_sum (f := fun y => (g y - SpinGirth5.condExp μ (univ \ B) g y) ^ 2 * μ y)
            (fun y _ => mul_nonneg (sq_nonneg _) (hμ y)) (mem_univ x)
          have hx_nn := mul_nonneg (sq_nonneg (g x - SpinGirth5.condExp μ (univ \ B) g x)) (hμ x)
          have hsq0 : (g x - SpinGirth5.condExp μ (univ \ B) g x) ^ 2 * μ x = 0 := by linarith
          rcases mul_eq_zero.mp hsq0 with h1 | h2
          · exact sq_eq_zero_iff.mp h1
          · linarith
        rw [hS_zero, hB_zero, add_zero]
      obtain ⟨c, hc⟩ := hker g hker_g
      have hdot : dotProduct (b j).ofLp (fun x : V => w x * f x.1) =
          c * MarkovMixing.innerPi μ f (fun _ => 1) := by
        rw [dotProduct, hinner_vec f (fun _ => 1), mul_sum]
        refine sum_congr rfl fun x _ => ?_
        rw [← hwg x, hc x.1 x.2]; ring
      rw [hdot, show MarkovMixing.innerPi μ f (fun _ => 1) = 0 from hf_cent, mul_zero]
    · intro hlam_ne
      have hlam_pos : 0 < lam j := lt_of_le_of_ne hlam_nonneg (Ne.symm hlam_ne)
      have hBoch := hBochner g
      have hLL : ∀ x : V, accelGen G q S (accelGen G q S g) x.1 = lam j ^ 2 * g x.1 := fun x => by
        rw [accelGen_congr_pos G S _ (fun y => lam j * g y) (fun y hy => hLg ⟨y, hy⟩) x.2]
        rw [accelGen_smul, hLg x]; ring
      have hboch_eq : MarkovMixing.innerPi μ g (bochnerOp G q S κ g) = lam j ^ 2 - κ * (q : ℝ) * lam j := by
        rw [hinner_vec g (bochnerOp G q S κ g)]
        have : (∑ x : V, (w x * g x.1) * (w x * bochnerOp G q S κ g x.1)) =
            (lam j ^ 2 - κ * (q : ℝ) * lam j) * ∑ x : V, (w x * g x.1) * (w x * g x.1) := by
          rw [mul_sum]
          refine sum_congr rfl fun x _ => ?_
          simp only [bochnerOp, hLL x, hLg x]; ring
        rw [this, ← hinner_vec g g, hnorm_g, mul_one]
      rw [hboch_eq] at hBoch
      have hmul : κ * (q : ℝ) * lam j ≤ lam j * lam j := by linarith
      exact le_of_mul_le_mul_right hmul hlam_pos
  let v : EuclideanSpace ℝ V := WithLp.toLp 2 (fun x : V => w x * f x.1)
  have hv_norm : MarkovMixing.innerPi μ f f = ∑ j : V, (inner ℝ (b j) v) ^ 2 := by
    rw [hinner_vec f f]
    have h1 : (∑ x : V, (w x * f x.1) * (w x * f x.1)) = ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct]
      rfl
    rw [h1, ← b.sum_sq_norm_inner_right v]
    simp [Real.norm_eq_abs, sq_abs, real_inner_comm]
  have hv_L : MarkovMixing.innerPi μ f (accelGen G q S f) = ∑ j : V, lam j * (inner ℝ (b j) v) ^ 2 := by
    rw [hinner_vec f (accelGen G q S f)]
    have hMv : (∑ x : V, (w x * f x.1) * (w x * accelGen G q S f x.1)) =
        inner ℝ v (WithLp.toLp 2 (Matrix.mulVec M v.ofLp)) := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, v]
      refine sum_congr rfl fun x _ => ?_
      rw [hM_mulVec f x]; ring
    rw [hMv]
    have hv_rep : v = ∑ j : V, (inner ℝ (b j) v) • b j := (b.sum_repr' v).symm
    have hM_rep : WithLp.toLp 2 (Matrix.mulVec M v.ofLp) = ∑ j : V, (inner ℝ (b j) v * lam j) • b j := by
      apply PiLp.ext fun x => ?_
      have h1 : (WithLp.toLp 2 (Matrix.mulVec M v.ofLp)).ofLp x = (Matrix.mulVec M v.ofLp) x := rfl
      have h2 : v.ofLp = ∑ j : V, (inner ℝ (b j) v) • (b j).ofLp := by
        have hv2 := congr_arg WithLp.ofLp hv_rep
        simpa [WithLp.ofLp_sum, WithLp.ofLp_smul] using hv2
      rw [h1, h2, Matrix.mulVec_sum]
      simp only [Matrix.mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        WithLp.ofLp_sum, WithLp.ofLp_smul]
      refine sum_congr rfl fun j _ => ?_
      have hbj := congr_fun (hM_symm.mulVec_eigenvectorBasis j) x
      simp only [Pi.smul_apply, smul_eq_mul] at hbj
      rw [hbj]; ring
    rw [hM_rep, inner_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, real_inner_comm v (b j)]; ring
  have hmain : κ * (q : ℝ) * MarkovMixing.innerPi μ f f ≤
      MarkovMixing.innerPi μ f (accelGen G q S f) := by
    rw [hv_norm, hv_L, mul_sum]
    refine sum_le_sum fun j _ => ?_
    obtain ⟨_, h0, hne0⟩ := heig_fun j
    by_cases hlj : lam j = 0
    · have hinner0 : inner ℝ (b j) v = 0 := by
        have hdot := h0 hlj
        simpa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, v, mul_comm] using hdot
      simp [hlj, hinner0]
    · exact mul_le_mul_of_nonneg_right (hne0 hlj) (sq_nonneg _)
  have hle_block := accelGen_le_q_mul_blockGen G S f
  have hq_mul : (q : ℝ) * (κ * MarkovMixing.innerPi μ f f) ≤
      (q : ℝ) * MarkovMixing.innerPi μ f (blockGen G q S f) := by linarith
  exact le_of_mul_le_mul_left hq_mul hq_pos

end GnpColoring

theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) (d η A C D κ : ℝ)
    (S : Finset (Fin n)) (hd : 0 < d) (hη : 0 < η) (hη2 : η < 1 / 2) (hA : 0 < A) (hC : 0 < C)
    (hα : 1 < GnpColoring.alphaW C d)
    (hS : GnpColoring.IsValidPartition G d η A C D S)
    (hBochner : ∀ f : (Fin n → Fin q) → ℝ,
      0 ≤ MarkovMixing.innerPi (MarkovMixing.properColoringDist G q) f (GnpColoring.bochnerOp G q S κ f))
    (hker : GnpColoring.KernelOnlyConstants (MarkovMixing.properColoringDist G q) (GnpColoring.blockGen G q S)) :
    SpinGirth5.PoincareIneq (MarkovMixing.properColoringDist G q) (GnpColoring.blockGen G q S) κ :=
  GnpColoring.lemma_3_4 G q d η A C D κ S hd hη hη2 hA hC hα hS hBochner hker
