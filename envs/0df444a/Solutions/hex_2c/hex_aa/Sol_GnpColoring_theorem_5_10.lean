-- Prove2me | solution 1 for GnpColoring.theorem_5_10
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-12-19T05:06:47.490396+00:00
-- url     : https://prove2.me/submissions/296b0e2e-eeb9-4470-a3f7-12b2dafef320

import Mathlib
import Definitions.hex_73.hex_67.Def_GnpColoring_IsValidPartition
import Definitions.hex_22.hex_bf.Def_GnpColoring_blockGen
import Definitions.hex_cd.hex_1f.Def_GnpColoring_blocks
import Definitions.hex_dd.hex_c0.Def_GnpColoring_IsFeasible
import Definitions.hex_9d.hex_6c.Def_GnpColoring_RelaxBound
import Definitions.hex_65.hex_cb.Def_GnpColoring_alphaW
import Definitions.hex_7b.hex_7a.Def_mm_transport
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

private lemma sum_condExp_eq {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Λ : Finset V) (g : (V → Fin q) → ℝ) :
    ∑ x : V → Fin q, μ x * SpinGirth5.condExp μ Λ g x = ∑ x : V → Fin q, μ x * g x := by
  have h1 : (∑ x : V → Fin q, μ x * SpinGirth5.condExp μ Λ g x) =
      MarkovMixing.innerPi μ (fun _ => 1) (SpinGirth5.condExp μ Λ g) := by
    simp only [MarkovMixing.innerPi]
    refine sum_congr rfl fun x _ => by ring
  rw [h1, innerPi_condExp_symm μ hμ Λ]
  simp only [MarkovMixing.innerPi]
  refine sum_congr rfl fun x _ => ?_
  by_cases hZ : (∑ z ∈ univ.filter (fun z : V → Fin q => ∀ w ∈ Λ, z w = x w), μ z) = 0
  · have hμx : μ x = 0 := by
      have hxF : x ∈ univ.filter (fun z : V → Fin q => ∀ w ∈ Λ, z w = x w) := by simp
      linarith [single_le_sum (fun z _ => hμ z) hxF, hμ x]
    simp [hμx]
  · have hce1 : SpinGirth5.condExp μ Λ (fun _ => 1) x = 1 := by
      simp only [SpinGirth5.condExp, mul_one, div_self hZ]
    rw [hce1]; ring

private lemma sum_sq_condExp_eq {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}
    (μ : (V → Fin q) → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Λ : Finset V) (f : (V → Fin q) → ℝ) :
    ∑ x : V → Fin q, μ x * SpinGirth5.condExp μ Λ f x ^ 2 =
      MarkovMixing.innerPi μ f (SpinGirth5.condExp μ Λ f) := by
  have h1 : (∑ x : V → Fin q, μ x * SpinGirth5.condExp μ Λ f x ^ 2) =
      MarkovMixing.innerPi μ (SpinGirth5.condExp μ Λ f) (SpinGirth5.condExp μ Λ f) := by
    simp only [MarkovMixing.innerPi]
    refine sum_congr rfl fun x _ => by ring
  rw [h1, innerPi_condExp_symm μ hμ Λ]
  simp only [MarkovMixing.innerPi]
  refine sum_congr rfl fun x _ => ?_
  set F := univ.filter (fun y : V → Fin q => ∀ w ∈ Λ, y w = x w)
  set Z := ∑ y ∈ F, μ y
  by_cases hZ : Z = 0
  · have hμx : μ x = 0 := by
      have hxF : x ∈ F := by simp [F]
      linarith [single_le_sum (fun z _ => hμ z) hxF, hμ x]
    simp [hμx]
  · have hfilt : ∀ y ∈ F, SpinGirth5.condExp μ Λ f y = SpinGirth5.condExp μ Λ f x := by
      intro y hy; rw [mem_filter] at hy
      have hfe : (univ.filter fun z : V → Fin q => ∀ w ∈ Λ, z w = y w) = F := by
        ext z; simp only [F, mem_filter, mem_univ, true_and]
        exact ⟨fun hz w hw => (hz w hw).trans (hy.2 w hw), fun hz w hw => (hz w hw).trans (hy.2 w hw).symm⟩
      dsimp only [SpinGirth5.condExp]
      rw [hfe]
    have hce : SpinGirth5.condExp μ Λ (SpinGirth5.condExp μ Λ f) x = SpinGirth5.condExp μ Λ f x := by
      have hnum : (∑ y ∈ F, μ y * SpinGirth5.condExp μ Λ f y) = Z * SpinGirth5.condExp μ Λ f x := by
        calc (∑ y ∈ F, μ y * SpinGirth5.condExp μ Λ f y)
            = ∑ y ∈ F, μ y * SpinGirth5.condExp μ Λ f x := sum_congr rfl fun y hy => by rw [hfilt y hy]
          _ = Z * SpinGirth5.condExp μ Λ f x := by rw [← sum_mul]
      dsimp only [SpinGirth5.condExp]
      show (∑ y ∈ F, μ y * SpinGirth5.condExp μ Λ f y) / Z = (∑ y ∈ F, μ y * f y) / Z
      rw [hnum, mul_div_cancel_left₀ _ hZ]
      rfl
    rw [hce]; ring

private lemma expect_pin_eq_condExp {n q : ℕ} (μ : (Fin n → Fin q) → ℝ)
    (Λ : Finset (Fin n)) (x : Fin n → Fin q) (X : (Fin n → Fin q) → ℝ) :
    expect (SpinGirth5.pin μ Λ x) X = SpinGirth5.condExp μ Λ X x := by
  simp only [expect, SpinGirth5.pin, SpinGirth5.condExp, ite_mul, zero_mul]
  rw [← sum_filter, div_eq_mul_inv, sum_mul]
  refine sum_congr (by ext σ; simp) fun σ _ => ?_
  ring

private lemma sum_variance_pin_eq {n q : ℕ} (μ : (Fin n → Fin q) → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (B : Finset (Fin n)) (f : (Fin n → Fin q) → ℝ) :
    ∑ x : Fin n → Fin q, μ x * variance (SpinGirth5.pin μ (univ \ B) x) f =
      MarkovMixing.innerPi μ f (blockLap μ B f) := by
  simp only [variance, expect_pin_eq_condExp, mul_sub, sum_sub_distrib]
  rw [sum_condExp_eq μ hμ (univ \ B) (fun y => f y ^ 2), sum_sq_condExp_eq μ hμ (univ \ B) f]
  simp only [MarkovMixing.innerPi, blockLap, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => by ring

private lemma condVar_pin_eq_condVar {n q : ℕ} (μ : (Fin n → Fin q) → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    {B : Finset (Fin n)} {v : Fin n} (hv : v ∈ B) (x y : Fin n → Fin q)
    (hxy : ∀ w ∈ univ \ B, y w = x w) (hx : 0 < μ x) (f : (Fin n → Fin q) → ℝ) :
    condVar (SpinGirth5.pin μ (univ \ B) x) {v} f y = condVar μ {v} f y := by
  have hZ : 0 < ∑ z ∈ univ.filter (fun z : Fin n → Fin q => ∀ w ∈ univ \ B, z w = x w), μ z := by
    have hxF : x ∈ univ.filter (fun z : Fin n → Fin q => ∀ w ∈ univ \ B, z w = x w) := by simp
    exact lt_of_lt_of_le hx (single_le_sum (fun z _ => hμ z) hxF)
  have hce : ∀ g : (Fin n → Fin q) → ℝ,
      SpinGirth5.condExp (SpinGirth5.pin μ (univ \ B) x) (univ \ {v}) g y =
        SpinGirth5.condExp μ (univ \ {v}) g y := by
    intro g
    dsimp only [SpinGirth5.condExp]
    have hsub : ∀ z ∈ univ.filter (fun z : Fin n → Fin q => ∀ w ∈ univ \ {v}, z w = y w),
        ∀ w ∈ univ \ B, z w = x w := by
      intro z hz w hw
      rw [mem_filter] at hz
      have hwv : w ≠ v := fun h => (mem_sdiff.mp hw).2 (h ▸ hv)
      exact (hz.2 w (mem_sdiff.mpr ⟨mem_univ _, by simpa using hwv⟩)).trans (hxy w hw)
    have hnum : (∑ z ∈ univ.filter (fun z : Fin n → Fin q => ∀ w ∈ univ \ {v}, z w = y w),
        SpinGirth5.pin μ (univ \ B) x z * g z) =
        (∑ z ∈ univ.filter (fun z : Fin n → Fin q => ∀ w ∈ univ \ {v}, z w = y w), μ z * g z) /
          ∑ z ∈ univ.filter (fun z : Fin n → Fin q => ∀ w ∈ univ \ B, z w = x w), μ z := by
      rw [div_eq_mul_inv, sum_mul]
      refine sum_congr rfl fun z hz => ?_
      simp only [SpinGirth5.pin, if_pos (hsub z hz), div_eq_mul_inv]
      rw [mul_right_comm]
      congr 1; congr 1; congr 1
      exact Finset.filter_congr_decidable _ _ _
    have hden : (∑ z ∈ univ.filter (fun z : Fin n → Fin q => ∀ w ∈ univ \ {v}, z w = y w),
        SpinGirth5.pin μ (univ \ B) x z) =
        (∑ z ∈ univ.filter (fun z : Fin n → Fin q => ∀ w ∈ univ \ {v}, z w = y w), μ z) /
          ∑ z ∈ univ.filter (fun z : Fin n → Fin q => ∀ w ∈ univ \ B, z w = x w), μ z := by
      rw [div_eq_mul_inv, sum_mul]
      refine sum_congr rfl fun z hz => ?_
      simp only [SpinGirth5.pin, if_pos (hsub z hz), div_eq_mul_inv]
      congr 1; congr 1; congr 1
      exact Finset.filter_congr_decidable _ _ _
    have hnum' : (∑ z ∈ univ.filter (fun z : Fin n → Fin q => ∀ w ∈ univ \ {v}, z w = y w),
        SpinGirth5.pin μ (univ \ B) x z * g z) /
        (∑ z ∈ univ.filter (fun z : Fin n → Fin q => ∀ w ∈ univ \ {v}, z w = y w),
          SpinGirth5.pin μ (univ \ B) x z) =
        (∑ z ∈ univ.filter (fun z : Fin n → Fin q => ∀ w ∈ univ \ {v}, z w = y w), μ z * g z) /
        (∑ z ∈ univ.filter (fun z : Fin n → Fin q => ∀ w ∈ univ \ {v}, z w = y w), μ z) := by
      rw [hnum, hden, div_div_div_cancel_right₀]
      intro h0
      exact hZ.ne' (by convert h0 using 1)
    convert hnum' using 2 <;> refine sum_congr (Finset.filter_congr_decidable _ _ _) fun _ _ => rfl
  simp only [condVar, hce]

private lemma sum_expect_condVar_pin_eq {n q : ℕ} (μ : (Fin n → Fin q) → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    {B : Finset (Fin n)} {v : Fin n} (hv : v ∈ B) (f : (Fin n → Fin q) → ℝ) :
    ∑ x : Fin n → Fin q, μ x * expect (SpinGirth5.pin μ (univ \ B) x)
        (condVar (SpinGirth5.pin μ (univ \ B) x) {v} f) =
      MarkovMixing.innerPi μ f (SpinGirth5.singleLap μ v f) := by
  have h1 : (∑ x : Fin n → Fin q, μ x * expect (SpinGirth5.pin μ (univ \ B) x)
      (condVar (SpinGirth5.pin μ (univ \ B) x) {v} f)) =
      ∑ x : Fin n → Fin q, μ x * SpinGirth5.condExp μ (univ \ B) (condVar μ {v} f) x := by
    refine sum_congr rfl fun x _ => ?_
    by_cases hx : 0 < μ x
    · rw [← expect_pin_eq_condExp]
      congr 1
      refine sum_congr rfl fun σ _ => ?_
      by_cases hσ : ∀ w ∈ univ \ B, σ w = x w
      · rw [condVar_pin_eq_condVar μ hμ hv x σ hσ hx f]
      · dsimp only [SpinGirth5.pin]; rw [if_neg hσ, zero_mul, zero_mul]
    · have h0 : μ x = 0 := le_antisymm (not_lt.mp hx) (hμ x)
      simp [h0]
  rw [h1, sum_condExp_eq μ hμ (univ \ B) (condVar μ {v} f)]
  have hmem : univ \ ({v} : Finset (Fin n)) = univ.erase v := by
    ext w; simp [and_comm]
  simp only [condVar, hmem, mul_sub, sum_sub_distrib]
  rw [sum_condExp_eq μ hμ (univ.erase v) (fun y => f y ^ 2), sum_sq_condExp_eq μ hμ (univ.erase v) f]
  simp only [MarkovMixing.innerPi, SpinGirth5.singleLap, SpinGirth5.heatBath, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => by ring

private lemma blockOf_self {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) {v : Fin n} (hv : v ∉ S) :
    v ∈ blockOf G S v := by
  simp only [blockOf, mem_filter, mem_univ, true_and]
  exact ⟨hv, SimpleGraph.Walk.nil, fun w hw => by simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw; exact hw ▸ hv⟩

private lemma blockOf_eq_of_mem {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) {u v : Fin n}
    (hu : u ∈ blockOf G S v) : blockOf G S u = blockOf G S v := by
  simp only [blockOf, mem_filter, mem_univ, true_and] at hu
  rcases hu with ⟨hv, p, hp⟩
  have huS : u ∉ S := hp u p.end_mem_support
  ext w
  simp only [blockOf, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨_, q, hq⟩
    refine ⟨hv, p.append q, fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
    rcases hz with hzp | hzq
    · exact hp z hzp
    · exact hq z (List.mem_of_mem_tail hzq)
  · rintro ⟨_, q, hq⟩
    refine ⟨huS, p.reverse.append q, fun z hz => ?_⟩
    rw [SimpleGraph.Walk.support_append, List.mem_append] at hz
    rcases hz with hzp | hzq
    · rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hzp
      exact hp z hzp
    · exact hq z (List.mem_of_mem_tail hzq)

private lemma blockOf_disjoint_S {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) {v : Fin n} :
    Disjoint S (blockOf G S v) := by
  rw [disjoint_left]
  intro s hs hsb
  simp only [blockOf, mem_filter, mem_univ, true_and] at hsb
  rcases hsb with ⟨_, p, hp⟩
  exact hp s p.end_mem_support hs

private lemma sum_blocks_add_S {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) (g : Fin n → ℝ) :
    ∑ s ∈ S, g s + ∑ B ∈ blocks G S, ∑ v ∈ B, g v = ∑ v : Fin n, g v := by
  have hdisj_B : (blocks G S : Set (Finset (Fin n))).PairwiseDisjoint id := by
    intro B₁ hB₁ B₂ hB₂ hne
    dsimp only [Function.onFun, id_eq]
    rw [disjoint_left]
    intro x hx₁ hx₂
    rw [mem_coe, blocks, mem_image] at hB₁ hB₂
    rcases hB₁ with ⟨v₁, _, rfl⟩
    rcases hB₂ with ⟨v₂, _, rfl⟩
    have h1 := blockOf_eq_of_mem G S hx₁
    have h2 := blockOf_eq_of_mem G S hx₂
    exact hne (h1.symm.trans h2)
  have hbiUnion : (blocks G S).biUnion id = univ \ S := by
    ext v
    simp only [mem_biUnion, id_eq, mem_sdiff, mem_univ, true_and, blocks, mem_image, mem_filter]
    constructor
    · rintro ⟨B, ⟨u, _, rfl⟩, hvB⟩
      exact disjoint_right.mp (blockOf_disjoint_S G S) hvB
    · intro hv
      exact ⟨blockOf G S v, ⟨v, hv, rfl⟩, blockOf_self G S hv⟩
  have hbi : ∑ B ∈ blocks G S, ∑ v ∈ B, g v = ∑ v ∈ (blocks G S).biUnion id, g v :=
    (sum_biUnion hdisj_B).symm
  rw [hbi, hbiUnion, add_comm, sum_sdiff (subset_univ S)]

theorem theorem_5_10 {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) (d η A C D : ℝ)
    (S : Finset (Fin n)) (hd : 0 < d) (hη : 0 < η) (hη2 : η < 1 / 2) (hA : 0 < A) (hC : 0 < C)
    (hα : 1 < alphaW C d)
    (hS : IsValidPartition G d η A C D S)
    (hne : Nonempty {σ : Fin n → Fin q // MarkovMixing.IsProperColoring G σ})
    (γ Tstar : ℝ) (hγ : 0 < γ) (hT : 1 ≤ Tstar)
    (hgap : SpinGirth5.PoincareIneq (MarkovMixing.properColoringDist G q) (blockGen G q S) γ)
    (hrel : ∀ B ∈ blocks G S, ∀ x : Fin n → Fin q, IsFeasible G q B x → RelaxBound G q B x Tstar) :
    SpinGirth5.PoincareIneq (MarkovMixing.properColoringDist G q) (SpinGirth5.lapSum (MarkovMixing.properColoringDist G q) univ) (γ / Tstar) ∧
      SpinGirth5.PoincareIneq (MarkovMixing.properColoringDist G q)
        (fun f x => f x - (n : ℝ)⁻¹ * ∑ v, SpinGirth5.heatBath (MarkovMixing.properColoringDist G q) v f x)
        (γ / (n * Tstar)) := by
  have _ := hd; have _ := hη; have _ := hη2; have _ := hA; have _ := hC; have _ := hα; have _ := hS; have _ := hγ
  set μ := MarkovMixing.properColoringDist G q
  have hμ := properColoringDist_nonneg (q := q) G
  have hT_pos : 0 < Tstar := by linarith
  have hlap_cent : ∀ f : (Fin n → Fin q) → ℝ, SpinGirth5.IsCentered μ f →
      γ / Tstar * MarkovMixing.innerPi μ f f ≤
        MarkovMixing.innerPi μ f (SpinGirth5.lapSum μ univ f) := by
    intro f hf
    have hbg : MarkovMixing.innerPi μ f (blockGen G q S f) =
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
    have hsingle_nonneg : ∀ v : Fin n, 0 ≤ MarkovMixing.innerPi μ f (SpinGirth5.singleLap μ v f) := by
      intro v
      have hpos : MarkovMixing.innerPi μ f (SpinGirth5.singleLap μ v f) =
          ∑ x, (f x - SpinGirth5.condExp μ (univ.erase v) f x) ^ 2 * μ x := by
        have heq1 : MarkovMixing.innerPi μ (SpinGirth5.condExp μ (univ.erase v) f)
            (SpinGirth5.singleLap μ v f) = 0 := by
          have hs : MarkovMixing.innerPi μ (SpinGirth5.condExp μ (univ.erase v) f)
              (SpinGirth5.singleLap μ v f) =
              MarkovMixing.innerPi μ (SpinGirth5.condExp μ (univ.erase v) f) f -
              MarkovMixing.innerPi μ (SpinGirth5.condExp μ (univ.erase v) f)
                (SpinGirth5.condExp μ (univ.erase v) f) := by
            simp only [MarkovMixing.innerPi, SpinGirth5.singleLap, SpinGirth5.heatBath, ← sum_sub_distrib]
            refine sum_congr rfl fun x _ => by ring
          have hsq' : MarkovMixing.innerPi μ (SpinGirth5.condExp μ (univ.erase v) f)
              (SpinGirth5.condExp μ (univ.erase v) f) =
              ∑ x, μ x * SpinGirth5.condExp μ (univ.erase v) f x ^ 2 := by
            simp only [MarkovMixing.innerPi]
            refine sum_congr rfl fun x _ => by ring
          rw [hs, ← innerPi_condExp_symm μ hμ (univ.erase v) f f, hsq', sum_sq_condExp_eq μ hμ (univ.erase v) f, sub_self]
        have hdiff : MarkovMixing.innerPi μ f (SpinGirth5.singleLap μ v f) -
            ∑ x, (f x - SpinGirth5.condExp μ (univ.erase v) f x) ^ 2 * μ x =
            MarkovMixing.innerPi μ (SpinGirth5.condExp μ (univ.erase v) f)
              (SpinGirth5.singleLap μ v f) := by
          simp only [MarkovMixing.innerPi, SpinGirth5.singleLap, SpinGirth5.heatBath, ← sum_sub_distrib]
          refine sum_congr rfl fun x _ => by ring
        linarith
      rw [hpos]
      exact sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (hμ x)
    have hB_le : ∀ B ∈ blocks G S,
        MarkovMixing.innerPi μ f (blockLap μ B f) ≤
          Tstar * ∑ v ∈ B, MarkovMixing.innerPi μ f (SpinGirth5.singleLap μ v f) := by
      intro B hB
      rw [← sum_variance_pin_eq μ hμ B f]
      have hterm : ∑ x : Fin n → Fin q, μ x * variance (SpinGirth5.pin μ (univ \ B) x) f ≤
          ∑ x : Fin n → Fin q, μ x * (Tstar * ∑ v ∈ B, expect (SpinGirth5.pin μ (univ \ B) x)
            (condVar (SpinGirth5.pin μ (univ \ B) x) {v} f)) := by
        refine sum_le_sum fun x _ => ?_
        by_cases hx : 0 < μ x
        · have hx_feas : IsFeasible G q B x :=
            ⟨x, (properColoringDist_pos_iff G x).mp hx, fun _ _ => rfl⟩
          exact mul_le_mul_of_nonneg_left (hrel B hB x hx_feas f) hx.le
        · have h0 : μ x = 0 := le_antisymm (not_lt.mp hx) (hμ x)
          simp [h0]
      refine le_trans hterm ?_
      have hswap : (∑ x : Fin n → Fin q, μ x * (Tstar * ∑ v ∈ B, expect (SpinGirth5.pin μ (univ \ B) x)
          (condVar (SpinGirth5.pin μ (univ \ B) x) {v} f))) =
          Tstar * ∑ v ∈ B, ∑ x : Fin n → Fin q, μ x * expect (SpinGirth5.pin μ (univ \ B) x)
            (condVar (SpinGirth5.pin μ (univ \ B) x) {v} f) := by
        rw [mul_sum]
        simp_rw [mul_sum, ← mul_assoc]
        rw [sum_comm]
        refine sum_congr rfl fun v _ => sum_congr rfl fun x _ => by ring
      rw [hswap]
      exact mul_le_mul_of_nonneg_left
        (le_of_eq (sum_congr rfl fun v hv => sum_expect_condVar_pin_eq μ hμ hv f)) hT_pos.le
    have hblock_le : MarkovMixing.innerPi μ f (blockGen G q S f) ≤
        Tstar * MarkovMixing.innerPi μ f (SpinGirth5.lapSum μ univ f) := by
      rw [hbg]
      have h1 : ∑ s ∈ S, MarkovMixing.innerPi μ f (SpinGirth5.singleLap μ s f) ≤
          Tstar * ∑ s ∈ S, MarkovMixing.innerPi μ f (SpinGirth5.singleLap μ s f) :=
        le_mul_of_one_le_left (sum_nonneg fun s _ => hsingle_nonneg s) hT
      have h2 : ∑ B ∈ blocks G S, MarkovMixing.innerPi μ f (blockLap μ B f) ≤
          Tstar * ∑ B ∈ blocks G S, ∑ v ∈ B, MarkovMixing.innerPi μ f (SpinGirth5.singleLap μ v f) := by
        rw [mul_sum]
        exact sum_le_sum hB_le
      have hsum_eq : ∑ s ∈ S, MarkovMixing.innerPi μ f (SpinGirth5.singleLap μ s f) +
          ∑ B ∈ blocks G S, ∑ v ∈ B, MarkovMixing.innerPi μ f (SpinGirth5.singleLap μ v f) =
          MarkovMixing.innerPi μ f (SpinGirth5.lapSum μ univ f) := by
        rw [sum_blocks_add_S G S (fun v => MarkovMixing.innerPi μ f (SpinGirth5.singleLap μ v f))]
        simp only [MarkovMixing.innerPi, SpinGirth5.lapSum]
        have hx : ∀ x, f x * (∑ u : Fin n, SpinGirth5.singleLap μ u f x) * μ x =
            ∑ u : Fin n, f x * SpinGirth5.singleLap μ u f x * μ x := fun x => by
          simp_rw [mul_sum, sum_mul]
        rw [sum_congr rfl fun x _ => hx x]
        exact sum_comm
      have hmul : Tstar * ∑ s ∈ S, MarkovMixing.innerPi μ f (SpinGirth5.singleLap μ s f) +
          Tstar * ∑ B ∈ blocks G S, ∑ v ∈ B, MarkovMixing.innerPi μ f (SpinGirth5.singleLap μ v f) =
          Tstar * MarkovMixing.innerPi μ f (SpinGirth5.lapSum μ univ f) := by
        rw [← mul_add, hsum_eq]
      linarith
    have hgam := hgap f hf
    rw [div_mul_eq_mul_div, div_le_iff₀ hT_pos]
    linarith
  refine ⟨hlap_cent, ?_⟩
  intro f hf
  by_cases hn0 : n = 0
  · subst hn0
    rcases hne with ⟨⟨x₀, hx₀⟩⟩
    have hsub : Subsingleton (Fin 0 → Fin q) := inferInstance
    rw [Subsingleton.elim x₀ default] at hx₀
    have hμ0 : 0 < μ default := (properColoringDist_pos_iff G default).mpr hx₀
    have hf0 : f default = 0 := by
      have hcent : f default * 1 * μ default = 0 := by
        simpa [SpinGirth5.IsCentered, MarkovMixing.innerPi, Fintype.sum_subsingleton _ default] using hf
      rcases mul_eq_zero.mp hcent with h1 | h2
      · simpa using h1
      · linarith
    simp [MarkovMixing.innerPi, hf0]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn0
  have heq : (fun x => f x - (n : ℝ)⁻¹ * ∑ v : Fin n, SpinGirth5.heatBath μ v f x) =
      fun x => (n : ℝ)⁻¹ * SpinGirth5.lapSum μ univ f x := by
    ext x
    simp only [SpinGirth5.lapSum, SpinGirth5.singleLap, sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']
  have hinner : MarkovMixing.innerPi μ f (fun x => f x - (n : ℝ)⁻¹ * ∑ v : Fin n, SpinGirth5.heatBath μ v f x) =
      (n : ℝ)⁻¹ * MarkovMixing.innerPi μ f (SpinGirth5.lapSum μ univ f) := by
    rw [heq]
    simp only [MarkovMixing.innerPi, mul_sum]
    refine sum_congr rfl fun x _ => by ring
  change γ / ((n : ℝ) * Tstar) * MarkovMixing.innerPi μ f f ≤
    MarkovMixing.innerPi μ f (fun x => f x - (n : ℝ)⁻¹ * ∑ v : Fin n, SpinGirth5.heatBath μ v f x)
  rw [hinner]
  have h1 := hlap_cent f hf
  calc γ / ((n : ℝ) * Tstar) * MarkovMixing.innerPi μ f f
      = (n : ℝ)⁻¹ * (γ / Tstar * MarkovMixing.innerPi μ f f) := by ring
    _ ≤ (n : ℝ)⁻¹ * MarkovMixing.innerPi μ f (SpinGirth5.lapSum μ univ f) :=
      mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hn_pos.le)

end GnpColoring

theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (q : ℕ) (d η A C D : ℝ)
    (S : Finset (Fin n)) (hd : 0 < d) (hη : 0 < η) (hη2 : η < 1 / 2) (hA : 0 < A) (hC : 0 < C)
    (hα : 1 < GnpColoring.alphaW C d)
    (hS : GnpColoring.IsValidPartition G d η A C D S)
    (hne : Nonempty {σ : Fin n → Fin q // MarkovMixing.IsProperColoring G σ})
    (γ Tstar : ℝ) (hγ : 0 < γ) (hT : 1 ≤ Tstar)
    (hgap : SpinGirth5.PoincareIneq (MarkovMixing.properColoringDist G q) (GnpColoring.blockGen G q S) γ)
    (hrel : ∀ B ∈ GnpColoring.blocks G S, ∀ x : Fin n → Fin q, GnpColoring.IsFeasible G q B x → GnpColoring.RelaxBound G q B x Tstar) :
    SpinGirth5.PoincareIneq (MarkovMixing.properColoringDist G q) (SpinGirth5.lapSum (MarkovMixing.properColoringDist G q) univ) (γ / Tstar) ∧
      SpinGirth5.PoincareIneq (MarkovMixing.properColoringDist G q)
        (fun f x => f x - (n : ℝ)⁻¹ * ∑ v, SpinGirth5.heatBath (MarkovMixing.properColoringDist G q) v f x)
        (γ / (n * Tstar)) :=
  GnpColoring.theorem_5_10 G q d η A C D S hd hη hη2 hA hC hα hS hne γ Tstar hγ hT hgap hrel
