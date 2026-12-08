-- Prove2me | solution 1 for SensLabelCover.DH.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:50:34.183117+00:00
-- url     : https://prove2.me/submissions/1b3cea8a-4c28-4ecc-a503-7d95ce771753

import Mathlib
import Definitions.hex_0a.hex_e5.Def_SensLabelCover_DH_Sensitivity

namespace Sol
open SensLabelCover.DH
open scoped BigOperators

lemma toReal_le_one {α : Type} (μ : PMF α) (x : α) : (μ x).toReal ≤ 1 := by
  have := ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one μ x)
  simpa using this

lemma sum_toReal {α : Type} [Fintype α] (μ : PMF α) : ∑ x, (μ x).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun x _ => PMF.apply_ne_top μ x)]
  have := PMF.tsum_coe μ
  rw [tsum_fintype] at this
  rw [this]; simp

lemma expect_bdd {α : Type} [Fintype α] (f : α → ℝ) (γ : PMF α) :
    -(∑ x, |f x|) ≤ expect γ f := by
  unfold expect
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum; intro x _
  have h1 := toReal_le_one γ x
  have h0 : 0 ≤ (γ x).toReal := ENNReal.toReal_nonneg
  have h2 : -((γ x).toReal * |f x|) ≤ (γ x).toReal * f x := by nlinarith [neg_abs_le (f x)]
  nlinarith [abs_nonneg (f x)]

lemma bdd {O : Type} [Fintype O] (d : O → O → ℝ) (μ ν : PMF O) :
    BddBelow ((fun γ : PMF (O × O) => expect γ (fun p => d p.1 p.2)) '' {γ | IsCoupling μ ν γ}) :=
  ⟨-(∑ x : O × O, |d x.1 x.2|), by rintro _ ⟨γ, _, rfl⟩; exact expect_bdd _ γ⟩

lemma prod_coupling {O : Type} (μ ν : PMF O) :
    IsCoupling μ ν (μ.bind fun x => ν.map (Prod.mk x)) := by
  constructor
  · rw [PMF.map_bind]
    simp only [PMF.map_comp]
    have : ∀ x : O, ν.map (Prod.fst ∘ Prod.mk x) = PMF.pure x := fun x => by
      have : (Prod.fst ∘ Prod.mk x : O → O) = Function.const O x := rfl
      rw [this, PMF.map_const]
    simp only [this, PMF.bind_pure]
  · rw [PMF.map_bind]
    simp only [PMF.map_comp]
    have : ∀ x : O, ν.map (Prod.snd ∘ Prod.mk x) = ν := fun x => by
      have : (Prod.snd ∘ Prod.mk x : O → O) = id := rfl
      rw [this, PMF.map_id]
    simp only [this, PMF.bind_const]

lemma emd_le {O : Type} [Fintype O] (d : O → O → ℝ) (μ ν : PMF O) (γ : PMF (O × O))
    (h : IsCoupling μ ν γ) : emd d μ ν ≤ expect γ (fun p => d p.1 p.2) :=
  csInf_le (bdd d μ ν) ⟨γ, h, rfl⟩

lemma approx {O : Type} [Fintype O] (d : O → O → ℝ) (μ ν : PMF O) (ε : ℝ) (hε : 0 < ε) :
    ∃ γ, IsCoupling μ ν γ ∧ expect γ (fun p => d p.1 p.2) < emd d μ ν + ε := by
  have hne : ((fun γ : PMF (O × O) => expect γ (fun p => d p.1 p.2)) ''
      {γ | IsCoupling μ ν γ}).Nonempty := ⟨_, _, prod_coupling μ ν, rfl⟩
  obtain ⟨_, ⟨γ, hγ, rfl⟩, h⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (emd d μ ν) hε)
  exact ⟨γ, hγ, h⟩

lemma glue {A OX : Type} (π : PMF A) (κ : A → PMF (OX × OX)) (P Q : A → PMF OX)
    (hκ : ∀ a, IsCoupling (P a) (Q a) (κ a)) : IsCoupling (π.bind P) (π.bind Q) (π.bind κ) := by
  constructor
  · rw [PMF.map_bind]; congr 1; funext a; exact (hκ a).1
  · rw [PMF.map_bind]; congr 1; funext a; exact (hκ a).2

lemma expect_bind {A B : Type} [Fintype A] [Fintype B] (π : PMF A) (κ : A → PMF B) (f : B → ℝ) :
    expect (π.bind κ) f = ∑ a, (π a).toReal * expect (κ a) f := by
  unfold expect
  simp only [PMF.bind_apply, tsum_fintype]
  have : ∀ b, (∑ a, π a * κ a b).toReal = ∑ a, (π a).toReal * (κ a b).toReal := by
    intro b
    rw [ENNReal.toReal_sum (fun a _ =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
    simp [ENNReal.toReal_mul]
  simp only [this, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro b _
  ring

lemma core {A OX : Type} [Fintype A] [Fintype OX] (dX : OX → OX → ℝ) (π : PMF A)
    (P Q : A → PMF OX) (c : A → ℝ) (h : ∀ a, emd dX (P a) (Q a) ≤ c a) :
    emd dX (π.bind P) (π.bind Q) ≤ ∑ a, (π a).toReal * c a := by
  apply le_of_forall_pos_le_add; intro ε hε
  choose κ hκ hcost using fun a => approx dX (P a) (Q a) ε hε
  refine (emd_le dX _ _ _ (glue π κ P Q hκ)).trans ?_
  rw [expect_bind]
  calc ∑ a, (π a).toReal * expect (κ a) (fun p => dX p.1 p.2)
      ≤ ∑ a, (π a).toReal * (c a + ε) := Finset.sum_le_sum fun a _ =>
        mul_le_mul_of_nonneg_left (by linarith [hcost a, h a]) ENNReal.toReal_nonneg
    _ = ∑ a, (π a).toReal * c a + ε := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul]

/-- Lipschitz lifting. -/
lemma lip {OX OY : Type} [Fintype OX] [Fintype OY] (dX : OX → OX → ℝ) (dY : OY → OY → ℝ)
    (R : OY → PMF OX) (CR : ℝ) (hLip : ∀ y y' : OY, emd dX (R y) (R y') ≤ CR * dY y y')
    (μ ν : PMF OY) : emd dX (μ.bind R) (ν.bind R) ≤ CR * emd dY μ ν := by
  have key : ∀ γ : PMF (OY × OY), IsCoupling μ ν γ →
      emd dX (μ.bind R) (ν.bind R) ≤ CR * expect γ (fun p => dY p.1 p.2) := by
    intro γ hγ
    have h1 : μ.bind R = γ.bind (fun p => R p.1) := by rw [← hγ.1, PMF.bind_map]; rfl
    have h2 : ν.bind R = γ.bind (fun p => R p.2) := by rw [← hγ.2, PMF.bind_map]; rfl
    rw [h1, h2]
    refine (core dX γ _ _ (fun p => CR * dY p.1 p.2) (fun p => hLip p.1 p.2)).trans (le_of_eq ?_)
    unfold expect; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro p _; ring
  rcases le_or_gt 0 CR with hC | hC
  · apply le_of_forall_pos_le_add; intro δ hδ
    obtain ⟨γ, hγ, hc⟩ := approx dY μ ν (δ / (CR + 1)) (by positivity)
    have h3 : CR * (δ / (CR + 1)) ≤ δ := by
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]; nlinarith
    have := key γ hγ
    nlinarith
  · have := key _ (prod_coupling μ ν)
    have h4 := emd_le dY μ ν _ (prod_coupling μ ν)
    nlinarith

end Sol

open SensLabelCover.DH in
theorem solution {S OX OY : Type} [Fintype OX] [Fintype OY] (adjS : S → S → Prop)
    (dX : OX → OX → ℝ) (dY : OY → OY → ℝ) (𝓧 : Set S) (R : S → OY → PMF OX) (CR DR : ℝ)
    (hLip : ∀ I ∈ 𝓧, ∀ y y' : OY, emd dX (R I y) (R I y') ≤ CR * dY y y')
    (hStab : ∀ I ∈ 𝓧, ∀ J ∈ 𝓧, adjS I J → ∀ y : OY, emd dX (R I y) (R J y) ≤ DR) :
    (∀ I ∈ 𝓧, ∀ μ ν : PMF OY, emd dX (μ.bind (R I)) (ν.bind (R I)) ≤ CR * emd dY μ ν) ∧
      (∀ I ∈ 𝓧, ∀ J ∈ 𝓧, adjS I J → ∀ μ : PMF OY,
        emd dX (μ.bind (R I)) (μ.bind (R J)) ≤ DR) := by
  refine ⟨fun I hI μ ν => Sol.lip dX dY (R I) CR (hLip I hI) μ ν, fun I hI J hJ hadj μ => ?_⟩
  refine (Sol.core dX μ (R I) (R J) (fun _ => DR) (hStab I hI J hJ hadj)).trans (le_of_eq ?_)
  rw [← Finset.sum_mul, Sol.sum_toReal, one_mul]
