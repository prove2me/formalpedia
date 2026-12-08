-- Prove2me | solution 1 for LimitsLifting.Approximation.proposition_4_14
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-08T00:43:16.337601+00:00
-- url     : https://prove2.me/submissions/2108f48c-29fc-4d2a-addb-77382f8b982a

import Mathlib
import Definitions.hex_4d.hex_a6.Def_MultiplierAssoc206_Resolution_CNF
import Definitions.hex_db.hex_bd.Def_LimitsLifting_Approximation_ApproxModel
import Definitions.hex_f4.hex_95.Def_LimitsLifting_Approximation_CanonicalCover
import Definitions.hex_63.hex_48.Def_LimitsLifting_Approximation_RectangleScheme

open MultiplierAssoc206.Resolution LimitsLifting.Approximation

namespace LL414

open Classical

lemma mem_vars {n : ℕ} {C : Clause (Fin n)} {i : Fin n} {b : Bool} (h : (i, b) ∈ C) :
    i ∈ clauseVars C := by
  unfold clauseVars; simp only [Finset.mem_image]; exact ⟨(i, b), h, rfl⟩

lemma vars_sign {n : ℕ} {C : Clause (Fin n)} {i : Fin n} (h : i ∈ clauseVars C) :
    ∃ b, (i, b) ∈ C := by
  unfold clauseVars at h; simp only [Finset.mem_image] at h
  obtain ⟨⟨j, b⟩, hl, rfl⟩ := h; exact ⟨b, hl⟩

lemma sign_unique {n : ℕ} {C : Clause (Fin n)} (hC : ¬ IsTautology C) {j : Fin n} {b b' : Bool}
    (h : (j, b) ∈ C) (h' : (j, b') ∈ C) : b = b' := by
  by_contra hne
  apply hC
  refine ⟨j, ?_, ?_⟩
  · cases b <;> cases b' <;> simp_all
  · cases b <;> cases b' <;> simp_all

lemma free_iff {n : ℕ} (C : Clause (Fin n)) (i : Fin n) :
    falsifyingRestriction C i = none ↔ i ∉ clauseVars C := by
  unfold falsifyingRestriction
  constructor
  · intro h hv
    obtain ⟨b, hb⟩ := vars_sign hv
    cases b
    · by_cases ht : (i, true) ∈ C
      · rw [if_pos ht] at h; simp at h
      · rw [if_neg ht, if_pos hb] at h; simp at h
    · rw [if_pos hb] at h; simp at h
  · intro h
    have h1 : (i, true) ∉ C := fun h' => h (mem_vars h')
    have h2 : (i, false) ∉ C := fun h' => h (mem_vars h')
    rw [if_neg h1, if_neg h2]

/-- The falsifying block: flip each variable of `C` at position `α` to the falsifying value. -/
noncomputable def Φ {n m : ℕ} (C : Clause (Fin n)) (α : {i : Fin n // i ∈ clauseVars C} → Fin m)
    (y : BobIn n m) : BobIn n m := fun i a =>
  if h : i ∈ clauseVars C then (if a = α ⟨i, h⟩ then !(Classical.choose (vars_sign h)) else y i a)
  else y i a

lemma Φ_falsifies {n m : ℕ} {C : Clause (Fin n)} (hC : ¬ IsTautology C)
    (α : {i : Fin n // i ∈ clauseVars C} → Fin m) (y : BobIn n m) :
    ¬ ClauseSat (gadgetOnClause C α (Φ C α y)) C := by
  rintro ⟨⟨j, s⟩, hl, hs⟩
  have hj := mem_vars hl
  unfold LitSat gadgetOnClause Φ at hs
  simp only [dif_pos hj] at hs
  have := sign_unique hC (Classical.choose_spec (vars_sign hj)) hl
  rw [this] at hs
  cases s <;> simp at hs

end LL414

open Classical LL414 in
theorem solution {n m : ℕ} (hm : 1 ≤ m) (F : CNF (Fin n)) (hF : StandingCNF F)
    (c : Coord m F) :
    rectOf (inputFn c) = canonRect c ∧
      IsStructured (falsifyingRestriction c.1.1) (canonRect c).1 (canonRect c).2 := by
  obtain ⟨⟨C, hCF⟩, α⟩ := c
  have hC : ¬ IsTautology C := hF.2.2 C hCF
  refine ⟨?_, ?_⟩
  · simp only [rectOf, inputFn, encA, encB, canonRect]
    ext x
    · simp
    · simp
  set X := (canonRect (F := F) ⟨⟨C, hCF⟩, α⟩).1 with hX
  set Y := (canonRect (F := F) ⟨⟨C, hCF⟩, α⟩).2 with hY
  have memX : ∀ x, x ∈ X ↔ ∀ i : {i : Fin n // i ∈ clauseVars C}, x i.1 = α i := by
    intro x; simp [hX, canonRect]
  have memY : ∀ y, y ∈ Y ↔ ¬ ClauseSat (gadgetOnClause C α y) C := by
    intro y; simp [hY, canonRect]
  let x0 : AliceIn n m := fun j => if h : j ∈ clauseVars C then α ⟨j, h⟩ else ⟨0, hm⟩
  have hx0 : x0 ∈ X := by
    rw [memX]; intro i; simp [x0, dif_pos i.2]
  have hΦY : ∀ y, Φ C α y ∈ Y := fun y => (memY _).mpr (Φ_falsifies hC α y)
  refine ⟨⟨x0, hx0⟩, ⟨_, hΦY (fun _ _ => false)⟩, ?_, ?_, ?_, ?_⟩
  · -- fixed coordinates
    intro x hx x' hx' i hi
    have hiv : i ∈ clauseVars C := by
      by_contra h
      have := (free_iff C i).mpr h
      simp [fixSet, this] at hi
    rw [(memX x).mp hx ⟨i, hiv⟩, (memX x').mp hx' ⟨i, hiv⟩]
  · -- consistency with ρ
    intro x hx y hy i b hρ
    have hiv : i ∈ clauseVars C := by
      by_contra h
      rw [(free_iff C i).mpr h] at hρ; simp at hρ
    have hxi : x i = α ⟨i, hiv⟩ := (memX x).mp hx ⟨i, hiv⟩
    have hfals := (memY y).mp hy
    unfold falsifyingRestriction at hρ
    show y i (x i) = b
    rw [hxi]
    by_cases ht : (i, true) ∈ C
    · rw [if_pos ht] at hρ
      cases hρ
      by_contra hne
      apply hfals
      refine ⟨(i, true), ht, ?_⟩
      unfold LitSat gadgetOnClause
      simp only [dif_pos hiv]
      simpa using hne
    · rw [if_neg ht] at hρ
      by_cases hf : (i, false) ∈ C
      · rw [if_pos hf] at hρ
        cases hρ
        by_contra hne
        apply hfals
        refine ⟨(i, false), hf, ?_⟩
        unfold LitSat gadgetOnClause
        simp only [dif_pos hiv]
        simpa using hne
      · rw [if_neg hf] at hρ; simp at hρ
  · -- min-entropy of the free marginals
    intro I hI hfree a
    have hIv : ∀ i ∈ I, i ∉ clauseVars C := fun i hi => (free_iff C i).mp (hfree i hi)
    set Xa := X.filter (fun x => ∀ i ∈ I, x i = a i) with hXa
    -- injection `Xa × (I → [m]) → X`
    let g : AliceIn n m × (I → Fin m) → AliceIn n m := fun p j =>
      if h : j ∈ I then p.2 ⟨j, h⟩ else p.1 j
    have hinj : Set.InjOn g ↑(Xa ×ˢ (Finset.univ : Finset (I → Fin m))) := by
      rintro ⟨x, b⟩ hxb ⟨x', b'⟩ hxb' he
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, hXa, Finset.mem_filter] at hxb hxb'
      have hb : b = b' := by
        funext j
        have := congrFun he j.1
        simp only [g, dif_pos j.2] at this
        exact this
      have hx : x = x' := by
        funext j
        by_cases hj : j ∈ I
        · rw [hxb.1.2 j hj, hxb'.1.2 j hj]
        · have := congrFun he j
          simp only [g, dif_neg hj] at this
          exact this
      rw [hx, hb]
    have hmaps : ∀ p ∈ Xa ×ˢ (Finset.univ : Finset (I → Fin m)), g p ∈ X := by
      rintro ⟨x, b⟩ hp
      simp only [Finset.mem_product, hXa, Finset.mem_filter] at hp
      rw [memX]
      intro i
      have hiI : i.1 ∉ I := fun h => hIv i.1 h i.2
      simp only [g, dif_neg hiI]
      exact (memX x).mp hp.1.1 i
    have hcard := Finset.card_le_card_of_injOn g hmaps hinj
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_coe,
      Fintype.card_fin] at hcard
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hmpos : (0 : ℝ) < m := by linarith
    have hc : (Xa.card : ℝ) * (m : ℝ) ^ I.card ≤ X.card := by exact_mod_cast hcard
    have hpow : (0 : ℝ) < (m : ℝ) ^ I.card := by positivity
    have h1 : (Xa.card : ℝ) ≤ X.card * ((m : ℝ) ^ I.card)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hpow]; exact hc
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [← Real.rpow_natCast, ← Real.rpow_neg (le_of_lt hmpos)]
    apply Real.rpow_le_rpow_of_exponent_le hm'
    have : (0 : ℝ) ≤ I.card := by positivity
    linarith
  · -- min-entropy of Y
    let g : BobIn n m → BobIn n m × ({i : Fin n // i ∈ clauseVars C} → Bool) := fun y =>
      (Φ C α y, fun i => y i.1 (α i))
    have hinj : Set.InjOn g ↑(Finset.univ : Finset (BobIn n m)) := by
      intro y _ y' _ he
      simp only [g, Prod.mk.injEq] at he
      funext i a
      by_cases hiv : i ∈ clauseVars C
      · by_cases ha : a = α ⟨i, hiv⟩
        · subst ha; exact congrFun he.2 ⟨i, hiv⟩
        · have := congrFun (congrFun he.1 i) a
          simp only [Φ, dif_pos hiv, if_neg ha] at this
          exact this
      · have := congrFun (congrFun he.1 i) a
        simp only [Φ, dif_neg hiv] at this
        exact this
    have hmaps : ∀ y ∈ (Finset.univ : Finset (BobIn n m)),
        g y ∈ Y ×ˢ (Finset.univ : Finset ({i : Fin n // i ∈ clauseVars C} → Bool)) := by
      intro y _
      simp only [Finset.mem_product, Finset.mem_univ, and_true]
      exact hΦY y
    have hcard := Finset.card_le_card_of_injOn g hmaps hinj
    rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_coe] at hcard
    have hv : (clauseVars C).card ≤ n ^ 3 := by
      calc (clauseVars C).card ≤ n := by
            simpa using Finset.card_le_univ (clauseVars C)
        _ ≤ n ^ 3 := by
            rcases Nat.eq_zero_or_pos n with h | h
            · simp [h]
            · exact Nat.le_self_pow (by norm_num) n
    have hc : ((2 : ℝ) ^ m) ^ n ≤ (Y.card : ℝ) * 2 ^ (clauseVars C).card := by
      exact_mod_cast hcard
    have h3 : (2 : ℝ) ^ (clauseVars C).card ≤ 2 ^ (n ^ 3) :=
      pow_le_pow_right₀ (by norm_num) hv
    have hn3 : ((n : ℝ) ^ 3) = ((n ^ 3 : ℕ) : ℝ) := by push_cast; ring
    have hmn : (m : ℝ) * n = ((m * n : ℕ) : ℝ) := by push_cast; ring
    rw [hn3, hmn, Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_natCast,
      div_le_iff₀ (by positivity)]
    calc (2 : ℝ) ^ (m * n) = ((2 : ℝ) ^ m) ^ n := by rw [pow_mul]
      _ ≤ Y.card * 2 ^ (clauseVars C).card := hc
      _ ≤ Y.card * 2 ^ (n ^ 3) := mul_le_mul_of_nonneg_left h3 (by positivity)
