-- Prove2me | solution 1 for CityLWEForms.prob_invertible
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T22:31:25.52508+00:00
-- url     : https://prove2.me/submissions/ef74b80e-f22d-4d3f-b828-12b0fa6d3535

import Mathlib
import Definitions.hex_78.hex_c8.Def_CityLWEForms

namespace CityLWEForms

open Matrix

theorem prob_eq {Ω : Type} [Fintype Ω] (E : Ω → Prop) [DecidablePred E] :
    prob E = ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob; congr!

theorem prob_nonneg' {Ω : Type} [Fintype Ω] (E : Ω → Prop) : 0 ≤ prob E := by
  unfold prob; positivity

theorem prob_congr_equiv {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (F : Ω → Prop)
    (E : Ω' → Prop) (h : ∀ ω, F ω ↔ E (e ω)) : prob F = prob E := by
  classical
  simp only [prob_eq]
  rw [Fintype.card_congr e]
  congr 2
  exact Finset.card_bij (fun a _ => e a) (by intro a ha; simpa [← h] using ha)
    (by intro a _ b _ hab; exact e.injective hab)
    (by intro b hb; exact ⟨e.symm b, by simpa [h] using hb, by simp⟩)

theorem prob_fst {Ω R : Type} [Fintype Ω] [Fintype R] [Nonempty R] (E : Ω → Prop) :
    prob (fun x : Ω × R => E x.1) = prob E := by
  classical
  simp only [prob_eq]
  have h : (Finset.univ.filter (fun x : Ω × R => E x.1)) = (Finset.univ.filter E) ×ˢ Finset.univ := by
    ext x; simp
  have hR : (Fintype.card R : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [h, Finset.card_product, Fintype.card_prod, Finset.card_univ]
  push_cast
  rw [mul_div_mul_right _ _ hR]

theorem prob_pull {Ω Ω' R : Type} [Fintype Ω] [Fintype Ω'] [Fintype R] [Nonempty R]
    (e : Ω ≃ Ω' × R) (F : Ω → Prop) (E : Ω' → Prop) (h : ∀ ω, F ω ↔ E (e ω).1) :
    prob F = prob E :=
  (prob_congr_equiv e F _ h).trans (prob_fst E)

theorem prob_and_indep {X Y : Type} [Fintype X] [Fintype Y] (P : X → Prop) (Q : Y → Prop) :
    prob (fun x : X × Y => P x.1 ∧ Q x.2) = prob P * prob Q := by
  classical
  simp only [prob_eq]
  have h : (Finset.univ.filter (fun x : X × Y => P x.1 ∧ Q x.2)) =
      (Finset.univ.filter P) ×ˢ (Finset.univ.filter Q) := by
    ext x; simp
  rw [h, Finset.card_product, Fintype.card_prod]
  push_cast
  rw [mul_div_mul_comm]

theorem prob_le_add {Ω : Type} [Fintype Ω] (F G Bad : Ω → Prop)
    (h : ∀ ω, F ω → G ω ∨ Bad ω) : prob F ≤ prob G + prob Bad := by
  classical
  simp only [prob_eq]
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (Finset.univ.filter F) ⊆ (Finset.univ.filter G) ∪ (Finset.univ.filter Bad) := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hx ⊢
    exact h x hx
  have h2 := (Finset.card_le_card this).trans (Finset.card_union_le _ _)
  exact_mod_cast h2

theorem prob_mono {Ω : Type} [Fintype Ω] (F G : Ω → Prop) (h : ∀ ω, F ω → G ω) :
    prob F ≤ prob G := by
  classical
  simp only [prob_eq]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (Finset.univ.filter F) ⊆ (Finset.univ.filter G) := by
    intro x hx; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact h x hx
  exact_mod_cast Finset.card_le_card this

theorem prob_abs_sub_le {Ω : Type} [Fintype Ω] (F G Bad : Ω → Prop)
    (h : ∀ ω, ¬ Bad ω → (F ω ↔ G ω)) : |prob F - prob G| ≤ prob Bad := by
  have h1 := prob_le_add F G Bad (fun ω hF => by
    by_cases hb : Bad ω
    · exact Or.inr hb
    · exact Or.inl ((h ω hb).1 hF))
  have h2 := prob_le_add G F Bad (fun ω hG => by
    by_cases hb : Bad ω
    · exact Or.inr hb
    · exact Or.inl ((h ω hb).2 hG))
  rw [abs_sub_le_iff]; constructor <;> linarith

theorem prob_snd_le {C Ω : Type} [Fintype C] [Fintype Ω] (E : Ω → Prop) :
    prob (fun x : C × Ω => E x.2) ≤ prob E := by
  classical
  rcases isEmpty_or_nonempty C with hC | hC
  · have : prob (fun x : C × Ω => E x.2) = 0 := by
      simp only [prob_eq]; simp
    rw [this]; exact prob_nonneg' E
  · exact le_of_eq (prob_pull (Equiv.prodComm C Ω) _ E (fun ω => Iff.rfl))

theorem prob_exists_le_sum {Ω ι : Type} [Fintype Ω] [Fintype ι] (E : ι → Ω → Prop) :
    prob (fun ω => ∃ i, E i ω) ≤ ∑ i, prob (E i) := by
  classical
  simp only [prob_eq]
  rw [← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have : (Finset.univ.filter (fun ω => ∃ i, E i ω)) ⊆
      Finset.univ.biUnion (fun i => Finset.univ.filter (E i)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hx ⊢
    exact hx
  have h2 := (Finset.card_le_card this).trans Finset.card_biUnion_le
  exact_mod_cast h2

theorem prod_one_sub_ge (n : ℕ) (x : ℕ → ℝ) (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1) :
    1 - ∑ i ∈ Finset.range n, x i ≤ ∏ i ∈ Finset.range n, (1 - x i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hp1 : ∏ i ∈ Finset.range n, (1 - x i) ≤ 1 :=
      Finset.prod_le_one (fun i _ => by linarith [h1 i]) (fun i _ => by linarith [h0 i])
    nlinarith [h0 n, h1 n, mul_nonneg (h0 n) (sub_nonneg.2 hp1)]

theorem geom_sum_inv (Q : ℝ) (hQ : 1 < Q) (n : ℕ) :
    ∑ i ∈ Finset.range n, 1 / Q ^ (i + 1) = 1 / (Q - 1) - 1 / ((Q - 1) * Q ^ n) := by
  have h1 : Q - 1 ≠ 0 := by linarith
  have h2 : Q ≠ 0 := by linarith
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    field_simp
    ring

noncomputable def unitsEquivSubtype (M : Type) [Monoid M] : Mˣ ≃ {a : M // IsUnit a} where
  toFun u := ⟨u, u.isUnit⟩
  invFun a := a.2.unit
  left_inv u := by ext; simp
  right_inv a := by ext; simp

theorem card_isUnit_det (q n : ℕ) [NeZero q] [Fact q.Prime] :
    Fintype.card {A : Matrix (Fin n) (Fin n) (ZMod q) // IsUnit A.det} =
      ∏ i : Fin n, (q ^ n - q ^ (i : ℕ)) := by
  classical
  have h := Matrix.card_GL_field (𝔽 := ZMod q) n
  rw [ZMod.card] at h
  rw [← h, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  refine (Equiv.subtypeEquivRight (fun A => ?_)).trans (unitsEquivSubtype _).symm
  exact (Matrix.isUnit_iff_isUnit_det A).symm

theorem prob_invertible_aux (q n : ℕ) [NeZero q] [Fact q.Prime] :
    pInv q n = ∏ i : Fin n, (1 - 1 / (q : ℝ) ^ (i.val + 1)) ∧
      1 - 1 / ((q : ℝ) - 1) ≤ pInv q n := by
  classical
  have hq2 : 2 ≤ q := (Fact.out : q.Prime).two_le
  have hQ : (1 : ℝ) < q := by exact_mod_cast hq2
  have hQ0 : (q : ℝ) ≠ 0 := by linarith
  have heq : pInv q n = ∏ i : Fin n, (1 - 1 / (q : ℝ) ^ (i.val + 1)) := by
    unfold pInv
    rw [prob_eq, ← Fintype.card_subtype, card_isUnit_det]
    have hc : Fintype.card (Matrix (Fin n) (Fin n) (ZMod q)) = ∏ _i : Fin n, q ^ n := by
      show Fintype.card (Fin n → Fin n → ZMod q) = _
      rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin]; simp
    rw [hc]
    push_cast
    rw [← Finset.prod_div_distrib]
    rw [← Equiv.prod_comp Fin.revPerm]
    apply Finset.prod_congr rfl
    intro i _
    have hi : (Fin.revPerm i : Fin n).val = n - (i.val + 1) := by simp [Fin.rev]
    have hle : (i.val + 1) ≤ n := i.isLt
    rw [hi, Nat.cast_sub (Nat.pow_le_pow_right (by omega) (Nat.sub_le _ _))]
    have hpow : (q : ℝ) ^ n = (q : ℝ) ^ (n - (i.val + 1)) * (q : ℝ) ^ (i.val + 1) := by
      rw [← pow_add]; congr 1; omega
    push_cast
    rw [hpow]
    field_simp
  refine ⟨heq, ?_⟩
  rw [heq, Fin.prod_univ_eq_prod_range (fun i => 1 - 1 / (q : ℝ) ^ (i + 1)) n]
  have h := prod_one_sub_ge n (fun i => 1 / (q : ℝ) ^ (i + 1)) (fun i => by positivity)
    (fun i => by
      rw [div_le_one (by positivity)]
      exact one_le_pow₀ hQ.le)
  refine le_trans ?_ h
  rw [geom_sum_inv _ hQ n]
  have : 0 ≤ 1 / (((q : ℝ) - 1) * (q : ℝ) ^ n) := by
    apply div_nonneg zero_le_one
    apply mul_nonneg (by linarith) (by positivity)
  linarith

end CityLWEForms

open CityLWEForms Matrix in
theorem solution (q n : ℕ) [NeZero q] [Fact q.Prime] :
    pInv q n = ∏ i : Fin n, (1 - 1 / (q : ℝ) ^ (i.val + 1)) ∧
      1 - 1 / ((q : ℝ) - 1) ≤ pInv q n :=
  CityLWEForms.prob_invertible_aux q n
