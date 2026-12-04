-- Prove2me | solution 1 for StochMatchPoly.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:39:43.788409+00:00
-- url     : https://prove2.me/submissions/ae7b46a9-8fce-48cf-b3c2-de848346c0cf

import Mathlib
import Definitions.hex_5d.hex_48.Def_StochMatchPoly_mu
import Definitions.hex_19.hex_bc.Def_StochMatchPoly_edgeLaw
import Definitions.hex_0c.hex_50.Def_StochMatchPoly_sampleUnion
import Definitions.hex_c6.hex_f8.Def_StochMatchPoly_load
import Definitions.hex_2c.hex_8f.Def_StochMatchPoly_IsRandMatching
import Theorems.hex_e4.hex_b9.Thm_StochMatchPoly_lemma_3_1
import Theorems.hex_8b.hex_89.Thm_StochMatchPoly_lemma_4_2
import Theorems.hex_58.hex_a4.Thm_StochMatchPoly_lemma_4_3
import Theorems.hex_4e.hex_0e.Thm_StochMatchPoly_lemma_4_4
universe u

section
open Classical

namespace StochMatchPoly

namespace Dev.Supp

section Law
variable {α : Type*} [DecidableEq α]

/-- Expectation under independent survival, on an arbitrary index type. -/
noncomputable def ex (q : α → ℝ) (E : Finset α) (f : Finset α → ℝ) : ℝ :=
  ∑ S ∈ E.powerset, (∏ e ∈ E, if e ∈ S then q e else 1 - q e) * f S

theorem ex_empty (q : α → ℝ) (f : Finset α → ℝ) : ex q ∅ f = f ∅ := by
  simp [ex]

theorem ex_insert (q : α → ℝ) (E : Finset α) (a : α) (ha : a ∉ E) (f : Finset α → ℝ) :
    ex q (insert a E) f = q a * ex q E (fun S => f (insert a S)) + (1 - q a) * ex q E f := by
  unfold ex
  rw [Finset.sum_powerset_insert ha, add_comm, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.prod_insert ha, if_pos (Finset.mem_insert_self _ _)]
    have : ∏ e ∈ E, (if e ∈ insert a S then q e else 1 - q e)
        = ∏ e ∈ E, if e ∈ S then q e else 1 - q e := by
      refine Finset.prod_congr rfl fun e he => ?_
      have : e ≠ a := fun h => ha (h ▸ he)
      simp [this]
    rw [this]; ring
  · refine Finset.sum_congr rfl fun S hS => ?_
    have haS : a ∉ S := fun h => ha (Finset.mem_powerset.mp hS h)
    rw [Finset.prod_insert ha, if_neg haS]
    ring

theorem ex_congr (q : α → ℝ) (E : Finset α) {f g : Finset α → ℝ} (h : ∀ S ⊆ E, f S = g S) :
    ex q E f = ex q E g :=
  Finset.sum_congr rfl fun S hS => by rw [h S (Finset.mem_powerset.mp hS)]

theorem ex_add (q : α → ℝ) (E : Finset α) (f g : Finset α → ℝ) :
    ex q E (fun S => f S + g S) = ex q E f + ex q E g := by
  simp only [ex, mul_add, Finset.sum_add_distrib]

theorem ex_sub (q : α → ℝ) (E : Finset α) (f g : Finset α → ℝ) :
    ex q E (fun S => f S - g S) = ex q E f - ex q E g := by
  simp only [ex, mul_sub, Finset.sum_sub_distrib]

theorem ex_const_mul (q : α → ℝ) (E : Finset α) (c : ℝ) (f : Finset α → ℝ) :
    ex q E (fun S => c * f S) = c * ex q E f := by
  simp only [ex, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem ex_sum {ι : Type*} (q : α → ℝ) (E : Finset α) (J : Finset ι) (f : ι → Finset α → ℝ) :
    ex q E (fun S => ∑ i ∈ J, f i S) = ∑ i ∈ J, ex q E (f i) := by
  simp only [ex, Finset.mul_sum]
  exact Finset.sum_comm

theorem ex_const (q : α → ℝ) (E : Finset α) (c : ℝ) : ex q E (fun _ => c) = c := by
  induction E using Finset.induction with
  | empty => simp [ex_empty]
  | insert a E ha ih => rw [ex_insert q E a ha, ih]; ring

theorem ex_mono (q : α → ℝ) (E : Finset α) (hq : ∀ e ∈ E, 0 ≤ q e ∧ q e ≤ 1)
    {f g : Finset α → ℝ} (h : ∀ S ⊆ E, f S ≤ g S) : ex q E f ≤ ex q E g := by
  refine Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (h S (Finset.mem_powerset.mp hS))
    (Finset.prod_nonneg fun e he => ?_)
  have := hq e he
  split_ifs <;> linarith

theorem ex_union (q : α → ℝ) (A B : Finset α) (h : Disjoint A B) (f : Finset α → ℝ) :
    ex q (A ∪ B) f = ex q A (fun S => ex q B (fun T => f (S ∪ T))) := by
  induction B using Finset.induction generalizing f with
  | empty => simp [ex_empty]
  | insert a B ha ih =>
    rw [Finset.disjoint_insert_right] at h
    have haAB : a ∉ A ∪ B := by simp [h.1, ha]
    rw [Finset.union_insert, ex_insert q _ a haAB, ih h.2, ih h.2, ← ex_const_mul,
      ← ex_const_mul, ← ex_add]
    refine ex_congr q A fun S _ => ?_
    rw [ex_insert q B a ha]
    simp only [Finset.union_insert]

theorem ex_restrict (q : α → ℝ) (A E : Finset α) (h : A ⊆ E) (f : Finset α → ℝ)
    (hf : ∀ S, f S = f (S ∩ A)) : ex q E f = ex q A f := by
  have e : E = A ∪ (E \ A) := (Finset.union_sdiff_of_subset h).symm
  conv_lhs => rw [e]
  rw [ex_union q _ _ Finset.disjoint_sdiff]
  refine ex_congr q A fun S hS => ?_
  rw [← ex_const q (E \ A) (f S)]
  refine ex_congr q _ fun T hT => ?_
  rw [hf, hf S]
  congr 1
  ext x
  simp only [Finset.mem_inter, Finset.mem_union]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact ⟨h1, h2⟩
    · exact absurd h2 (Finset.mem_sdiff.mp (hT h1)).2
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inl h1, h2⟩

/-- Independence of functions of two disjoint sets of coordinates. -/
theorem ex_mul (q : α → ℝ) (E A B : Finset α) (hA : A ⊆ E) (hB : B ⊆ E) (h : Disjoint A B)
    (f g : Finset α → ℝ) (hf : ∀ S, f S = f (S ∩ A)) (hg : ∀ S, g S = g (S ∩ B)) :
    ex q E (fun S => f S * g S) = ex q E f * ex q E g := by
  have key : ∀ S ⊆ A, ∀ T ⊆ B, f (S ∪ T) = f S ∧ g (S ∪ T) = g T := by
    intro S hS T hT
    have e1 : (S ∪ T) ∩ A = S ∩ A := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact ⟨h1, h2⟩
        · exact absurd (hT h1) (Finset.disjoint_left.mp h h2)
      · rintro ⟨h1, h2⟩; exact ⟨Or.inl h1, h2⟩
    have e2 : (S ∪ T) ∩ B = T ∩ B := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_union]
      constructor
      · rintro ⟨h1 | h1, h2⟩
        · exact absurd h2 (Finset.disjoint_left.mp h (hS h1))
        · exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
    exact ⟨by rw [hf, e1, ← hf], by rw [hg, e2, ← hg]⟩
  have hAB : A ∪ B ⊆ E := Finset.union_subset hA hB
  rw [ex_restrict q (A ∪ B) E hAB (fun S => f S * g S) (fun S => by
      have e1 : f S = f (S ∩ (A ∪ B)) := by
        rw [hf, hf (S ∩ (A ∪ B)), Finset.inter_assoc, Finset.union_inter_cancel_left]
      have e2 : g S = g (S ∩ (A ∪ B)) := by
        rw [hg, hg (S ∩ (A ∪ B)), Finset.inter_assoc, Finset.union_inter_cancel_right]
      rw [← e1, ← e2]),
    ex_restrict q A E hA f hf, ex_restrict q B E hB g hg, ex_union q A B h]
  rw [mul_comm, ← ex_const_mul]
  refine ex_congr q A fun S hS => ?_
  rw [mul_comm, ← ex_const_mul]
  refine ex_congr q B fun T hT => ?_
  rw [(key S hS T hT).1, (key S hS T hT).2]

theorem ex_mem (q : α → ℝ) (E : Finset α) (a : α) (ha : a ∈ E) :
    ex q E (fun S => if a ∈ S then (1 : ℝ) else 0) = q a := by
  rw [ex_restrict q {a} E (by simpa using ha) _ (fun S => by simp)]
  have : ({a} : Finset α) = insert a ∅ := rfl
  rw [this, ex_insert q ∅ a (Finset.notMem_empty _)]
  simp [ex_empty]

end Law

section Graph
variable (m k : ℕ)

variable {m k}

end Graph

section Match
variable {m k n : ℕ}

end Match

end Dev.Supp

end StochMatchPoly

namespace StochMatchPoly.Supplement

open StochMatchPoly StochMatchPoly.Dev.Supp

end StochMatchPoly.Supplement
end

section
open Classical


namespace StochMatchPoly

namespace Dev.Thm1

open StochMatchPoly.Dev.Supp

variable {V : Type u} [Fintype V]

theorem expect_eq_ex (q : Sym2 V → ℝ) (E : Finset (Sym2 V)) (f : Finset (Sym2 V) → ℝ) :
    expect q E f = ex q E f := by
  unfold expect edgeWeight ex
  refine Finset.sum_congr rfl fun S _ => ?_
  congr 1

/-- Expectation over `R` independent samples. -/
noncomputable def es (p : ℝ) (E : Finset (Sym2 V)) (R : ℕ)
    (g : (Fin R → Finset (Sym2 V)) → ℝ) : ℝ :=
  sampleExpect (fun _ => p) E R g

section Es
variable (p : ℝ) (E : Finset (Sym2 V)) (R : ℕ)

theorem es_add (f g : (Fin R → Finset (Sym2 V)) → ℝ) :
    es p E R (fun S => f S + g S) = es p E R f + es p E R g := by
  simp only [es, sampleExpect, mul_add, Finset.sum_add_distrib]

theorem es_const_mul (c : ℝ) (f : (Fin R → Finset (Sym2 V)) → ℝ) :
    es p E R (fun S => c * f S) = c * es p E R f := by
  simp only [es, sampleExpect, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem es_sum {ι : Type*} (J : Finset ι) (f : ι → (Fin R → Finset (Sym2 V)) → ℝ) :
    es p E R (fun S => ∑ i ∈ J, f i S) = ∑ i ∈ J, es p E R (f i) := by
  simp only [es, sampleExpect, Finset.mul_sum]
  exact Finset.sum_comm

theorem es_prod (h : Fin R → Finset (Sym2 V) → ℝ) :
    es p E R (fun S => ∏ i, h i (S i)) = ∏ i, ex (fun _ => p) E (h i) := by
  simp only [← expect_eq_ex]
  unfold es sampleExpect expect
  rw [Finset.prod_univ_sum]
  exact Finset.sum_congr rfl fun S _ => by rw [Finset.prod_mul_distrib]

theorem es_const (c : ℝ) : es p E R (fun _ => c) = c := by
  have h1 : es p E R (fun _ => (1 : ℝ)) = 1 := by
    have := es_prod p E R (fun _ _ => 1)
    simp only [Finset.prod_const_one] at this
    rw [this]
    simp [ex_const]
  have := es_const_mul p E R c (fun _ => 1)
  rw [h1] at this
  simpa using this

theorem es_one (i : Fin R) (f : Finset (Sym2 V) → ℝ) :
    es p E R (fun S => f (S i)) = ex (fun _ => p) E f := by
  have := es_prod p E R (fun j T => if j = i then f T else 1)
  have e1 : ∀ S : Fin R → Finset (Sym2 V), ∏ j, (if j = i then f (S j) else 1) = f (S i) := by
    intro S
    rw [Finset.prod_ite_eq' Finset.univ i (fun j => f (S j))]
    simp
  simp only [e1] at this
  rw [this, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [hj, ex_const]
  · simp

theorem es_two (i j : Fin R) (hij : i ≠ j) (f g : Finset (Sym2 V) → ℝ) :
    es p E R (fun S => f (S i) * g (S j)) = ex (fun _ => p) E f * ex (fun _ => p) E g := by
  have := es_prod p E R (fun l T => (if l = i then f T else 1) * (if l = j then g T else 1))
  have e1 : ∀ S : Fin R → Finset (Sym2 V),
      ∏ l, ((if l = i then f (S l) else 1) * (if l = j then g (S l) else 1))
        = f (S i) * g (S j) := by
    intro S
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq' Finset.univ i (fun l => f (S l)),
      Finset.prod_ite_eq' Finset.univ j (fun l => g (S l))]
    simp
  simp only [e1] at this
  rw [this]
  have e2 : ∀ l : Fin R, ex (fun _ => p) E
        (fun T => (if l = i then f T else 1) * (if l = j then g T else 1))
      = (if l = i then ex (fun _ => p) E f else 1) * (if l = j then ex (fun _ => p) E g else 1) := by
    intro l
    by_cases h1 : l = i
    · have h2 : l ≠ j := h1 ▸ hij
      simp [h1, hij]
    · by_cases h2 : l = j
      · simp [h2, hij.symm]
      · simp [h1, h2, ex_const]
  rw [Finset.prod_congr rfl fun l _ => e2 l, Finset.prod_mul_distrib,
    Finset.prod_ite_eq' Finset.univ i (fun _ => ex (fun _ => p) E f),
    Finset.prod_ite_eq' Finset.univ j (fun _ => ex (fun _ => p) E g)]
  simp

theorem es_mono (hp : 0 ≤ p) (hp1 : p ≤ 1) {f g : (Fin R → Finset (Sym2 V)) → ℝ}
    (h : ∀ S : Fin R → Finset (Sym2 V), (∀ i, S i ⊆ E) → f S ≤ g S) :
    es p E R f ≤ es p E R g := by
  unfold es sampleExpect
  refine Finset.sum_le_sum fun S hS => mul_le_mul_of_nonneg_left
    (h S fun i => Finset.mem_powerset.mp (Fintype.mem_piFinset.mp hS i))
    (Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun e _ => ?_)
  split_ifs <;> linarith

/-- Some sample is at least as good as the average. -/
theorem es_exists (hp : 0 ≤ p) (hp1 : p ≤ 1) (f : (Fin R → Finset (Sym2 V)) → ℝ) (c : ℝ)
    (h : c ≤ es p E R f) : ∃ S : Fin R → Finset (Sym2 V), (∀ i, S i ⊆ E) ∧ c ≤ f S := by
  set P := Fintype.piFinset (fun _ : Fin R => E.powerset) with hP
  have hne : P.Nonempty := ⟨fun _ => ∅, Fintype.mem_piFinset.mpr fun _ => Finset.empty_mem_powerset _⟩
  obtain ⟨S, hS, hmax⟩ := Finset.exists_max_image P f hne
  have hsub : ∀ i, S i ⊆ E := fun i => Finset.mem_powerset.mp (Fintype.mem_piFinset.mp hS i)
  refine ⟨S, hsub, h.trans ?_⟩
  refine le_trans (es_mono p E R hp hp1 (g := fun _ => f S) fun T hT => hmax T ?_) ?_
  · exact Fintype.mem_piFinset.mpr fun i => Finset.mem_powerset.mpr (hT i)
  · rw [es_const]

end Es

section Total
variable (p : ℝ) (C N : Finset (Sym2 V)) (R : ℕ) (E : Finset (Sym2 V))
  (π : Finset (Sym2 V) → Finset (Sym2 V) → ℝ)

/-- Total expectation over the samples, the noncrucial test edges, and `(C_p, M_C)`. -/
noncomputable def Φ (f : (Fin R → Finset (Sym2 V)) → Finset (Sym2 V) → Finset (Sym2 V) →
    Finset (Sym2 V) → ℝ) : ℝ :=
  es p E R fun S => ex (fun _ => p) N fun Tn =>
    jointExpect (fun _ => p) C π fun Tc M => f S Tn Tc M

theorem J_eq (f : Finset (Sym2 V) → Finset (Sym2 V) → ℝ) :
    jointExpect (fun _ => p) C π f
      = ex (fun _ => p) C (fun Tc => ∑ M ∈ Tc.powerset, π Tc M * f Tc M) := by
  rw [← expect_eq_ex]
  rfl

theorem J_add (f g : Finset (Sym2 V) → Finset (Sym2 V) → ℝ) :
    jointExpect (fun _ => p) C π (fun a b => f a b + g a b)
      = jointExpect (fun _ => p) C π f + jointExpect (fun _ => p) C π g := by
  simp only [J_eq, mul_add, Finset.sum_add_distrib, ex_add]

theorem J_const_mul (c : ℝ) (f : Finset (Sym2 V) → Finset (Sym2 V) → ℝ) :
    jointExpect (fun _ => p) C π (fun a b => c * f a b)
      = c * jointExpect (fun _ => p) C π f := by
  simp only [J_eq]
  rw [← ex_const_mul]
  refine ex_congr _ _ fun Tc _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring


theorem J_mono (hp : 0 ≤ p) (hp1 : p ≤ 1) (hπ : IsRandMatching C π)
    (f g : Finset (Sym2 V) → Finset (Sym2 V) → ℝ)
    (h : ∀ Tc M, Tc ⊆ C → M ⊆ Tc → IsMatchingSet M → f Tc M ≤ g Tc M) :
    jointExpect (fun _ => p) C π f ≤ jointExpect (fun _ => p) C π g := by
  simp only [J_eq]
  refine ex_mono _ _ (fun _ _ => ⟨hp, hp1⟩) fun Tc hTc => Finset.sum_le_sum fun M _ => ?_
  obtain ⟨h0, _, hs⟩ := hπ Tc hTc
  rcases eq_or_ne (π Tc M) 0 with e | e
  · simp [e]
  · exact mul_le_mul_of_nonneg_left (h Tc M hTc (hs M e).1 (hs M e).2) (h0 M)

theorem J_one (hπ : IsRandMatching C π) (c : ℝ) :
    jointExpect (fun _ => p) C π (fun _ _ => c) = c := by
  rw [J_eq]
  rw [ex_congr (fun _ => p) C (g := fun _ => c), ex_const]
  intro Tc hTc
  rw [← Finset.sum_mul, (hπ Tc hTc).2.1, one_mul]

theorem J_sum {ι : Type*} (hπ : IsRandMatching C π) (s : Finset ι)
    (f : ι → Finset (Sym2 V) → Finset (Sym2 V) → ℝ) :
    jointExpect (fun _ => p) C π (fun a b => ∑ i ∈ s, f i a b)
      = ∑ i ∈ s, jointExpect (fun _ => p) C π (f i) := by
  induction s using Finset.induction with
  | empty => simp [J_one p C π hπ]
  | insert a s ha ih => simp only [Finset.sum_insert ha, J_add, ih]

section Phi
variable (hp : 0 ≤ p) (hp1 : p ≤ 1) (hπ : IsRandMatching C π)

theorem Φ_add (f g : (Fin R → Finset (Sym2 V)) → Finset (Sym2 V) → Finset (Sym2 V) →
    Finset (Sym2 V) → ℝ) :
    Φ p C N R E π (fun S a b c => f S a b c + g S a b c)
      = Φ p C N R E π f + Φ p C N R E π g := by
  simp only [Φ, J_add, ex_add, es_add]

theorem Φ_const_mul (k : ℝ) (f : (Fin R → Finset (Sym2 V)) → Finset (Sym2 V) → Finset (Sym2 V) →
    Finset (Sym2 V) → ℝ) :
    Φ p C N R E π (fun S a b c => k * f S a b c) = k * Φ p C N R E π f := by
  simp only [Φ, J_const_mul, ex_const_mul, es_const_mul]

theorem Φ_sum {ι : Type*} (hπ : IsRandMatching C π) (s : Finset ι)
    (f : ι → (Fin R → Finset (Sym2 V)) → Finset (Sym2 V) → Finset (Sym2 V) →
    Finset (Sym2 V) → ℝ) :
    Φ p C N R E π (fun S a b c => ∑ i ∈ s, f i S a b c)
      = ∑ i ∈ s, Φ p C N R E π (f i) := by
  simp only [Φ, J_sum p C π hπ, ex_sum, es_sum]

/-- Factorization over the three independent sources of randomness. -/
theorem Φ_prod (a : (Fin R → Finset (Sym2 V)) → ℝ) (b : Finset (Sym2 V) → ℝ)
    (c : Finset (Sym2 V) → Finset (Sym2 V) → ℝ) :
    Φ p C N R E π (fun S Tn Tc M => a S * b Tn * c Tc M)
      = es p E R a * ex (fun _ => p) N b * jointExpect (fun _ => p) C π c := by
  unfold Φ
  have h1 : ∀ S : Fin R → Finset (Sym2 V), (ex (fun _ => p) N fun Tn =>
      jointExpect (fun _ => p) C π fun Tc M => a S * b Tn * c Tc M)
      = (ex (fun _ => p) N b * jointExpect (fun _ => p) C π c) * a S := by
    intro S
    simp only [J_const_mul]
    rw [mul_comm (ex (fun _ => p) N b), mul_assoc, mul_comm _ (a S), ← mul_assoc,
      mul_comm _ (a S), ← ex_const_mul (fun _ => p) N]
    refine ex_congr _ _ fun Tn _ => ?_
    ring
  rw [funext h1, es_const_mul]
  ring

theorem Φ_one (hπ : IsRandMatching C π) (k : ℝ) :
    Φ p C N R E π (fun _ _ _ _ => k) = k := by
  simp only [Φ, J_one p C π hπ, ex_const, es_const]

theorem Φ_mono (hp : 0 ≤ p) (hp1 : p ≤ 1) (hπ : IsRandMatching C π)
    (f g : (Fin R → Finset (Sym2 V)) → Finset (Sym2 V) → Finset (Sym2 V) →
    Finset (Sym2 V) → ℝ)
    (h : ∀ S Tn Tc M, (∀ i, S i ⊆ E) → Tn ⊆ N → Tc ⊆ C → M ⊆ Tc → IsMatchingSet M →
      f S Tn Tc M ≤ g S Tn Tc M) :
    Φ p C N R E π f ≤ Φ p C N R E π g := by
  refine es_mono p E R hp hp1 fun S hS => ?_
  refine ex_mono _ _ (fun _ _ => ⟨hp, hp1⟩) fun Tn hTn => ?_
  exact J_mono p C π hp hp1 hπ _ _ fun Tc M h1 h2 h3 => h S Tn Tc M hS hTn h1 h2 h3

end Phi
end Total

/-! ### Facts about matchings and loads -/

theorem cover_sum (M : Finset (Sym2 V)) (hM : IsMatchingSet M) (A : Finset (Sym2 V)) (v : V) :
    coverInd (M ∩ A) v = ∑ e ∈ A.filter (fun e => v ∈ e), if e ∈ M then (1 : ℝ) else 0 := by
  unfold coverInd covered
  rw [Finset.sum_boole]
  have hcard : ((A.filter fun e => v ∈ e).filter fun e => e ∈ M).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    simp only [Finset.mem_filter] at ha hb
    exact hM.2 a ha.2 b hb.2 v ha.1.2 hb.1.2
  split_ifs with h
  · obtain ⟨e, he, hv⟩ := (Finset.mem_filter.mp h).2
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp he
    have : 0 < ((A.filter fun e => v ∈ e).filter fun e => e ∈ M).card :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h2, hv⟩, h1⟩⟩
    have : ((A.filter fun e => v ∈ e).filter fun e => e ∈ M).card = 1 := by omega
    rw [this, Nat.cast_one]
  · have : ((A.filter fun e => v ∈ e).filter fun e => e ∈ M) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro e he hc
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp he
      exact h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, Finset.mem_inter.mpr ⟨hc, h1⟩, h2⟩)
    rw [this, Finset.card_empty, Nat.cast_zero]

/-- Double counting: summing over vertices counts every non-loop edge twice. -/
theorem sum_vertex (F : Finset (Sym2 V)) (hF : ∀ e ∈ F, ¬ e.IsDiag) (z : Sym2 V → ℝ) :
    ∑ v, ∑ e ∈ F.filter (fun e => v ∈ e), z e = 2 * ∑ e ∈ F, z e := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← Finset.sum_filter]
  have hc : (Finset.univ.filter fun v => v ∈ e).card = 2 := by
    have h1 := hF e he
    induction e using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := by simpa using h1
      have : (Finset.univ.filter fun v => v ∈ s(a, b)) = {a, b} := by
        ext v; simp
      rw [this, Finset.card_pair hab]
  rw [Finset.sum_const, hc]
  simp

/-- A sum over the edges of `N` at `v` as a sum over the other endpoint. -/
theorem sum_at (N : Finset (Sym2 V)) (g : Sym2 V → ℝ) (v : V) :
    ∑ e ∈ N.filter (fun e => v ∈ e), g e = ∑ u, if s(v, u) ∈ N then g s(v, u) else 0 := by
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun u _ => s(v, u)) ?_ ?_ ?_ ?_
  · intro u hu
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hu).2, Sym2.mem_mk_left _ _⟩
  · intro a _ b _ h
    exact Sym2.congr_right.mp h
  · intro e he
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp he
    obtain ⟨u, rfl⟩ := Sym2.mem_iff_exists.mp h2
    exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩
  · intro _ _
    rfl

theorem sum_edges_le (N : Finset (Sym2 V)) (c : V → V → ℝ) (hc : ∀ u v, 0 ≤ c u v)
    (g : Sym2 V → ℝ) (hg : ∀ u v, s(u, v) ∈ N → g s(u, v) ≤ c u v) :
    ∑ e ∈ N, g e ≤ ∑ u, ∑ v, c u v := by
  have h1 : ∀ e ∈ N, g e ≤ c e.out.1 e.out.2 := by
    intro e he
    have h : s(e.out.1, e.out.2) = e := Quot.out_eq e
    have := hg e.out.1 e.out.2 (by rw [h]; exact he)
    rwa [h] at this
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Fintype.sum_prod_type']
  have hinj : Set.InjOn (fun e : Sym2 V => e.out) (N : Set (Sym2 V)) := by
    intro a _ b _ h
    have e1 : s(a.out.1, a.out.2) = a := Quot.out_eq a
    have e2 : s(b.out.1, b.out.2) = b := Quot.out_eq b
    change a.out = b.out at h
    rw [← e1, ← e2, h]
  rw [← Finset.sum_image (f := fun x : V × V => c x.1 x.2) hinj]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => hc _ _

/-! ### The pointwise inequality -/

theorem pointwise (E H Tn Tc M : Finset (Sym2 V)) (C N : Finset (Sym2 V))
    (hCN : Disjoint C N) (hCE : C ⊆ E) (hNE : N ⊆ E) (hE : ∀ e ∈ E, ¬ e.IsDiag)
    (hTn : Tn ⊆ N) (hTc : Tc ⊆ C) (hM : M ⊆ Tc) (hMm : IsMatchingSet M)
    (x : Sym2 V → ℝ) (hx0 : ∀ e, 0 ≤ x e)
    (hxsupp : ∀ e, 0 < x e → (e ∈ M ∧ e ∈ H) ∨ (e ∈ N ∧ e ∈ H ∧ e ∈ Tn ∧ ∀ v ∈ e, v ∉ covered M))
    (hxC : ∀ e ∈ C, x e = if e ∈ M ∧ e ∈ H then 1 else 0)
    (load' : V → ℝ) (hload : ∀ v, load' v = ∑ e ∈ (C ∪ N).filter (fun e => v ∈ e), x e) :
    ∑ e ∈ C, x e + ∑ e ∈ N, x e - ∑ v, max (load' v - 1) 0 - ∑ e ∈ N, x e ^ 2
      ≤ (mu (H ∩ (Tc ∪ Tn)) : ℝ) := by
  set F := (C ∪ N).filter (fun e => 0 < x e) with hF
  set K : SimpleGraph V := SimpleGraph.fromEdgeSet (F : Set (Sym2 V)) with hK
  set KN : SimpleGraph V := SimpleGraph.fromEdgeSet ((F ∩ N : Finset (Sym2 V)) : Set (Sym2 V))
    with hKN
  clear_value K KN
  have hFd : ∀ e ∈ F, ¬ e.IsDiag := by
    intro e he
    have := (Finset.mem_filter.mp he).1
    rcases Finset.mem_union.mp this with h | h
    exacts [hE e (hCE h), hE e (hNE h)]
  have hKE : K.edgeFinset = F := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, hK, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      Finset.mem_coe]
    exact ⟨fun h => h.1, fun h => ⟨h, hFd e h⟩⟩
  have hKNE : KN.edgeFinset = F ∩ N := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, hKN, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      Finset.mem_coe]
    exact ⟨fun h => h.1, fun h => ⟨h, hFd e (Finset.mem_inter.mp h).1⟩⟩
  have hsumF : ∀ (A : Finset (Sym2 V)), A ⊆ C ∪ N →
      ∑ e ∈ A.filter (fun e => 0 < x e), x e = ∑ e ∈ A, x e := by
    intro A _
    refine Finset.sum_filter_of_ne fun e _ h => ?_
    exact lt_of_le_of_ne (hx0 e) h.symm
  have hlK : ∀ v, load K x v = load' v := by
    intro v
    unfold load
    rw [hKE, hload, hF, Finset.filter_comm]
    exact hsumF _ (Finset.filter_subset _ _)
  have hx0' : ∀ e ∈ K.edgeFinset, 0 ≤ x e := fun e _ => hx0 e
  obtain ⟨hfrac, hsupp, hloss, hone⟩ := lemma_4_4 K x hx0'
  set y := repair K x with hy
  have hyx : ∀ e ∈ K.edgeFinset, y e ≤ x e := by
    intro e _
    rw [hy]
    unfold repair
    refine div_le_self (hx0 e) ?_
    induction e using Sym2.ind with
    | h a b => rw [Sym2.lift_mk]; exact le_max_left _ _
  have hKNle : KN.edgeFinset ⊆ K.edgeFinset := by
    rw [hKE, hKNE]; exact Finset.inter_subset_left
  have hfracN : IsFracMatching KN y := by
    refine ⟨fun e he => hfrac.1 e (hKNle he), fun v => le_trans ?_ (hfrac.2 v)⟩
    unfold load
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ hKNle)
      fun e he _ => hfrac.1 e (Finset.mem_filter.mp he).1
  have h43 := lemma_4_3 KN y hfracN
  -- the crucial matching
  set MH := M ∩ H with hMH
  have hMC : M ⊆ C := hM.trans hTc
  have hMHF : MH ⊆ F := by
    intro e he
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp he
    refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (hMC h1), ?_⟩
    rw [hxC e (hMC h1), if_pos ⟨h1, h2⟩]
    exact one_pos
  have hcov : ∀ e ∈ M, ∀ v ∈ e, v ∈ covered M := fun e he v hv =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, he, hv⟩
  have hy1 : ∀ e ∈ MH, y e = 1 := by
    intro e he
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp he
    have hload1 : ∀ v ∈ e, load K x v = 1 := by
      intro v hv
      rw [hlK, hload, Finset.sum_eq_single_of_mem e]
      · rw [hxC e (hMC h1), if_pos ⟨h1, h2⟩]
      · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (hMC h1), hv⟩
      · intro f hf hfe
        by_contra hne
        have hpos := lt_of_le_of_ne (hx0 f) (Ne.symm hne)
        have hvf := (Finset.mem_filter.mp hf).2
        rcases hxsupp f hpos with ⟨hfM, _⟩ | ⟨_, _, _, hunc⟩
        · exact hfe (hMm.2 f hfM e h1 v hvf hv)
        · exact hunc v hvf (hcov e h1 v hv)
    have hx1 : x e = 1 := by rw [hxC e (hMC h1), if_pos ⟨h1, h2⟩]
    have heK : e ∈ K.edgeFinset := by rw [hKE]; exact hMHF he
    clear he h1 h2
    induction e using Sym2.ind with
    | h a b =>
      exact hone a b (by simpa using heK) hx1 (hload1 a (Sym2.mem_mk_left _ _))
        (hload1 b (Sym2.mem_mk_right _ _))
  -- the noncrucial matching
  have hne : (KN.edgeFinset.powerset.filter IsMatchingSet).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _, by simp [IsMatchingSet]⟩⟩
  obtain ⟨MN, hMN, hMNc⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  obtain ⟨hMNs, hMNm⟩ := Finset.mem_filter.mp hMN
  rw [Finset.mem_powerset, hKNE] at hMNs
  have hMNx : ∀ e ∈ MN, e ∈ N ∧ e ∈ H ∧ e ∈ Tn ∧ ∀ v ∈ e, v ∉ covered M := by
    intro e he
    obtain ⟨h1, h2⟩ := Finset.mem_inter.mp (hMNs he)
    have hpos := (Finset.mem_filter.mp h1).2
    rcases hxsupp e hpos with ⟨hc, _⟩ | h
    · exact absurd h2 (Finset.disjoint_left.mp hCN (hMC hc))
    · exact h
  have hdisj : Disjoint MH MN := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    exact Finset.disjoint_left.mp hCN (hMC (Finset.mem_inter.mp h1).1) (hMNx e h2).1
  have hsubU : MH ∪ MN ⊆ H ∩ (Tc ∪ Tn) := by
    intro e he
    rcases Finset.mem_union.mp he with h | h
    · obtain ⟨h1, h2⟩ := Finset.mem_inter.mp h
      exact Finset.mem_inter.mpr ⟨h2, Finset.mem_union_left _ (hM h1)⟩
    · exact Finset.mem_inter.mpr ⟨(hMNx e h).2.1, Finset.mem_union_right _ (hMNx e h).2.2.1⟩
  have hmatch : IsMatchingSet (MH ∪ MN) := by
    constructor
    · intro e he
      rcases Finset.mem_union.mp he with h | h
      · exact hMm.1 e (Finset.mem_inter.mp h).1
      · exact hMNm.1 e h
    · intro a ha b hb v hva hvb
      rcases Finset.mem_union.mp ha with h1 | h1 <;> rcases Finset.mem_union.mp hb with h2 | h2
      · exact hMm.2 a (Finset.mem_inter.mp h1).1 b (Finset.mem_inter.mp h2).1 v hva hvb
      · exact absurd (hcov a (Finset.mem_inter.mp h1).1 v hva) ((hMNx b h2).2.2.2 v hvb)
      · exact absurd (hcov b (Finset.mem_inter.mp h2).1 v hvb) ((hMNx a h1).2.2.2 v hva)
      · exact hMNm.2 a h1 b h2 v hva hvb
  have hmu : MH.card + mu KN.edgeFinset ≤ mu (H ∩ (Tc ∪ Tn)) := by
    have e1 : mu KN.edgeFinset = MN.card := hMNc
    rw [e1, ← Finset.card_union_of_disjoint hdisj]
    exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hsubU, hmatch⟩)
  -- total weight of `y`
  have htot : total K y = (MH.card : ℝ) + ∑ e ∈ KN.edgeFinset, y e := by
    unfold total
    have e1 : K.edgeFinset = MH ∪ KN.edgeFinset := by
      rw [hKE, hKNE]
      apply Finset.Subset.antisymm
      · intro e he
        have hpos := (Finset.mem_filter.mp he).2
        rcases hxsupp e hpos with h | h
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr h)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨he, h.1⟩)
      · exact Finset.union_subset hMHF Finset.inter_subset_left
    have d : Disjoint MH KN.edgeFinset := by
      rw [Finset.disjoint_left, hKNE]
      intro e h1 h2
      exact Finset.disjoint_left.mp hCN (hMC (Finset.mem_inter.mp h1).1) (Finset.mem_inter.mp h2).2
    rw [e1, Finset.sum_union d, Finset.sum_congr rfl hy1]
    simp
  have hsq : ∑ e ∈ KN.edgeFinset, y e ^ 2 ≤ ∑ e ∈ N, x e ^ 2 := by
    refine le_trans (Finset.sum_le_sum fun e he => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (s := KN.edgeFinset) ?_ fun _ _ _ => sq_nonneg _)
    · exact pow_le_pow_left₀ (hfrac.1 e (hKNle he)) (hyx e (hKNle he)) 2
    · rw [hKNE]; exact Finset.inter_subset_right
  have htx : total K x = ∑ e ∈ C, x e + ∑ e ∈ N, x e := by
    unfold total
    rw [hKE, hF, hsumF _ (Finset.Subset.refl _), Finset.sum_union hCN]
  have hlx : ∑ v, max (load K x v - 1) 0 = ∑ v, max (load' v - 1) 0 := by
    simp only [hlK]
  have hmuR : (MH.card : ℝ) + mu KN.edgeFinset ≤ mu (H ∩ (Tc ∪ Tn)) := by exact_mod_cast hmu
  rw [← htx, ← hlx]
  have e1 : total KN y = ∑ e ∈ KN.edgeFinset, y e := rfl
  linarith


theorem ex_nonneg' (p : ℝ) (hp : 0 ≤ p) (hp1 : p ≤ 1) (E : Finset (Sym2 V))
    (f : Finset (Sym2 V) → ℝ) (h : ∀ T ⊆ E, 0 ≤ f T) : 0 ≤ ex (fun _ => p) E f := by
  have := ex_mono (fun _ : Sym2 V => p) E (fun _ _ => ⟨hp, hp1⟩) (f := fun _ => 0) (g := f) h
  rwa [ex_const] at this

set_option maxHeartbeats 2000000 in
/-- The main estimate, clause (b). -/
theorem main_bound (G : SimpleGraph V) (p δ C0 : ℝ) (hp : 0 < p) (hp1 : p ≤ 1)
    (hδ : 0 < δ) (hδ5 : δ ≤ 1 / 5) (hC0 : 0 < C0)
    (h31 : ∀ (G : SimpleGraph V) (q : Sym2 V → ℝ), (∀ e ∈ G.edgeFinset, 0 ≤ q e ∧ q e ≤ 1) →
      ∀ π : Finset (Sym2 V) → Finset (Sym2 V) → ℝ, IsRandMatching G.edgeFinset π →
      ∃ π' : Finset (Sym2 V) → Finset (Sym2 V) → ℝ, IsRandMatching G.edgeFinset π' ∧
        (∀ v, marg q G.edgeFinset π' v = marg q G.edgeFinset π v) ∧
        ∑ u, ∑ v, |covCover q G.edgeFinset π' u v| ≤ C0 * expectedSize q G.edgeFinset π)
    (E : Finset (Sym2 V)) (hGE : G.edgeFinset = E)
    (MM : Finset (Sym2 V) → Finset (Sym2 V)) (hMM : IsMaxMatchingRule E MM)
    (R : ℕ) (hR0 : 0 < R) (hR1 : 1 ≤ (R : ℝ) * (p * δ ^ 4))
    (hR2 : Real.log (1 / δ) ≤ (R : ℝ) * (p * δ ^ 4)) :
    (1 - (C0 + 3) * δ) * ex (fun _ => p) E (fun T => (mu T : ℝ)) ≤
      es p E R (fun S => ex (fun _ => p) E (fun T => (mu (sampleUnion MM S ∩ T) : ℝ))) := by
  have hE : ∀ e ∈ E, ¬ e.IsDiag := by
    intro e he
    rw [← hGE] at he
    exact G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp he)
  set γ : ℝ := 1 - δ with hγ
  set τ : ℝ := p * δ ^ 4 with hτ
  have hτ0 : 0 < τ := by positivity
  have hγ0 : 0 < γ := by rw [hγ]; linarith
  have hγ1 : γ ≤ 1 := by rw [hγ]; linarith
  have hγ2 : 1 / 2 ≤ γ := by rw [hγ]; linarith
  have hp01 : ∀ (A : Finset (Sym2 V)), ∀ e ∈ A, 0 ≤ (fun _ : Sym2 V => p) e ∧
      (fun _ : Sym2 V => p) e ≤ 1 := fun _ _ _ => ⟨hp.le, hp1⟩
  set q : Sym2 V → ℝ := fun e => ex (fun _ => p) E (fun T => if e ∈ MM T then 1 else 0) with hq
  have hq0 : ∀ e, 0 ≤ q e := fun e => ex_nonneg' p hp.le hp1 E _ fun T _ => by
    split_ifs <;> norm_num
  have hq1 : ∀ e, q e ≤ 1 := by
    intro e
    have := ex_mono (fun _ : Sym2 V => p) E (hp01 E)
      (f := fun T => if e ∈ MM T then (1 : ℝ) else 0) (g := fun _ => 1)
      (fun T _ => by split_ifs <;> norm_num)
    rwa [ex_const] at this
  set Q : ℝ := ex (fun _ => p) E (fun T => (mu T : ℝ)) with hQ
  have hQsum : Q = ∑ e ∈ E, q e := by
    rw [hQ, hq, ← ex_sum]
    refine ex_congr _ _ fun T hT => ?_
    obtain ⟨h1, _, h3⟩ := hMM T hT
    rw [Finset.sum_boole, ← h3]
    congr 2
    ext e
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨hT (h1 h), h⟩, fun h => h.2⟩
  have hqv : ∀ v, ∑ e ∈ E.filter (fun e => v ∈ e), q e ≤ 1 := by
    intro v
    rw [hq, ← ex_sum]
    have := ex_mono (fun _ : Sym2 V => p) E (hp01 E)
      (f := fun T => ∑ e ∈ E.filter (fun e => v ∈ e), if e ∈ MM T then (1 : ℝ) else 0)
      (g := fun _ => 1) (fun T hT => by
        rw [← cover_sum (MM T) (hMM T hT).2.1 E v]
        unfold coverInd
        split_ifs <;> norm_num)
    rwa [ex_const] at this
  set C : Finset (Sym2 V) := E.filter (fun e => τ ≤ q e) with hC
  set N : Finset (Sym2 V) := E \ C with hN
  have hCE : C ⊆ E := Finset.filter_subset _ _
  have hNE : N ⊆ E := Finset.sdiff_subset
  have hCN : Disjoint C N := Finset.disjoint_sdiff
  have hCuN : C ∪ N = E := Finset.union_sdiff_of_subset hCE
  have hNτ : ∀ e ∈ N, q e < τ := by
    intro e he
    obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp he
    by_contra h
    exact h2 (Finset.mem_filter.mpr ⟨h1, not_lt.mp h⟩)
  -- the feasible algorithm on the crucial edges
  set π : Finset (Sym2 V) → Finset (Sym2 V) → ℝ := fun S M =>
    γ * ex (fun _ => p) N (fun T => if M = MM (S ∪ T) ∩ C then 1 else 0)
      + (1 - γ) * (if M = ∅ then 1 else 0) with hπdef
  have hsumπ : ∀ S ⊆ C, ∀ c : Finset (Sym2 V) → ℝ, ∑ M ∈ S.powerset, π S M * c M
      = γ * ex (fun _ => p) N (fun T => if MM (S ∪ T) ∩ C ⊆ S then c (MM (S ∪ T) ∩ C) else 0)
        + (1 - γ) * c ∅ := by
    intro S _ c
    simp only [hπdef, add_mul, Finset.sum_add_distrib]
    congr 1
    · simp only [mul_assoc]
      rw [← Finset.mul_sum]
      congr 1
      have : ∀ M : Finset (Sym2 V), ex (fun _ => p) N
            (fun T => if M = MM (S ∪ T) ∩ C then 1 else 0) * c M
          = ex (fun _ => p) N (fun T => (if M = MM (S ∪ T) ∩ C then 1 else 0) * c M) := by
        intro M
        rw [mul_comm, ← ex_const_mul]
        exact ex_congr _ _ fun _ _ => mul_comm _ _
      simp only [this]
      rw [← ex_sum]
      refine ex_congr _ _ fun T _ => ?_
      simp only [ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_powerset]
    · simp
  have hsub : ∀ S ⊆ C, ∀ T ⊆ N, MM (S ∪ T) ∩ C ⊆ S ∧ IsMatchingSet (MM (S ∪ T) ∩ C) := by
    intro S hS T hT
    have hU : S ∪ T ⊆ E := Finset.union_subset (hS.trans hCE) (hT.trans hNE)
    obtain ⟨h1, h2, _⟩ := hMM _ hU
    refine ⟨fun e he => ?_, fun e he => h2.1 e (Finset.mem_inter.mp he).1,
      fun a ha b hb v hva hvb => h2.2 a (Finset.mem_inter.mp ha).1 b (Finset.mem_inter.mp hb).1
        v hva hvb⟩
    obtain ⟨he1, he2⟩ := Finset.mem_inter.mp he
    rcases Finset.mem_union.mp (h1 he1) with h | h
    · exact h
    · exact absurd (hT h) (Finset.disjoint_left.mp hCN he2)
  have hsumπ' : ∀ S ⊆ C, ∀ c : Finset (Sym2 V) → ℝ, ∑ M ∈ S.powerset, π S M * c M
      = γ * ex (fun _ => p) N (fun T => c (MM (S ∪ T) ∩ C)) + (1 - γ) * c ∅ := by
    intro S hS c
    rw [hsumπ S hS c]
    congr 2
    refine ex_congr _ _ fun T hT => ?_
    rw [if_pos (hsub S hS T hT).1]
  have hπ : IsRandMatching C π := by
    intro S hS
    refine ⟨fun M => ?_, ?_, fun M hM => ?_⟩
    · simp only [hπdef]
      refine add_nonneg (mul_nonneg hγ0.le (ex_nonneg' p hp.le hp1 N _ fun T _ => ?_))
        (mul_nonneg (by linarith) ?_)
      · split_ifs <;> norm_num
      · split_ifs <;> norm_num
    · have := hsumπ' S hS (fun _ => 1)
      simp only [mul_one, ex_const] at this
      rw [this]; ring
    · by_cases h0 : M = ∅
      · subst h0
        exact ⟨Finset.empty_subset _, by simp [IsMatchingSet]⟩
      · by_contra hcon
        apply hM
        simp only [hπdef, if_neg h0, mul_zero, add_zero]
        rw [ex_congr (fun _ => p) N (g := fun _ => 0), ex_const, mul_zero]
        intro T hT
        rw [if_neg]
        intro e
        apply hcon
        rw [e]
        exact hsub S hS T hT
  have hJπ : ∀ c : Finset (Sym2 V) → ℝ, jointExpect (fun _ => p) C π (fun _ M => c M)
      = γ * ex (fun _ => p) E (fun T => c (MM T ∩ C)) + (1 - γ) * c ∅ := by
    intro c
    rw [J_eq, ex_congr (fun _ => p) C (g := fun S =>
      γ * ex (fun _ => p) N (fun T => c (MM (S ∪ T) ∩ C)) + (1 - γ) * c ∅)
      (fun S hS => hsumπ' S hS c), ex_add, ex_const_mul, ex_const, ← hCuN,
      ex_union _ _ _ hCN]
  set qC : V → ℝ := fun v => ∑ e ∈ C.filter (fun e => v ∈ e), q e with hqC
  have hmargπ : ∀ v, marg (fun _ => p) C π v = γ * qC v := by
    intro v
    unfold marg
    rw [hJπ (fun M => coverInd M v)]
    have h0 : coverInd (∅ : Finset (Sym2 V)) v = 0 := by simp [coverInd, covered]
    rw [h0, mul_zero, add_zero]
    congr 1
    simp only [hqC, hq]
    rw [← ex_sum]
    exact ex_congr _ _ fun T hT => cover_sum (MM T) (hMM T hT).2.1 C v
  have hsizeπ : expectedSize (fun _ => p) C π = γ * ∑ e ∈ C, q e := by
    unfold expectedSize
    rw [hJπ (fun M => (M.card : ℝ))]
    rw [Finset.card_empty, Nat.cast_zero, mul_zero, add_zero]
    congr 1
    simp only [hq]
    rw [← ex_sum]
    refine ex_congr _ _ fun T _ => ?_
    rw [Finset.sum_boole, Finset.inter_comm, ← Finset.filter_mem_eq_inter]
  set GC : SimpleGraph V := SimpleGraph.fromEdgeSet (C : Set (Sym2 V)) with hGC
  clear_value GC
  have hGCE : GC.edgeFinset = C := by
    ext e
    rw [SimpleGraph.mem_edgeFinset, hGC, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      Finset.mem_coe]
    exact ⟨fun h => h.1, fun h => ⟨h, hE e (hCE h)⟩⟩
  obtain ⟨π', hπ', hmarg, hcov⟩ := h31 GC (fun _ => p) (fun _ _ => ⟨hp.le, hp1⟩) π
    (by rw [hGCE]; exact hπ)
  rw [hGCE] at hπ' hmarg hcov
  set QC : ℝ := ∑ e ∈ C, q e with hQC
  set QN : ℝ := ∑ e ∈ N, q e with hQN
  have hQC0 : 0 ≤ QC := Finset.sum_nonneg fun e _ => hq0 e
  have hQN0 : 0 ≤ QN := Finset.sum_nonneg fun e _ => hq0 e
  have hQCN : Q = QC + QN := by rw [hQsum, hQC, hQN, ← Finset.sum_union hCN, hCuN]
  set cv : V → V → ℝ := fun u v => |covCover (fun _ => p) C π' u v| with hcv
  have hcv0 : ∀ u v, 0 ≤ cv u v := fun u v => abs_nonneg _
  set Γ : ℝ := ∑ u, ∑ v, cv u v with hΓ
  have hΓ0 : 0 ≤ Γ := Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ => hcv0 u v
  have hΓQ : Γ ≤ C0 * Q := by
    refine le_trans hcov (mul_le_mul_of_nonneg_left ?_ hC0.le)
    rw [hsizeπ, hQCN]
    have := mul_le_mul_of_nonneg_right hγ1 hQC0
    linarith
  -- the non-coverage indicators
  set U : Finset (Sym2 V) → V → ℝ := fun M v => 1 - coverInd M v with hU
  have hU01 : ∀ M v, U M v = 0 ∨ U M v = 1 := by
    intro M v
    simp only [hU, coverInd]
    split_ifs <;> norm_num
  have hU0 : ∀ M v, 0 ≤ U M v := fun M v => by rcases hU01 M v with h | h <;> rw [h]; norm_num
  have hUsq : ∀ M v, U M v * U M v = U M v := fun M v => by
    rcases hU01 M v with h | h <;> rw [h] <;> ring
  set a : V → ℝ := fun v => 1 - γ * qC v with ha
  have hqC0 : ∀ v, 0 ≤ qC v := fun v => Finset.sum_nonneg fun e _ => hq0 e
  set n : V → V → ℝ := fun v u => if s(v, u) ∈ N then q s(v, u) else 0 with hn
  have hn0 : ∀ v u, 0 ≤ n v u := fun v u => by
    simp only [hn]; split_ifs; exacts [hq0 _, le_refl 0]
  have hnτ : ∀ v u, n v u ≤ τ := fun v u => by
    simp only [hn]; split_ifs with h; exacts [(hNτ _ h).le, hτ0.le]
  have hnsymm : ∀ v u, n v u = n u v := fun v u => by simp only [hn, Sym2.eq_swap]
  set r : V → ℝ := fun v => ∑ u, n v u with hr
  have hr0 : ∀ v, 0 ≤ r v := fun v => Finset.sum_nonneg fun u _ => hn0 v u
  have hrq : ∀ v, qC v + r v = ∑ e ∈ E.filter (fun e => v ∈ e), q e := by
    intro v
    have : r v = ∑ e ∈ N.filter (fun e => v ∈ e), q e := (sum_at N q v).symm
    rw [this, hqC, ← Finset.sum_union (Finset.disjoint_filter_filter hCN), ← Finset.filter_union,
      hCuN]
  have haδ : ∀ v, δ + γ * r v ≤ a v := by
    intro v
    have h1 : qC v + r v ≤ 1 := (hrq v).le.trans (hqv v)
    have := mul_le_mul_of_nonneg_left h1 hγ0.le
    simp only [ha]
    rw [hγ] at this ⊢
    linarith
  have haδ' : ∀ v, δ ≤ a v := fun v => by
    have := haδ v
    have := mul_nonneg hγ0.le (hr0 v)
    linarith
  have ha0 : ∀ v, 0 < a v := fun v => lt_of_lt_of_le hδ (haδ' v)
  have hra : ∀ v, r v / a v ≤ ∑ e ∈ E.filter (fun e => v ∈ e), q e := by
    intro v
    rw [div_le_iff₀ (ha0 v), ← hrq v]
    have h1 : qC v + r v ≤ 1 := (hrq v).le.trans (hqv v)
    have h2 : γ * qC v * (qC v + r v) ≤ qC v := by
      have h3 : γ * qC v ≤ qC v := mul_le_of_le_one_left (hqC0 v) hγ1
      have h4 : 0 ≤ qC v + r v := add_nonneg (hqC0 v) (hr0 v)
      have := mul_le_mul h3 h1 h4 (hqC0 v)
      linarith
    simp only [ha]
    nlinarith
  have hJ1 : ∀ v, jointExpect (fun _ => p) C π' (fun _ M => U M v) = a v := by
    intro v
    have : (fun (_ : Finset (Sym2 V)) (M : Finset (Sym2 V)) => U M v)
        = fun _ M => 1 + (-1) * coverInd M v := by
      funext _ M; simp only [hU]; ring
    rw [this, J_add, J_one _ _ _ hπ', J_const_mul]
    have e : jointExpect (fun _ => p) C π' (fun _ M => coverInd M v) = γ * qC v := by
      have := hmarg v
      rw [hmargπ] at this
      exact this
    rw [e]
    simp only [ha]; ring
  have hJ2 : ∀ u v, jointExpect (fun _ => p) C π' (fun _ M => U M u * U M v)
      = a u * a v + covCover (fun _ => p) C π' u v := by
    intro u v
    have : (fun (_ : Finset (Sym2 V)) (M : Finset (Sym2 V)) => U M u * U M v)
        = fun _ M => (1 + (-1) * coverInd M u) + ((-1) * coverInd M v
          + coverInd M u * coverInd M v) := by
      funext _ M; simp only [hU]; ring
    have e : ∀ v, jointExpect (fun _ => p) C π' (fun _ M => coverInd M v) = γ * qC v := by
      intro v
      have := hmarg v
      rw [hmargπ] at this
      exact this
    have em : ∀ v, marg (fun _ => p) C π' v = γ * qC v := e
    rw [this, J_add, J_add, J_add, J_one _ _ _ hπ', J_const_mul, J_const_mul, e, e]
    unfold covCover
    rw [em, em]
    simp only [ha]; ring
  have hJ2le : ∀ u v, jointExpect (fun _ => p) C π' (fun _ M => U M u * U M v)
      ≤ a u * a v + cv u v := by
    intro u v
    rw [hJ2]
    simp only [hcv]
    have := le_abs_self (covCover (fun _ => p) C π' u v)
    linarith
  -- the sample frequencies
  set B : Sym2 V → Finset (Sym2 V) → ℝ := fun e T => if e ∈ MM T then 1 else 0 with hB
  have hBq : ∀ e, ex (fun _ => p) E (B e) = q e := fun e => rfl
  have hB01 : ∀ e T, B e T = 0 ∨ B e T = 1 := fun e T => by
    simp only [hB]; split_ifs <;> simp
  set f : Sym2 V → (Fin R → Finset (Sym2 V)) → ℝ := fun e S => (1 / R) * ∑ i, B e (S i) with hf
  have hRR : (0 : ℝ) < R := by exact_mod_cast hR0
  have hf0 : ∀ e S, 0 ≤ f e S := by
    intro e S
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => ?_)
    rcases hB01 e (S i) with h | h <;> rw [h]; norm_num
  have hEf : ∀ e, es p E R (f e) = q e := by
    intro e
    have : es p E R (f e) = (1 / R) * ∑ i : Fin R, es p E R (fun S => B e (S i)) := by
      rw [← es_sum, ← es_const_mul]
    rw [this]
    simp only [es_one, hBq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hEff : ∀ e e', es p E R (fun S => f e S * f e' S)
      = (1 / R) ^ 2 * ∑ i : Fin R, ∑ j : Fin R, es p E R (fun S => B e (S i) * B e' (S j)) := by
    intro e e'
    have : (fun S => f e S * f e' S) = fun S : Fin R → Finset (Sym2 V) =>
        (1 / R) ^ 2 * ∑ i : Fin R, ∑ j : Fin R, B e (S i) * B e' (S j) := by
      funext S
      simp only [hf]
      rw [← Finset.sum_mul_sum]
      ring
    rw [this, es_const_mul, es_sum]
    simp only [es_sum]
  have hsumij : ∀ (x y : ℝ), ∑ i : Fin R, ∑ j : Fin R, (if i = j then x else y)
      = R * x + (R * R - R) * y := by
    intro x y
    have : ∀ i : Fin R, ∑ j : Fin R, (if i = j then x else y) = x + ((R : ℝ) - 1) * y := by
      intro i
      have e : ∀ j : Fin R, (if i = j then x else y) = y + (if i = j then x - y else 0) := by
        intro j; split_ifs <;> ring
      simp only [e]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    simp only [this]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hRτ : 1 / (R : ℝ) ≤ τ := by
    rw [div_le_iff₀ hRR, mul_comm]
    exact hR1
  have hEfsq : ∀ e ∈ N, es p E R (fun S => f e S * f e S) ≤ 2 * τ * q e := by
    intro e he
    have : ∀ i j : Fin R, es p E R (fun S => B e (S i) * B e (S j))
        = if i = j then q e else q e * q e := by
      intro i j
      split_ifs with h
      · subst h
        have : (fun S : Fin R → Finset (Sym2 V) => B e (S i) * B e (S i))
            = fun S => B e (S i) := by
          funext S
          rcases hB01 e (S i) with h | h <;> rw [h] <;> ring
        rw [this, es_one, hBq]
      · rw [es_two p E R i j h, hBq]
    rw [hEff]
    simp only [this]
    rw [hsumij]
    have h1 : (1 / (R : ℝ)) ^ 2 * (R * q e + (R * R - R) * (q e * q e))
        = (1 / R) * q e * (1 - q e) + q e * q e := by
      field_simp
      ring
    rw [h1]
    have h2 : (1 / (R : ℝ)) * q e * (1 - q e) ≤ τ * q e := by
      have h3 : (1 / (R : ℝ)) * q e ≤ τ * q e := mul_le_mul_of_nonneg_right hRτ (hq0 e)
      have h4 : (1 / (R : ℝ)) * q e * (1 - q e) ≤ (1 / (R : ℝ)) * q e :=
        mul_le_of_le_one_right (mul_nonneg (by positivity) (hq0 e)) (by linarith [hq0 e])
      linarith
    have h5 : q e * q e ≤ τ * q e := mul_le_mul_of_nonneg_right (hNτ e he).le (hq0 e)
    linarith
  have hEfne : ∀ e e', e ≠ e' → (∃ v, v ∈ e ∧ v ∈ e') →
      es p E R (fun S => f e S * f e' S) ≤ q e * q e' := by
    rintro e e' hne ⟨v, hv, hv'⟩
    have : ∀ i j : Fin R, es p E R (fun S => B e (S i) * B e' (S j))
        ≤ if i = j then 0 else q e * q e' := by
      intro i j
      split_ifs with h
      · subst h
        have := es_mono p E R hp.le hp1 (f := fun S => B e (S i) * B e' (S i)) (g := fun _ => 0)
          (fun S hS => by
            obtain ⟨_, hm, _⟩ := hMM (S i) (hS i)
            simp only [hB]
            split_ifs with h1 h2
            · exact absurd (hm.2 e h1 e' h2 v hv hv') hne
            all_goals simp)
        rwa [es_const] at this
      · rw [es_two p E R i j h, hBq, hBq]
    rw [hEff]
    refine le_trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => this i j) (sq_nonneg _)) ?_
    rw [hsumij]
    have h1 : (1 / (R : ℝ)) ^ 2 * (R * 0 + (R * R - R) * (q e * q e'))
        = q e * q e' - (1 / R) * (q e * q e') := by
      field_simp
      ring
    rw [h1]
    have : 0 ≤ (1 / (R : ℝ)) * (q e * q e') :=
      mul_nonneg (by positivity) (mul_nonneg (hq0 e) (hq0 e'))
    linarith
  -- crucial edges are rarely missed by `H`
  have hH : ∀ e ∈ C, 1 - δ ≤ es p E R (fun S => if e ∈ sampleUnion MM S then 1 else 0) := by
    intro e he
    have hqτ : τ ≤ q e := (Finset.mem_filter.mp he).2
    have e1 : (fun S : Fin R → Finset (Sym2 V) => if e ∈ sampleUnion MM S then (1 : ℝ) else 0)
        = fun S => 1 + (-1) * ∏ i, (1 - B e (S i)) := by
      funext S
      unfold sampleUnion
      split_ifs with h
      · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hB, hi])]
        ring
      · rw [Finset.prod_eq_one]
        · ring
        intro i _
        have : e ∉ MM (S i) := fun hi => h (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)
        simp [hB, this]
    have e2 : es p E R (fun S => ∏ i, (1 - B e (S i))) = (1 - q e) ^ R := by
      rw [es_prod p E R (fun _ T => 1 - B e T), Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ex_sub, ex_const, hBq]
    rw [e1, es_add, es_const, es_const_mul, e2]
    have h1 : (1 - q e) ^ R ≤ δ := by
      have h2 : 1 - q e ≤ Real.exp (-q e) := by
        have := Real.add_one_le_exp (-q e)
        linarith
      have h3 := pow_le_pow_left₀ (by linarith [hq1 e] : 0 ≤ 1 - q e) h2 R
      refine h3.trans ?_
      rw [← Real.exp_nat_mul]
      have h4 : (R : ℝ) * -q e ≤ Real.log δ := by
        have h5 := mul_le_mul_of_nonneg_left hqτ hRR.le
        rw [one_div, Real.log_inv] at hR2
        linarith
      exact (Real.exp_le_exp.mpr h4).trans_eq (Real.exp_log hδ)
    linarith
  -- the fractional assignment
  set W : Finset (Sym2 V) → Sym2 V → ℝ := fun M =>
    Sym2.lift ⟨fun u v => (U M u / a u) * (U M v / a v), fun u v => mul_comm _ _⟩ with hW
  have hWmk : ∀ M u v, W M s(u, v) = (U M u / a u) * (U M v / a v) := fun _ _ _ => rfl
  have hW0 : ∀ M e, 0 ≤ W M e := by
    intro M e
    induction e using Sym2.ind with
    | h u v =>
      rw [hWmk]
      exact mul_nonneg (div_nonneg (hU0 _ _) (ha0 _).le) (div_nonneg (hU0 _ _) (ha0 _).le)
  set I : Sym2 V → Finset (Sym2 V) → ℝ := fun e T => if e ∈ T then 1 else 0 with hI
  have hI0 : ∀ e T, 0 ≤ I e T := fun e T => by simp only [hI]; split_ifs <;> norm_num
  have hIsq : ∀ e T, I e T * I e T = I e T := fun e T => by
    simp only [hI]; split_ifs <;> ring
  have hEI : ∀ e ∈ N, ex (fun _ => p) N (I e) = p := fun e he => ex_mem _ _ _ he
  set x : (Fin R → Finset (Sym2 V)) → Finset (Sym2 V) → Finset (Sym2 V) → Sym2 V → ℝ :=
    fun S Tn M e =>
      if e ∈ C then (if e ∈ M ∧ e ∈ sampleUnion MM S then 1 else 0)
      else if e ∈ N then γ / p * f e S * I e Tn * W M e else 0 with hx
  have hxC : ∀ S Tn M, ∀ e ∈ C, x S Tn M e = if e ∈ M ∧ e ∈ sampleUnion MM S then 1 else 0 :=
    fun S Tn M e he => if_pos he
  have hxN : ∀ S Tn M, ∀ e ∈ N, x S Tn M e = γ / p * f e S * I e Tn * W M e := by
    intro S Tn M e he
    have : e ∉ C := fun h => Finset.disjoint_left.mp hCN h he
    simp only [hx, if_neg this, if_pos he]
  have hx0 : ∀ S Tn M e, 0 ≤ x S Tn M e := by
    intro S Tn M e
    simp only [hx]
    split_ifs
    · norm_num
    · norm_num
    · exact mul_nonneg (mul_nonneg (mul_nonneg (div_nonneg hγ0.le hp.le) (hf0 _ _)) (hI0 _ _))
        (hW0 _ _)
    · exact le_refl 0
  set Z : (Fin R → Finset (Sym2 V)) → Finset (Sym2 V) → Finset (Sym2 V) → V → V → ℝ :=
    fun S Tn M v u => if s(v, u) ∈ N then f s(v, u) S * I s(v, u) Tn * (U M u / (p * a u)) else 0
    with hZ
  have key : ∀ S Tn Tc M, (∀ i, S i ⊆ E) → Tn ⊆ N → Tc ⊆ C → M ⊆ Tc → IsMatchingSet M →
      (∑ e ∈ C, x S Tn M e) + (∑ e ∈ N, x S Tn M e)
      ≤ (mu (sampleUnion MM S ∩ (Tc ∪ Tn)) : ℝ)
        + (1 / (4 * δ ^ 2)) * (∑ v, ((∑ u, Z S Tn M v u) - r v) ^ 2)
        + ∑ e ∈ N, x S Tn M e * x S Tn M e := by
    intro S Tn Tc M _ hTn hTc hM hMm
    have hxsupp : ∀ e, 0 < x S Tn M e → (e ∈ M ∧ e ∈ sampleUnion MM S) ∨
        (e ∈ N ∧ e ∈ sampleUnion MM S ∧ e ∈ Tn ∧ ∀ v ∈ e, v ∉ covered M) := by
      intro e he
      by_cases h1 : e ∈ C
      · rw [hxC S Tn M e h1] at he
        split_ifs at he with h
        · exact Or.inl h
        · exact absurd he (lt_irrefl 0)
      by_cases h2 : e ∈ N
      swap
      · simp only [hx, if_neg h1, if_neg h2] at he
        exact absurd he (lt_irrefl 0)
      rw [hxN S Tn M e h2] at he
      have hne := he.ne'
      simp only [mul_ne_zero_iff] at hne
      obtain ⟨⟨⟨_, hf'⟩, hI'⟩, hW'⟩ := hne
      refine Or.inr ⟨h2, ?_, ?_, ?_⟩
      · by_contra h
        apply hf'
        simp only [hf]
        rw [Finset.sum_eq_zero, mul_zero]
        intro i _
        have : e ∉ MM (S i) := fun hi => h (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩)
        simp [hB, this]
      · by_contra h
        exact hI' (by simp [hI, h])
      · intro v hv hc
        obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
        apply hW'
        rw [hWmk]
        have : U M v = 0 := by simp [hU, coverInd, hc]
        rw [this, zero_div, zero_mul]
    have hpw := pointwise E (sampleUnion MM S) Tn Tc M C N hCN hCE hNE hE hTn hTc hM hMm
      (x S Tn M) (hx0 S Tn M) hxsupp (hxC S Tn M)
      (fun v => ∑ e ∈ (C ∪ N).filter (fun e => v ∈ e), x S Tn M e) (fun _ => rfl)
    have hover : ∀ v, max ((∑ e ∈ (C ∪ N).filter (fun e => v ∈ e), x S Tn M e) - 1) 0
        ≤ (1 / (4 * δ ^ 2)) * ((∑ u, Z S Tn M v u) - r v) ^ 2 := by
      intro v
      have hrhs : 0 ≤ (1 / (4 * δ ^ 2)) * ((∑ u, Z S Tn M v u) - r v) ^ 2 :=
        mul_nonneg (by positivity) (sq_nonneg _)
      rw [Finset.filter_union, Finset.sum_union (Finset.disjoint_filter_filter hCN)]
      by_cases hc : v ∈ covered M
      · have hNz : ∑ e ∈ N.filter (fun e => v ∈ e), x S Tn M e = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
          obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp he2
          rw [hxN S Tn M _ he1, hWmk]
          have : U M v = 0 := by simp [hU, coverInd, hc]
          rw [this, zero_div, zero_mul, mul_zero]
        have hCle : ∑ e ∈ C.filter (fun e => v ∈ e), x S Tn M e ≤ 1 := by
          have h1 : ∑ e ∈ C.filter (fun e => v ∈ e), x S Tn M e
              ≤ ∑ e ∈ C.filter (fun e => v ∈ e), (if e ∈ M then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun e he => ?_
            rw [hxC S Tn M e (Finset.mem_filter.mp he).1]
            by_cases h : e ∈ M
            · rw [if_pos h]; split_ifs <;> norm_num
            · rw [if_neg h, if_neg fun h' => h h'.1]
          refine h1.trans ?_
          rw [← cover_sum M hMm C v]
          unfold coverInd
          split_ifs <;> norm_num
        rw [hNz, add_zero, max_eq_right (by linarith)]
        exact hrhs
      · have hCz : ∑ e ∈ C.filter (fun e => v ∈ e), x S Tn M e = 0 := by
          refine Finset.sum_eq_zero fun e he => ?_
          obtain ⟨he1, he2⟩ := Finset.mem_filter.mp he
          rw [hxC S Tn M _ he1, if_neg]
          intro h
          exact hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e, h.1, he2⟩)
        have hUv : U M v = 1 := by simp [hU, coverInd, hc]
        have hNs : ∑ e ∈ N.filter (fun e => v ∈ e), x S Tn M e
            = γ / a v * ∑ u, Z S Tn M v u := by
          rw [sum_at, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          simp only [hZ]
          split_ifs with h
          · rw [hxN S Tn M _ h, hWmk, hUv]
            have := (ha0 u).ne'
            have := (ha0 v).ne'
            have := hp.ne'
            field_simp
          · rw [mul_zero]
        rw [hCz, zero_add, hNs]
        set z := ∑ u, Z S Tn M v u
        set b := a v / γ - r v with hb
        have hbδ : δ ≤ b := by
          have h1 : δ + r v ≤ a v / γ := by
            rw [le_div_iff₀ hγ0]
            have := haδ v
            have := mul_le_of_le_one_right hδ.le hγ1
            nlinarith
          linarith
        have hb0 : 0 < b := lt_of_lt_of_le hδ hbδ
        have h42 := (lemma_4_2.{0}).1 b (z - r v) hb0
        have hav := ha0 v
        have e1 : γ / a v * z - 1 = γ / a v * (z - r v - b) := by
          rw [hb]
          field_simp
          ring
        have hga : 0 ≤ γ / a v := div_nonneg hγ0.le hav.le
        have e2 : max (γ / a v * z - 1) 0 = γ / a v * max (z - r v - b) 0 := by
          rw [e1, mul_max_of_nonneg _ _ hga, mul_zero]
        rw [e2]
        have h1 : γ / a v ≤ 1 / δ := by
          rw [div_le_div_iff₀ hav hδ, one_mul]
          exact (mul_le_of_le_one_left hδ.le hγ1).trans (haδ' v)
        have h2 : (z - r v) ^ 2 / (4 * b) ≤ (z - r v) ^ 2 / (4 * δ) :=
          div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
        refine le_trans (mul_le_mul h1 (h42.trans h2) (le_max_right _ _) (by positivity))
          (le_of_eq ?_)
        field_simp
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun v _ => hover v
    rw [← Finset.mul_sum] at hsum
    have hsq : ∑ e ∈ N, x S Tn M e ^ 2 = ∑ e ∈ N, x S Tn M e * x S Tn M e :=
      Finset.sum_congr rfl fun _ _ => sq _
    linarith
  -- expectations
  set Ex := Φ p C N R E π' with hEx
  have hmono := Φ_mono p C N R E π' hp.le hp1 hπ' _ _ key
  rw [Φ_add, Φ_add, Φ_add, Φ_const_mul, Φ_sum p C N R E π' hπ',
    Φ_sum p C N R E π' hπ', Φ_sum p C N R E π' hπ', Φ_sum p C N R E π' hπ'] at hmono
  have hmuE : Φ p C N R E π' (fun S Tn Tc _ => (mu (sampleUnion MM S ∩ (Tc ∪ Tn)) : ℝ))
      = es p E R (fun S => ex (fun _ => p) E (fun T => (mu (sampleUnion MM S ∩ T) : ℝ))) := by
    unfold Φ
    congr 1
    funext S
    have : ex (fun _ => p) E (fun T => (mu (sampleUnion MM S ∩ T) : ℝ))
        = ex (fun _ => p) N (fun Tn => ex (fun _ => p) C
          (fun Tc => (mu (sampleUnion MM S ∩ (Tc ∪ Tn)) : ℝ))) := by
      rw [← hCuN, Finset.union_comm, ex_union _ _ _ hCN.symm]
      simp only [Finset.union_comm]
    rw [this]
    refine ex_congr _ _ fun Tn _ => ?_
    rw [J_eq]
    refine ex_congr _ _ fun Tc hTc => ?_
    rw [← Finset.sum_mul, (hπ' Tc hTc).2.1, one_mul]
  rw [hmuE] at hmono
  -- (1) crucial edges
  have t1 : (1 - δ) * (γ * QC) ≤ ∑ e ∈ C, Φ p C N R E π' (fun S Tn _ M => x S Tn M e) := by
    have hJsize : ∑ e ∈ C, jointExpect (fun _ => p) C π' (fun _ M => if e ∈ M then (1 : ℝ) else 0)
        = γ * QC := by
      rw [← J_sum _ _ _ hπ']
      have hcard : ∀ Tc M : Finset (Sym2 V), Tc ⊆ C → M ⊆ Tc → IsMatchingSet M →
          (∑ e ∈ C, if e ∈ M then (1 : ℝ) else 0) = (1 / 2) * ∑ v, coverInd M v := by
        intro Tc M hTc hM hMm
        have hMC : M ∩ C = M := Finset.inter_eq_left.mpr (hM.trans hTc)
        have : ∀ v, coverInd M v = ∑ e ∈ C.filter (fun e => v ∈ e), if e ∈ M then (1 : ℝ) else 0 := by
          intro v
          rw [← cover_sum M hMm C v, hMC]
        simp only [this]
        rw [sum_vertex C (fun e he => hE e (hCE he))]
        ring
      have e1 : jointExpect (fun _ => p) C π' (fun _ M => ∑ e ∈ C, if e ∈ M then (1 : ℝ) else 0)
          = jointExpect (fun _ => p) C π' (fun _ M => (1 / 2) * ∑ v, coverInd M v) :=
        le_antisymm
          (J_mono _ _ _ hp.le hp1 hπ' _ _ fun Tc M h1 h2 h3 => (hcard Tc M h1 h2 h3).le)
          (J_mono _ _ _ hp.le hp1 hπ' _ _ fun Tc M h1 h2 h3 => (hcard Tc M h1 h2 h3).ge)
      rw [e1, J_const_mul, J_sum _ _ _ hπ']
      have : ∀ v, jointExpect (fun _ => p) C π' (fun _ M => coverInd M v) = γ * qC v := by
        intro v
        have := hmarg v
        rw [hmargπ] at this
        exact this
      simp only [this]
      rw [← Finset.mul_sum, hqC, sum_vertex C (fun e he => hE e (hCE he))]
      ring
    rw [← hJsize, Finset.mul_sum]
    refine Finset.sum_le_sum fun e he => ?_
    have e1 : (fun S (Tn _Tc M : Finset (Sym2 V)) => x S Tn M e)
        = fun S _ _ M => (if e ∈ sampleUnion MM S then (1 : ℝ) else 0) * 1
            * (if e ∈ M then (1 : ℝ) else 0) := by
      funext S Tn _ M
      rw [hxC S Tn M e he]
      by_cases h1 : e ∈ M <;> by_cases h2 : e ∈ sampleUnion MM S <;> simp [h1, h2]
    rw [e1, Φ_prod p C N R E π' (fun S => if e ∈ sampleUnion MM S then (1 : ℝ) else 0)
      (fun _ => 1) (fun _ M => if e ∈ M then (1 : ℝ) else 0), ex_const, mul_one]
    refine mul_le_mul_of_nonneg_right (hH e he) ?_
    have := J_mono p C π' hp.le hp1 hπ' (fun _ _ => 0) (fun _ M => if e ∈ M then (1 : ℝ) else 0)
      (fun _ M _ _ _ => by split_ifs <;> norm_num)
    rwa [J_one _ _ _ hπ'] at this
  -- noncrucial edges
  set cE : Sym2 V → ℝ := Sym2.lift ⟨cv, fun u v => by
    simp only [hcv, covCover]
    rw [mul_comm (marg _ _ _ u)]
    simp only [mul_comm (coverInd _ u)]⟩ with hcE
  have hcEmk : ∀ u v, cE s(u, v) = cv u v := fun _ _ => rfl
  have hcEsum : ∑ e ∈ N, cE e ≤ Γ :=
    sum_edges_le N cv hcv0 cE fun u v _ => (hcEmk u v).le
  -- (2)
  have t2 : γ * QN - τ / δ ^ 2 * Γ ≤ ∑ e ∈ N, Φ p C N R E π' (fun S Tn _ M => x S Tn M e) := by
    have h1 : ∀ e ∈ N, γ * q e - τ / δ ^ 2 * cE e
        ≤ Φ p C N R E π' (fun S Tn _ M => x S Tn M e) := by
      intro e he
      have e1 : (fun S (Tn _Tc M : Finset (Sym2 V)) => x S Tn M e)
          = fun S Tn _ M => (γ / p * f e S) * I e Tn * W M e := by
        funext S Tn _ M
        rw [hxN S Tn M e he]
      rw [e1, Φ_prod p C N R E π' (fun S => γ / p * f e S) (I e) (fun _ M => W M e),
        es_const_mul, hEf, hEI e he]
      have hqe := hNτ e he
      have hqe0 := hq0 e
      induction e using Sym2.ind with
      | h u v =>
        have e2 : jointExpect (fun _ => p) C π' (fun _ M => W M s(u, v))
            = (a u * a v + covCover (fun _ => p) C π' u v) / (a u * a v) := by
          have : (fun (_ : Finset (Sym2 V)) (M : Finset (Sym2 V)) => W M s(u, v))
              = fun _ M => (1 / (a u * a v)) * (U M u * U M v) := by
            funext _ M
            rw [hWmk]
            ring
          rw [this, J_const_mul, hJ2]
          ring
        rw [e2, hcEmk]
        have hau := ha0 u
        have hav := ha0 v
        set c := covCover (fun _ => p) C π' u v with hc
        have e3 : γ / p * q s(u, v) * p * ((a u * a v + c) / (a u * a v))
            = γ * q s(u, v) + γ * q s(u, v) * c / (a u * a v) := by
          have := hp.ne'
          have := hau.ne'
          have := hav.ne'
          field_simp
        rw [e3]
        have h2 : -(τ / δ ^ 2 * cv u v) ≤ γ * q s(u, v) * c / (a u * a v) := by
          have h3 : |γ * q s(u, v) * c / (a u * a v)| ≤ τ / δ ^ 2 * cv u v := by
            rw [abs_div, abs_mul, abs_of_nonneg (mul_nonneg hγ0.le hqe0),
              abs_of_pos (mul_pos hau hav), div_mul_eq_mul_div]
            have h4 : γ * q s(u, v) ≤ τ := (mul_le_of_le_one_left hqe0 hγ1).trans hqe.le
            have h5 : δ ^ 2 ≤ a u * a v := by
              rw [sq]
              exact mul_le_mul (haδ' u) (haδ' v) hδ.le hau.le
            exact div_le_div₀ (mul_nonneg hτ0.le (hcv0 u v))
              (mul_le_mul_of_nonneg_right h4 (abs_nonneg c)) (by positivity) h5
          exact (abs_le.mp h3).1
        linarith
    have := Finset.sum_le_sum h1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hQN] at this
    have h2 := mul_le_mul_of_nonneg_left hcEsum (by positivity : (0 : ℝ) ≤ τ / δ ^ 2)
    linarith
  -- (4)
  have t4 : ∑ e ∈ N, Φ p C N R E π' (fun S Tn _ M => x S Tn M e * x S Tn M e)
      ≤ 2 * τ / (p * δ ^ 2) * QN + 2 * τ ^ 2 / (p * δ ^ 4) * Γ := by
    have h1 : ∀ e ∈ N, Φ p C N R E π' (fun S Tn _ M => x S Tn M e * x S Tn M e)
        ≤ 2 * τ / (p * δ ^ 2) * q e + 2 * τ ^ 2 / (p * δ ^ 4) * cE e := by
      intro e he
      have e1 : (fun S (Tn _Tc M : Finset (Sym2 V)) => x S Tn M e * x S Tn M e)
          = fun S Tn _ M => ((γ / p) ^ 2 * (f e S * f e S)) * I e Tn * (W M e * W M e) := by
        funext S Tn _ M
        rw [hxN S Tn M e he]
        calc (γ / p * f e S * I e Tn * W M e) * (γ / p * f e S * I e Tn * W M e)
            = (γ / p) ^ 2 * (f e S * f e S) * (I e Tn * I e Tn) * (W M e * W M e) := by ring
          _ = _ := by rw [hIsq]
      rw [e1, Φ_prod p C N R E π' (fun S => (γ / p) ^ 2 * (f e S * f e S)) (I e)
        (fun _ M => W M e * W M e), es_const_mul, hEI e he]
      have hqe := hNτ e he
      have hqe0 := hq0 e
      have hff := hEfsq e he
      have hff0 : 0 ≤ es p E R (fun S => f e S * f e S) := by
        have := es_mono p E R hp.le hp1 (f := fun _ => 0) (g := fun S => f e S * f e S)
          (fun S _ => mul_self_nonneg _)
        rwa [es_const] at this
      have hJ0 : 0 ≤ jointExpect (fun _ => p) C π' (fun _ M => W M e * W M e) := by
        have := J_mono p C π' hp.le hp1 hπ' (fun _ _ => 0) (fun _ M => W M e * W M e)
          (fun _ M _ _ _ => mul_self_nonneg _)
        rwa [J_one _ _ _ hπ'] at this
      induction e using Sym2.ind with
      | h u v =>
        have hau := ha0 u
        have hav := ha0 v
        have e2 : jointExpect (fun _ => p) C π' (fun _ M => W M s(u, v) * W M s(u, v))
            = jointExpect (fun _ => p) C π' (fun _ M => U M u * U M v)
              / ((a u * a v) * (a u * a v)) := by
          have : (fun (_ : Finset (Sym2 V)) (M : Finset (Sym2 V)) => W M s(u, v) * W M s(u, v))
              = fun _ M => (1 / ((a u * a v) * (a u * a v))) * (U M u * U M v) := by
            funext _ M
            rw [hWmk]
            calc (U M u / a u * (U M v / a v)) * (U M u / a u * (U M v / a v))
                = (1 / ((a u * a v) * (a u * a v))) * ((U M u * U M u) * (U M v * U M v)) := by
                  ring
              _ = _ := by rw [hUsq, hUsq]
          rw [this, J_const_mul]
          ring
        rw [hcEmk]
        have hJle : jointExpect (fun _ => p) C π' (fun _ M => W M s(u, v) * W M s(u, v))
            ≤ (a u * a v + cv u v) / ((a u * a v) * (a u * a v)) := by
          rw [e2]
          exact div_le_div_of_nonneg_right (hJ2le u v) (by positivity)
        have h2 : (γ / p) ^ 2 * es p E R (fun S => f s(u, v) S * f s(u, v) S) * p
            ≤ 2 * τ * q s(u, v) / p := by
          have h3 : (γ / p) ^ 2 * p ≤ 1 / p := by
            have h4 : γ ^ 2 ≤ 1 := pow_le_one₀ hγ0.le hγ1
            have : (γ / p) ^ 2 * p = γ ^ 2 / p := by
              have := hp.ne'
              field_simp
            rw [this]
            exact div_le_div_of_nonneg_right h4 hp.le
          have h5 := mul_le_mul h3 hff hff0 (by positivity)
          calc _ = (γ / p) ^ 2 * p * es p E R (fun S => f s(u, v) S * f s(u, v) S) := by ring
            _ ≤ 1 / p * (2 * τ * q s(u, v)) := h5
            _ = _ := by ring
        refine le_trans (mul_le_mul h2 hJle hJ0 (div_nonneg (mul_nonneg
          (mul_nonneg (by norm_num) hτ0.le) hqe0) hp.le)) ?_
        have h6 : δ ^ 2 ≤ a u * a v := by
          rw [sq]
          exact mul_le_mul (haδ' u) (haδ' v) hδ.le hau.le
        have haa : 0 < a u * a v := mul_pos hau hav
        have e3 : 2 * τ * q s(u, v) / p * ((a u * a v + cv u v) / ((a u * a v) * (a u * a v)))
            = 2 * τ * q s(u, v) / (p * (a u * a v))
              + 2 * τ * q s(u, v) * cv u v / (p * ((a u * a v) * (a u * a v))) := by
          have := hp.ne'
          have := hau.ne'
          have := hav.ne'
          field_simp
        rw [e3]
        refine add_le_add ?_ ?_
        · rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (by norm_num) hτ0.le) hqe0)
            (by positivity) (mul_le_mul_of_nonneg_left h6 hp.le)
        · rw [div_mul_eq_mul_div]
          have h7 : 2 * τ * q s(u, v) * cv u v ≤ 2 * τ ^ 2 * cv u v := by
            have h9 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hqe.le (by positivity : (0 : ℝ) ≤ 2 * τ)) (hcv0 u v)
            have h10 : 2 * τ * τ * cv u v = 2 * τ ^ 2 * cv u v := by ring
            exact h9.trans_eq h10
          have h8 : p * δ ^ 4 ≤ p * ((a u * a v) * (a u * a v)) := by
            refine mul_le_mul_of_nonneg_left ?_ hp.le
            have : δ ^ 4 = δ ^ 2 * δ ^ 2 := by ring
            rw [this]
            exact mul_le_mul h6 h6 (sq_nonneg _) haa.le
          exact div_le_div₀ (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hcv0 u v)) h7
            (by positivity) h8
    have := Finset.sum_le_sum h1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← hQN] at this
    have h2 := mul_le_mul_of_nonneg_left hcEsum
      (by positivity : (0 : ℝ) ≤ 2 * τ ^ 2 / (p * δ ^ 4))
    linarith
  -- (3) the variances
  have t3v : ∀ v, Φ p C N R E π' (fun S Tn _ M => ((∑ u, Z S Tn M v u) - r v) ^ 2)
      ≤ (∑ u, 2 * τ / p * (n v u / a u))
        + ∑ u, ∑ w, n v u * n v w * cv u w / (a u * a w) := by
    intro v
    have hZ1 : ∀ u, Φ p C N R E π' (fun S Tn _ M => Z S Tn M v u) = n v u := by
      intro u
      simp only [hZ, hn]
      split_ifs with h
      swap
      · exact Φ_one p C N R E π' hπ' 0
      rw [Φ_prod p C N R E π' (f s(v, u)) (I s(v, u)) (fun _ M => U M u / (p * a u)),
        hEf, hEI _ h]
      have : (fun (_ : Finset (Sym2 V)) (M : Finset (Sym2 V)) => U M u / (p * a u))
          = fun _ M => (1 / (p * a u)) * U M u := by
        funext _ M; ring
      rw [this, J_const_mul, hJ1]
      have := hp.ne'
      have := (ha0 u).ne'
      field_simp
    have hZ2 : ∀ u w, Φ p C N R E π' (fun S Tn _ M => Z S Tn M v u * Z S Tn M v w)
        ≤ n v u * n v w + n v u * n v w * cv u w / (a u * a w)
          + (if u = w then 2 * τ / p * (n v u / a u) else 0) := by
      intro u w
      have hau := ha0 u
      have haw := ha0 w
      have hnn : 0 ≤ n v u * n v w := mul_nonneg (hn0 _ _) (hn0 _ _)
      have hA : 0 ≤ n v u * n v w * cv u w / (a u * a w) :=
        div_nonneg (mul_nonneg hnn (hcv0 _ _)) (mul_pos hau haw).le
      have hBB : 0 ≤ (if u = w then 2 * τ / p * (n v u / a u) else 0) := by
        split_ifs
        · exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hτ0.le) hp.le)
            (div_nonneg (hn0 _ _) hau.le)
        · exact le_refl 0
      by_cases h : s(v, u) ∈ N ∧ s(v, w) ∈ N
      swap
      · have e0 : (fun S (Tn _Tc M : Finset (Sym2 V)) => Z S Tn M v u * Z S Tn M v w)
            = fun _ _ _ _ => 0 := by
          funext S Tn _ M
          simp only [hZ]
          rcases not_and_or.mp h with h | h <;> simp [h]
        rw [e0, Φ_one p C N R E π' hπ']
        linarith
      obtain ⟨h1, h2⟩ := h
      have hnu : n v u = q s(v, u) := if_pos h1
      have hnw : n v w = q s(v, w) := if_pos h2
      have e1 : (fun S (Tn _Tc M : Finset (Sym2 V)) => Z S Tn M v u * Z S Tn M v w)
          = fun S Tn _ M => (f s(v, u) S * f s(v, w) S) * (I s(v, u) Tn * I s(v, w) Tn)
            * (U M u * U M w / ((p * a u) * (p * a w))) := by
        funext S Tn _ M
        simp only [hZ, if_pos h1, if_pos h2]
        ring
      rw [e1, Φ_prod p C N R E π' (fun S => f s(v, u) S * f s(v, w) S)
        (fun Tn => I s(v, u) Tn * I s(v, w) Tn)
        (fun _ M => U M u * U M w / ((p * a u) * (p * a w)))]
      have e2 : jointExpect (fun _ => p) C π' (fun _ M => U M u * U M w / ((p * a u) * (p * a w)))
          = jointExpect (fun _ => p) C π' (fun _ M => U M u * U M w)
            / ((p * a u) * (p * a w)) := by
        have : (fun (_ : Finset (Sym2 V)) (M : Finset (Sym2 V)) =>
              U M u * U M w / ((p * a u) * (p * a w)))
            = fun _ M => (1 / ((p * a u) * (p * a w))) * (U M u * U M w) := by
          funext _ M; ring
        rw [this, J_const_mul]
        ring
      rw [e2]
      by_cases huw : u = w
      · subst huw
        have e3 : (fun Tn : Finset (Sym2 V) => I s(v, u) Tn * I s(v, u) Tn) = I s(v, u) :=
          funext fun Tn => hIsq _ _
        have e4 : (fun (_ : Finset (Sym2 V)) (M : Finset (Sym2 V)) => U M u * U M u)
            = fun _ M => U M u := by
          funext _ M; exact hUsq _ _
        rw [e3, e4, hEI _ h1, hJ1, if_pos rfl]
        have hff := hEfsq _ h1
        have h5 : es p E R (fun S => f s(v, u) S * f s(v, u) S) * p * (a u / ((p * a u) * (p * a u)))
            = es p E R (fun S => f s(v, u) S * f s(v, u) S) / (p * a u) := by
          have := hp.ne'
          have := hau.ne'
          field_simp
        rw [h5]
        have h6 : es p E R (fun S => f s(v, u) S * f s(v, u) S) / (p * a u)
            ≤ 2 * τ / p * (n v u / a u) := by
          have e5 : 2 * τ / p * (n v u / a u) = 2 * τ * q s(v, u) / (p * a u) := by
            rw [hnu]; ring
          rw [e5]
          exact div_le_div_of_nonneg_right hff (mul_pos hp hau).le
        linarith
      · have hne : s(v, u) ≠ s(v, w) := fun e => huw (Sym2.congr_right.mp e)
        have hff := hEfne _ _ hne ⟨v, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
        have hII : ex (fun _ => p) N (fun Tn => I s(v, u) Tn * I s(v, w) Tn) = p * p := by
          rw [ex_mul (fun _ => p) N {s(v, u)} {s(v, w)} (by simpa using h1) (by simpa using h2)
            (Finset.disjoint_singleton.mpr hne)
            (I s(v, u)) (I s(v, w)) (fun T => by simp [hI]) (fun T => by simp [hI]),
            hEI _ h1, hEI _ h2]
        rw [hII, if_neg huw, add_zero]
        have hJ0 : 0 ≤ jointExpect (fun _ => p) C π' (fun _ M => U M u * U M w) := by
          have := J_mono p C π' hp.le hp1 hπ' (fun _ _ => 0) (fun _ M => U M u * U M w)
            (fun _ M _ _ _ => mul_nonneg (hU0 _ _) (hU0 _ _))
          rwa [J_one _ _ _ hπ'] at this
        have h5 : es p E R (fun S => f s(v, u) S * f s(v, w) S) * (p * p)
              * (jointExpect (fun _ => p) C π' (fun _ M => U M u * U M w)
                / ((p * a u) * (p * a w)))
            = es p E R (fun S => f s(v, u) S * f s(v, w) S)
              * jointExpect (fun _ => p) C π' (fun _ M => U M u * U M w) / (a u * a w) := by
          have := hp.ne'
          have := hau.ne'
          have := haw.ne'
          field_simp
        rw [h5]
        have h6 : es p E R (fun S => f s(v, u) S * f s(v, w) S)
              * jointExpect (fun _ => p) C π' (fun _ M => U M u * U M w)
            ≤ (n v u * n v w) * (a u * a w + cv u w) := by
          rw [hnu, hnw]
          exact mul_le_mul hff (hJ2le u w) hJ0 (mul_nonneg (hq0 _) (hq0 _))
        refine (div_le_div_of_nonneg_right h6 (mul_pos hau haw).le).trans (le_of_eq ?_)
        have := hau.ne'
        have := haw.ne'
        field_simp
    have e1 : (fun S (Tn _Tc M : Finset (Sym2 V)) => ((∑ u, Z S Tn M v u) - r v) ^ 2)
        = fun S Tn _ M => (∑ u, ∑ w, Z S Tn M v u * Z S Tn M v w)
            + ((-2 * r v) * (∑ u, Z S Tn M v u) + r v ^ 2) := by
      funext S Tn _ M
      rw [← Finset.sum_mul_sum]
      ring
    rw [e1, Φ_add, Φ_add, Φ_const_mul, Φ_one p C N R E π' hπ', Φ_sum p C N R E π' hπ',
      Φ_sum p C N R E π' hπ']
    simp only [Φ_sum p C N R E π' hπ', hZ1]
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun u _ =>
      Finset.sum_le_sum (s := Finset.univ) fun w _ => hZ2 u w
    simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true] at hsum
    rw [← Finset.sum_mul_sum] at hsum
    have : ∑ u, n v u = r v := rfl
    rw [this] at hsum ⊢
    nlinarith
  have t3 : ∑ v, Φ p C N R E π' (fun S Tn _ M => ((∑ u, Z S Tn M v u) - r v) ^ 2)
      ≤ 4 * τ / p * Q + 2 * τ / δ * Γ := by
    refine (Finset.sum_le_sum fun v _ => t3v v).trans ?_
    rw [Finset.sum_add_distrib]
    refine add_le_add ?_ ?_
    · have h1 : ∑ v, ∑ u, 2 * τ / p * (n v u / a u) = 2 * τ / p * ∑ u, r u / a u := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [← Finset.mul_sum, ← Finset.sum_div]
        congr 2
        exact Finset.sum_congr rfl fun v _ => hnsymm v u
      rw [h1]
      have h2 : ∑ u, r u / a u ≤ 2 * Q := by
        refine (Finset.sum_le_sum fun u _ => hra u).trans (le_of_eq ?_)
        rw [sum_vertex E hE, hQsum]
      have h3 := mul_le_mul_of_nonneg_left h2
        (div_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hτ0.le) hp.le)
      refine h3.trans (le_of_eq ?_)
      ring
    · have h1 : ∑ v, ∑ u, ∑ w, n v u * n v w * cv u w / (a u * a w)
          = ∑ u, ∑ w, (cv u w / (a u * a w)) * ∑ v, n v u * n v w := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun v _ => by ring
      rw [h1, hΓ, Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun w _ => ?_
      have hau := ha0 u
      have haw := ha0 w
      have h2 : ∑ v, n v u * n v w ≤ τ * r w := by
        simp only [hr]
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun v _ => ?_
        rw [hnsymm w v]
        exact mul_le_mul_of_nonneg_right (hnτ v u) (hn0 v w)
      have h3 : r w / a w ≤ 2 := by
        rw [div_le_iff₀ haw]
        have := haδ w
        have := mul_le_mul_of_nonneg_right hγ2 (hr0 w)
        linarith
      have h4 : 1 / a u ≤ 1 / δ := one_div_le_one_div_of_le hδ (haδ' u)
      have h5 := mul_le_mul_of_nonneg_left h2
        (div_nonneg (hcv0 u w) (mul_pos hau haw).le)
      refine h5.trans ?_
      have e1 : cv u w / (a u * a w) * (τ * r w)
          = cv u w * τ * ((1 / a u) * (r w / a w)) := by ring
      have e2 : 2 * τ / δ * cv u w = cv u w * τ * ((1 / δ) * 2) := by ring
      rw [e1, e2]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hcv0 u w) hτ0.le)
      exact mul_le_mul h4 h3 (div_nonneg (hr0 w) haw.le) (by positivity)
  -- conclusion
  have t3' := mul_le_mul_of_nonneg_left t3 (by positivity : (0 : ℝ) ≤ 1 / (4 * δ ^ 2))
  have f3 : (1 / (4 * δ ^ 2)) * (4 * τ / p * Q + 2 * τ / δ * Γ)
      = δ ^ 2 * Q + p * δ / 2 * Γ := by
    rw [hτ]
    have := hp.ne'
    have := hδ.ne'
    field_simp
    ring
  have f2 : τ / δ ^ 2 = p * δ ^ 2 := by
    rw [hτ]
    have := hδ.ne'
    field_simp
  have f4 : 2 * τ / (p * δ ^ 2) = 2 * δ ^ 2 := by
    rw [hτ]
    have := hp.ne'
    have := hδ.ne'
    field_simp
  have f5 : 2 * τ ^ 2 / (p * δ ^ 4) = 2 * p * δ ^ 4 := by
    rw [hτ]
    have := hp.ne'
    have := hδ.ne'
    field_simp
  rw [f3] at t3'
  rw [f2] at t2
  rw [f4, f5] at t4
  have hQ0 : 0 ≤ Q := by rw [hQCN]; linarith
  have hall : (1 - δ) * (γ * QC) + (γ * QN - p * δ ^ 2 * Γ)
      ≤ es p E R (fun S => ex (fun _ => p) E (fun T => (mu (sampleUnion MM S ∩ T) : ℝ)))
        + (δ ^ 2 * Q + p * δ / 2 * Γ) + (2 * δ ^ 2 * QN + 2 * p * δ ^ 4 * Γ) := by
    linarith
  have hδ2 : δ ^ 2 ≤ δ / 5 := by nlinarith
  have hδ4 : δ ^ 4 ≤ δ / 125 := by
    have : δ ^ 3 ≤ 1 / 125 := by
      have := pow_le_pow_left₀ hδ.le hδ5 3
      norm_num at this ⊢
      linarith
    have := mul_le_mul_of_nonneg_left this hδ.le
    nlinarith
  have hΓp : (p * δ ^ 2 + p * δ / 2 + 2 * p * δ ^ 4) * Γ ≤ δ * (C0 * Q) := by
    have h1 : p * δ ^ 2 + p * δ / 2 + 2 * p * δ ^ 4 ≤ δ := by
      have : p * δ ^ 2 + p * δ / 2 + 2 * p * δ ^ 4 = p * (δ ^ 2 + δ / 2 + 2 * δ ^ 4) := by ring
      rw [this]
      have h2 : δ ^ 2 + δ / 2 + 2 * δ ^ 4 ≤ δ := by linarith
      exact (mul_le_of_le_one_left (by positivity) hp1).trans h2
    exact mul_le_mul h1 hΓQ hΓ0 hδ.le
  have hQNQ : QN ≤ Q := by rw [hQCN]; linarith
  have h6 : δ ^ 2 * QN ≤ δ / 5 * Q := mul_le_mul hδ2 hQNQ hQN0 (by positivity)
  have h7 : δ ^ 2 * Q ≤ δ / 5 * Q := mul_le_mul_of_nonneg_right hδ2 hQ0
  have h8 : (1 - 2 * δ) * Q ≤ (1 - δ) * (γ * QC) + γ * QN := by
    rw [hQCN, hγ]
    have h9 : 0 ≤ δ ^ 2 * QC := mul_nonneg (sq_nonneg _) hQC0
    have h10 : 0 ≤ δ * QN := mul_nonneg hδ.le hQN0
    nlinarith
  have h11 : 0 ≤ δ * Q := mul_nonneg hδ.le hQ0
  nlinarith

end Dev.Thm1

open Dev.Thm1 Dev.Supp in
theorem chk_theorem_1 : ∃ C : ℝ, 0 < C ∧
    ∀ (V : Type u) [Fintype V] (G : SimpleGraph V) (p ε : ℝ), 0 < p → p ≤ 1 → 0 < ε → ε < 1 →
    ∀ MM : Finset (Sym2 V) → Finset (Sym2 V), IsMaxMatchingRule G.edgeFinset MM →
    ∀ R : ℕ, C * (1 + Real.log (1 / ε)) / (p * ε ^ 4) ≤ R →
      (∀ S : Fin R → Finset (Sym2 V), (∀ i, S i ⊆ G.edgeFinset) →
        sampleUnion MM S ⊆ G.edgeFinset ∧ ∀ v, degIn (sampleUnion MM S) v ≤ R) ∧
      (1 - ε) * expect (fun _ => p) G.edgeFinset (fun T => (mu T : ℝ)) ≤
        sampleExpect (fun _ => p) G.edgeFinset R
          (fun S => expect (fun _ => p) G.edgeFinset (fun T => (mu (sampleUnion MM S ∩ T) : ℝ))) ∧
      ∃ H ⊆ G.edgeFinset, (∀ v, degIn H v ≤ R) ∧
        (1 - ε) * expect (fun _ => p) G.edgeFinset (fun T => (mu T : ℝ)) ≤
          expect (fun _ => p) G.edgeFinset (fun T => (mu (H ∩ T) : ℝ)) := by
  obtain ⟨C0, hC0, h31⟩ := lemma_3_1.{u}
  set K : ℝ := C0 + 5 with hK
  have hK0 : 0 < K := by rw [hK]; linarith
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg (by rw [hK]; linarith)
  refine ⟨K ^ 4 * (1 + Real.log K), by positivity, ?_⟩
  intro V _ G p ε hp hp1 hε hε1 MM hMM R hR
  set E := G.edgeFinset with hGE
  have ha : ∀ S : Fin R → Finset (Sym2 V), (∀ i, S i ⊆ E) →
      sampleUnion MM S ⊆ E ∧ ∀ v, degIn (sampleUnion MM S) v ≤ R := by
    intro S hS
    refine ⟨?_, fun v => ?_⟩
    · unfold sampleUnion
      exact Finset.biUnion_subset.mpr fun i _ => (hMM (S i) (hS i)).1.trans (hS i)
    · unfold degIn sampleUnion
      rw [Finset.filter_biUnion]
      refine le_trans (Finset.card_biUnion_le_card_mul _ _ 1 fun i _ => ?_) (by simp)
      rw [Finset.card_le_one]
      intro x hx y hy
      rw [Finset.mem_filter] at hx hy
      exact (hMM (S i) (hS i)).2.1.2 x hx.1 y hy.1 v hx.2 hy.2
  have hlogε : 0 ≤ Real.log (1 / ε) := Real.log_nonneg (by
    rw [le_div_iff₀ hε]; linarith)
  set δ : ℝ := ε / K with hδ
  have hδ0 : 0 < δ := div_pos hε hK0
  have hδ5 : δ ≤ 1 / 5 := by
    rw [hδ, div_le_iff₀ hK0, hK]
    linarith
  have hRτ : (1 + Real.log K) * (1 + Real.log (1 / ε)) ≤ (R : ℝ) * (p * δ ^ 4) := by
    rw [div_le_iff₀ (by positivity)] at hR
    have e : (R : ℝ) * (p * δ ^ 4) = (R : ℝ) * (p * ε ^ 4) / K ^ 4 := by
      rw [hδ, div_pow]; ring
    rw [e, le_div_iff₀ (by positivity)]
    linarith
  have hR1 : 1 ≤ (R : ℝ) * (p * δ ^ 4) := by
    refine le_trans ?_ hRτ
    have := mul_nonneg hlogK hlogε
    nlinarith
  have hR2 : Real.log (1 / δ) ≤ (R : ℝ) * (p * δ ^ 4) := by
    refine le_trans ?_ hRτ
    have e : Real.log (1 / δ) = Real.log K + Real.log (1 / ε) := by
      rw [hδ, one_div_div, Real.log_div hK0.ne' hε.ne', one_div, Real.log_inv]
      ring
    rw [e]
    have := mul_nonneg hlogK hlogε
    nlinarith
  have hR0 : 0 < R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · rw [h, Nat.cast_zero, zero_mul] at hR1
      linarith
    · exact h
  have hmain := main_bound G p δ C0 hp hp1 hδ0 hδ5 hC0 (fun G' q' => h31 V G' q') E hGE.symm MM hMM
    R hR0 hR1 hR2
  have hQ0 : 0 ≤ ex (fun _ => p) E (fun T => (mu T : ℝ)) :=
    ex_nonneg' p hp.le hp1 E _ fun T _ => Nat.cast_nonneg _
  have hb : (1 - ε) * expect (fun _ => p) E (fun T => (mu T : ℝ)) ≤
      es p E R (fun S => expect (fun _ => p) E (fun T => (mu (sampleUnion MM S ∩ T) : ℝ))) := by
    simp only [expect_eq_ex]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hQ0) hmain
    have : (C0 + 3) * δ ≤ ε := by
      have h1 : (C0 + 3) * δ ≤ K * δ := mul_le_mul_of_nonneg_right (by rw [hK]; linarith) hδ0.le
      have h2 : K * δ = ε := by rw [hδ]; field_simp
      linarith
    linarith
  refine ⟨ha, hb, ?_⟩
  obtain ⟨S, hS, hSc⟩ := es_exists p E R hp.le hp1 _ _ hb
  exact ⟨sampleUnion MM S, (ha S hS).1, (ha S hS).2, hSc⟩

end StochMatchPoly
end

theorem solution : type_of% @StochMatchPoly.chk_theorem_1 := @StochMatchPoly.chk_theorem_1
