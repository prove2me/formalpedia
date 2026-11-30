-- Prove2me | solution 1 for RGGThreshold.rb_er_secmom
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:47:47.434851+00:00
-- url     : https://prove2.me/submissions/9ba85e62-4c9f-4191-a621-299fb7e71f61

import Mathlib
import Definitions.hex_1e.hex_e6.Def_RGGThreshold_routeB
import Definitions.hex_c1.hex_dc.Def_RGGDetect_erLaw
import Definitions.hex_97.hex_35.Def_IsingLTL_BeliefProp_TVDist

open MeasureTheory
open scoped Classical

lemma RBA_erWeight_sum (n : ℕ) (p : ℝ) :
    ∑ H : SimpleGraph (Fin n), RGGDetect.erWeight p H = 1 := by
  set s := RGGDetect.edgeSlots n
  have key : ∀ H : SimpleGraph (Fin n), RGGDetect.erWeight p H =
      (∏ e ∈ H.edgeFinset, p) * ∏ e ∈ s \ H.edgeFinset, (1 - p) := by
    intro H
    unfold RGGDetect.erWeight
    rw [Finset.prod_ite]
    congr 2
    · ext e
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, s, RGGDetect.edgeSlots,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨_, h⟩; exact h
      · intro h; exact ⟨H.not_isDiag_of_mem_edgeSet h, h⟩
    · ext e
      simp [s, RGGDetect.edgeSlots]
  have hprod : ∏ e ∈ s, (p + (1 - p)) = 1 := by simp
  rw [Finset.prod_add] at hprod
  rw [← hprod]
  simp_rw [key]
  refine Finset.sum_nbij' (fun H => H.edgeFinset) (fun t => SimpleGraph.fromEdgeSet (t : Set _))
    ?_ ?_ ?_ ?_ ?_
  · intro H _
    simp only [Finset.mem_coe, Finset.mem_powerset]
    intro e he
    simp only [s, RGGDetect.edgeSlots, Finset.mem_filter, Finset.mem_univ, true_and]
    exact H.not_isDiag_of_mem_edgeSet (by simpa using he)
  · intro t _; simp
  · intro H _
    simp
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_powerset] at ht
    ext e
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_fromEdgeSet, Set.mem_sdiff,
      Finset.mem_coe, Set.mem_setOf_eq]
    constructor
    · exact fun h => h.1
    · intro h
      refine ⟨h, ?_⟩
      have := ht h
      simpa [s, RGGDetect.edgeSlots] using this
  · intro H _; rfl

namespace RBA_sm
open RGGDetect

noncomputable def cc {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) : ℝ :=
  (if e ∈ H.edgeSet then (1 : ℝ) else 0) - p

noncomputable def flip {n : ℕ} (e0 : Sym2 (Fin n)) (H : SimpleGraph (Fin n)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromEdgeSet (symmDiff H.edgeSet {e0})

lemma edgeSet_flip {n : ℕ} (e0 : Sym2 (Fin n)) (he0 : ¬ e0.IsDiag) (H : SimpleGraph (Fin n)) :
    (flip e0 H).edgeSet = symmDiff H.edgeSet {e0} := by
  unfold flip
  rw [SimpleGraph.edgeSet_fromEdgeSet]
  ext e
  simp only [Set.mem_sdiff, Set.mem_symmDiff, Set.mem_singleton_iff]
  constructor
  · exact fun h => h.1
  · intro h
    refine ⟨h, ?_⟩
    rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact H.not_isDiag_of_mem_edgeSet h1
    · rw [h1]; exact he0

lemma mem_flip {n : ℕ} (e0 : Sym2 (Fin n)) (he0 : ¬ e0.IsDiag) (H : SimpleGraph (Fin n))
    (e : Sym2 (Fin n)) : e ∈ (flip e0 H).edgeSet ↔ (e ≠ e0 ∧ e ∈ H.edgeSet ∨ e = e0 ∧ e ∉ H.edgeSet) := by
  rw [edgeSet_flip e0 he0, Set.mem_symmDiff, Set.mem_singleton_iff]
  tauto

lemma flip_flip {n : ℕ} (e0 : Sym2 (Fin n)) (he0 : ¬ e0.IsDiag) (H : SimpleGraph (Fin n)) :
    flip e0 (flip e0 H) = H := by
  rw [← SimpleGraph.edgeSet_inj, edgeSet_flip e0 he0, edgeSet_flip e0 he0,
    symmDiff_symmDiff_cancel_right]

noncomputable def flipEquiv {n : ℕ} (e0 : Sym2 (Fin n)) (he0 : ¬ e0.IsDiag) :
    SimpleGraph (Fin n) ≃ SimpleGraph (Fin n) :=
  ⟨flip e0, flip e0, flip_flip e0 he0, flip_flip e0 he0⟩

lemma sum_pair {α : Type*} [Fintype α] (σ : α ≃ α) (g k : α → ℝ)
    (h : ∀ a, g a + g (σ a) = k a + k (σ a)) : ∑ a, g a = ∑ a, k a := by
  have h1 : ∑ a, g (σ a) = ∑ a, g a := Equiv.sum_comp σ g
  have h2 : ∑ a, k (σ a) = ∑ a, k a := Equiv.sum_comp σ k
  have h3 : ∑ a, (g a + g (σ a)) = ∑ a, (k a + k (σ a)) := Finset.sum_congr rfl fun a _ => h a
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h1, h2] at h3
  linarith

lemma erWeight_split {n : ℕ} (p : ℝ) (e0 : Sym2 (Fin n)) (he0 : ¬ e0.IsDiag)
    (H : SimpleGraph (Fin n)) :
    erWeight p H = (if e0 ∈ H.edgeSet then p else 1 - p) *
      ∏ e ∈ (edgeSlots n).erase e0, (if e ∈ H.edgeSet then p else 1 - p) := by
  unfold erWeight
  have hmem : e0 ∈ edgeSlots n := by simp [edgeSlots, he0]
  exact (Finset.mul_prod_erase _ (fun e => if e ∈ H.edgeSet then p else 1 - p) hmem).symm

lemma rest_flip {n : ℕ} (p : ℝ) (e0 : Sym2 (Fin n)) (he0 : ¬ e0.IsDiag)
    (H : SimpleGraph (Fin n)) :
    ∏ e ∈ (edgeSlots n).erase e0, (if e ∈ (flip e0 H).edgeSet then p else 1 - p) =
      ∏ e ∈ (edgeSlots n).erase e0, (if e ∈ H.edgeSet then p else 1 - p) := by
  refine Finset.prod_congr rfl fun e he => ?_
  have hne : e ≠ e0 := Finset.ne_of_mem_erase he
  simp [mem_flip e0 he0, hne]

lemma cc_flip_ne {n : ℕ} (p : ℝ) (e0 : Sym2 (Fin n)) (he0 : ¬ e0.IsDiag)
    (H : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) (hne : e ≠ e0) :
    cc p (flip e0 H) e = cc p H e := by
  simp [cc, mem_flip e0 he0, hne]

lemma prod_flip {n : ℕ} (p : ℝ) (e0 : Sym2 (Fin n)) (he0 : ¬ e0.IsDiag)
    (H : SimpleGraph (Fin n)) (F : Finset (Sym2 (Fin n))) (hF : e0 ∉ F) :
    ∏ e ∈ F, cc p (flip e0 H) e = ∏ e ∈ F, cc p H e :=
  Finset.prod_congr rfl fun e he => cc_flip_ne p e0 he0 H e (fun h => hF (h ▸ he))

lemma pair_cases {n : ℕ} (p : ℝ) (e0 : Sym2 (Fin n)) (he0 : ¬ e0.IsDiag) (H : SimpleGraph (Fin n)) :
    (e0 ∈ H.edgeSet ∧ e0 ∉ (flip e0 H).edgeSet) ∨ (e0 ∉ H.edgeSet ∧ e0 ∈ (flip e0 H).edgeSet) := by
  by_cases h : e0 ∈ H.edgeSet
  · left; exact ⟨h, by simp [mem_flip e0 he0, h]⟩
  · right; exact ⟨h, by simp [mem_flip e0 he0, h]⟩

lemma zero_lemma {n : ℕ} (p : ℝ) (e0 : Sym2 (Fin n)) (he0 : ¬ e0.IsDiag)
    (f : SimpleGraph (Fin n) → ℝ) (hf : ∀ H, f (flip e0 H) = f H) :
    ∑ H, erWeight p H * (cc p H e0 * f H) = 0 := by
  have := sum_pair (flipEquiv e0 he0) (fun H => erWeight p H * (cc p H e0 * f H)) (fun _ => 0)
    (fun H => by
      show erWeight p H * (cc p H e0 * f H) +
        erWeight p (flip e0 H) * (cc p (flip e0 H) e0 * f (flip e0 H)) = 0 + 0
      rw [erWeight_split p e0 he0 H, erWeight_split p e0 he0 (flip e0 H), rest_flip p e0 he0, hf]
      unfold cc
      rcases pair_cases p e0 he0 H with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2, if_true, if_false] <;> ring)
  simpa using this

lemma sq_lemma {n : ℕ} (p : ℝ) (e0 : Sym2 (Fin n)) (he0 : ¬ e0.IsDiag)
    (f : SimpleGraph (Fin n) → ℝ) (hf : ∀ H, f (flip e0 H) = f H) :
    ∑ H, erWeight p H * (cc p H e0 ^ 2 * f H) = p * (1 - p) * ∑ H, erWeight p H * f H := by
  rw [Finset.mul_sum]
  exact sum_pair (flipEquiv e0 he0) _ _ (fun H => by
      show erWeight p H * (cc p H e0 ^ 2 * f H) +
        erWeight p (flip e0 H) * (cc p (flip e0 H) e0 ^ 2 * f (flip e0 H)) =
        p * (1 - p) * (erWeight p H * f H) + p * (1 - p) * (erWeight p (flip e0 H) * f (flip e0 H))
      rw [erWeight_split p e0 he0 H, erWeight_split p e0 he0 (flip e0 H), rest_flip p e0 he0, hf]
      unfold cc
      rcases pair_cases p e0 he0 H with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp only [h1, h2, if_true, if_false] <;> ring)

lemma ortho {n : ℕ} (p : ℝ) (F1 F2 : Finset (Sym2 (Fin n)))
    (h1 : ∀ e ∈ F1, ¬ e.IsDiag) (h2 : ∀ e ∈ F2, ¬ e.IsDiag) (hne : F1 ≠ F2) :
    ∑ H, erWeight p H * ((∏ e ∈ F1, cc p H e) * ∏ e ∈ F2, cc p H e) = 0 := by
  have key : ∀ A B : Finset (Sym2 (Fin n)), (∀ e ∈ A, ¬ e.IsDiag) → ∀ e0 ∈ A, e0 ∉ B →
      ∑ H, erWeight p H * ((∏ e ∈ A, cc p H e) * ∏ e ∈ B, cc p H e) = 0 := by
    intro A B hA e0 he0A he0B
    have hd := hA e0 he0A
    have := zero_lemma p e0 hd (fun H => (∏ e ∈ A.erase e0, cc p H e) * ∏ e ∈ B, cc p H e)
      (fun H => by
        rw [prod_flip p e0 hd H _ (Finset.notMem_erase e0 A), prod_flip p e0 hd H _ he0B])
    rw [← this]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [← Finset.mul_prod_erase A (fun e => cc p H e) he0A]
    ring
  by_cases hs : F1 ⊆ F2
  · have : ¬ F2 ⊆ F1 := fun h => hne (Finset.Subset.antisymm hs h)
    obtain ⟨e0, he2, he1⟩ := Finset.not_subset.mp this
    rw [← key F2 F1 h2 e0 he2 he1]
    refine Finset.sum_congr rfl fun H _ => ?_
    ring
  · obtain ⟨e0, he1, he2⟩ := Finset.not_subset.mp hs
    exact key F1 F2 h1 e0 he1 he2

lemma diag {n : ℕ} (p : ℝ) (F : Finset (Sym2 (Fin n))) (hF : ∀ e ∈ F, ¬ e.IsDiag) :
    ∑ H, erWeight p H * ((∏ e ∈ F, cc p H e) * ∏ e ∈ F, cc p H e) = (p * (1 - p)) ^ F.card := by
  induction F using Finset.induction_on with
  | empty => simpa using RBA_erWeight_sum n p
  | insert a F ha ih =>
    have hd : ¬ a.IsDiag := hF a (Finset.mem_insert_self a F)
    have ih' := ih (fun e he => hF e (Finset.mem_insert_of_mem he))
    rw [Finset.card_insert_of_notMem ha, pow_succ, ← ih']
    have := sq_lemma p a hd (fun H => (∏ e ∈ F, cc p H e) * ∏ e ∈ F, cc p H e)
      (fun H => by rw [prod_flip p a hd H F ha])
    rw [mul_comm _ (p * (1 - p)), ← this]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [Finset.prod_insert ha]
    ring

lemma generic {n : ℕ} {ι : Type*} [DecidableEq ι] (p : ℝ) (X : Finset ι)
    (F : ι → Finset (Sym2 (Fin n))) (m : ℕ)
    (hF : ∀ x ∈ X, (F x).card = m ∧ ∀ e ∈ F x, ¬ e.IsDiag) (hinj : Set.InjOn F X) :
    ∑ H, erWeight p H * (∑ x ∈ X, ∏ e ∈ F x, cc p H e) ^ 2 = X.card * (p * (1 - p)) ^ m := by
  have h1 : ∀ H : SimpleGraph (Fin n), erWeight p H * (∑ x ∈ X, ∏ e ∈ F x, cc p H e) ^ 2 =
      ∑ x ∈ X, ∑ y ∈ X, erWeight p H * ((∏ e ∈ F x, cc p H e) * ∏ e ∈ F y, cc p H e) := by
    intro H
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
  simp_rw [h1]
  rw [Finset.sum_comm]
  have h2 : ∀ x ∈ X, ∑ H, ∑ y ∈ X, erWeight p H * ((∏ e ∈ F x, cc p H e) * ∏ e ∈ F y, cc p H e)
      = (p * (1 - p)) ^ m := by
    intro x hx
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single x]
    · rw [diag p (F x) (hF x hx).2, (hF x hx).1]
    · intro y hy hyx
      exact ortho p _ _ (hF x hx).2 (hF y hy).2 (fun h => hyx (hinj hy hx h.symm))
    · intro h; exact absurd hx h
  rw [Finset.sum_congr rfl h2]
  simp

end RBA_sm

namespace RBA_sm
open RGGDetect RGGThreshold

lemma cc_mk {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) (i j : Fin n) :
    cc p H s(i, j) = centredAdj p H i j := by
  unfold cc centredAdj
  split_ifs with h1 h2 h2 <;> simp_all [SimpleGraph.mem_edgeSet]

lemma sym2_ne {n : ℕ} {a b c d : Fin n} (h1 : a.val ≠ c.val ∨ b.val ≠ d.val)
    (h2 : a.val ≠ d.val ∨ b.val ≠ c.val) : s(a, b) ≠ s(c, d) := by
  rw [ne_eq, Sym2.eq_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
  omega

lemma nd {n : ℕ} {a b : Fin n} (h : a.val ≠ b.val) : ¬ (s(a, b)).IsDiag := by
  rw [Sym2.mk_isDiag_iff, Fin.ext_iff]; exact h

section fin
variable {α β : Type*} [DecidableEq α] [CommMonoid β]

lemma prod3 (f : α → β) {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∏ e ∈ ({a, b, c} : Finset α), f e = f a * f b * f c := by
  rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_pair hbc]; simp only [mul_assoc]

lemma card3 {a b c : α} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]

lemma prod4 (f : α → β) {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) :
    ∏ e ∈ ({a, b, c, d} : Finset α), f e = f a * f b * f c * f d := by
  rw [Finset.prod_insert (by simp [hab, hac, had]), Finset.prod_insert (by simp [hbc, hbd]),
    Finset.prod_pair hcd]; simp only [mul_assoc]

lemma card4 {a b c d : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : ({a, b, c, d} : Finset α).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]

lemma prod5 (f : α → β) {a b c d e : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ∏ x ∈ ({a, b, c, d, e} : Finset α), f x = f a * f b * f c * f d * f e := by
  rw [Finset.prod_insert (by simp [hab, hac, had, hae]), Finset.prod_insert (by simp [hbc, hbd, hbe]),
    Finset.prod_insert (by simp [hcd, hce]), Finset.prod_pair hde]; simp only [mul_assoc]

lemma card5 {a b c d e : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ({a, b, c, d, e} : Finset α).card = 5 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hae]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd, hbe]),
    Finset.card_insert_of_notMem (by simp [hcd, hce]), Finset.card_pair hde]

end fin

lemma sorted3 {n : ℕ} {i j k i' j' k' : Fin n} (h1 : i < j) (h2 : j < k) (h1' : i' < j')
    (h2' : j' < k') (hi : i = i' ∨ i = j' ∨ i = k') (hj : j = i' ∨ j = j' ∨ j = k')
    (hk : k = i' ∨ k = j' ∨ k = k') (hi' : i' = i ∨ i' = j ∨ i' = k)
    (hj' : j' = i ∨ j' = j ∨ j' = k) (hk' : k' = i ∨ k' = j ∨ k' = k) :
    i = i' ∧ j = j' ∧ k = k' := by
  simp only [Fin.ext_iff, Fin.lt_def] at *
  have e1 : i.val = i'.val := by clear hj hk hj' hk'; omega
  have e3 : k.val = k'.val := by clear hj hi hj' hi'; omega
  exact ⟨e1, by omega, e3⟩

lemma sorted4 {n : ℕ} {i j k l i' j' k' l' : Fin n} (h1 : i < j) (h2 : j < k) (h3 : k < l)
    (h1' : i' < j') (h2' : j' < k') (h3' : k' < l')
    (hi : i = i' ∨ i = j' ∨ i = k' ∨ i = l') (hj : j = i' ∨ j = j' ∨ j = k' ∨ j = l')
    (hk : k = i' ∨ k = j' ∨ k = k' ∨ k = l') (hl : l = i' ∨ l = j' ∨ l = k' ∨ l = l')
    (hi' : i' = i ∨ i' = j ∨ i' = k ∨ i' = l) (hj' : j' = i ∨ j' = j ∨ j' = k ∨ j' = l)
    (hk' : k' = i ∨ k' = j ∨ k' = k ∨ k' = l) (hl' : l' = i ∨ l' = j ∨ l' = k ∨ l' = l) :
    i = i' ∧ j = j' ∧ k = k' ∧ l = l' := by
  simp only [Fin.ext_iff, Fin.lt_def] at *
  have e1 : i.val = i'.val := by clear hj hk hl hj' hk' hl'; omega
  have e4 : l.val = l'.val := by clear hj hk hi hj' hk' hi'; omega
  have e2 : j.val = j'.val := by clear hi hk hl hi' hk' hl'; omega
  have e3 : k.val = k'.val := by clear hi hj hl hi' hj' hl'; omega
  exact ⟨e1, e2, e3, e4⟩

/-! ### Triangles -/

def X3 (n : ℕ) : Finset (Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun x => x.1 < x.2.1 ∧ x.2.1 < x.2.2

def FT {n : ℕ} (x : Fin n × Fin n × Fin n) : Finset (Sym2 (Fin n)) :=
  {s(x.1, x.2.1), s(x.2.1, x.2.2), s(x.1, x.2.2)}

lemma tri_eq {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) :
    signedTri p H Finset.univ = ∑ x ∈ X3 n, ∏ e ∈ FT x, cc p H e := by
  unfold signedTri X3
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · obtain ⟨h1, h2⟩ := h
    rw [Fin.lt_def] at h1 h2
    dsimp only [FT]
    rw [prod3 _ (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega))
      (sym2_ne (by omega) (by omega)), cc_mk, cc_mk, cc_mk]
  · rfl

lemma memV3 {n : ℕ} {a b : Fin n} (y : Fin n × Fin n × Fin n) (h : s(a, b) ∈ FT y) :
    (a = y.1 ∨ a = y.2.1 ∨ a = y.2.2) ∧ (b = y.1 ∨ b = y.2.1 ∨ b = y.2.2) := by
  unfold FT at h
  simp only [Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at h
  tauto

lemma tri_inj (n : ℕ) : Set.InjOn (FT (n := n)) (X3 n) := by
  rintro ⟨i, j, k⟩ hx ⟨i', j', k'⟩ hy h
  simp only [X3, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hx hy
  have m1 : s(i, j) ∈ FT (i', j', k') := h ▸ (by simp [FT])
  have m2 : s(j, k) ∈ FT (i', j', k') := h ▸ (by simp [FT])
  have m1' : s(i', j') ∈ FT (i, j, k) := h.symm ▸ (by simp [FT])
  have m2' : s(j', k') ∈ FT (i, j, k) := h.symm ▸ (by simp [FT])
  have a1 := memV3 _ m1; have a2 := memV3 _ m2
  have b1 := memV3 _ m1'; have b2 := memV3 _ m2'
  obtain ⟨e1, e2, e3⟩ := sorted3 hx.1 hx.2 hy.1 hy.2 a1.1 a1.2 a2.2 b1.1 b1.2 b2.2
  rw [e1, e2, e3]

lemma tri_F (n : ℕ) : ∀ x ∈ X3 n, (FT x).card = 3 ∧ ∀ e ∈ FT x, ¬ e.IsDiag := by
  rintro ⟨i, j, k⟩ hx
  simp only [X3, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hx
  dsimp only [FT]
  refine ⟨card3 (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega))
      (sym2_ne (by omega) (by omega)), ?_⟩
  intro e he
  simp only [Finset.mem_insert, Finset.mem_singleton] at he
  rcases he with rfl | rfl | rfl <;> exact nd (by omega)

/-! ### Four-vertex patterns -/

def X4 (n : ℕ) : Finset (Fin n × Fin n × Fin n × Fin n) :=
  Finset.univ.filter fun x => x.1 < x.2.1 ∧ x.2.1 < x.2.2.1 ∧ x.2.2.1 < x.2.2.2

lemma card_X4 (n : ℕ) : (24 : ℝ) * (X4 n).card ≤ (n : ℝ) ^ 4 := by
  have h1 : (X4 n).card ≤ (Finset.powersetCard 4 (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_le_card_of_injOn (fun x => {x.1, x.2.1, x.2.2.1, x.2.2.2}) ?_ ?_
    · intro x hx
      obtain ⟨i, j, k, l⟩ := x
      simp only [X4, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.lt_def] at hx
      simp only [Finset.mem_coe, Finset.mem_powersetCard, Finset.subset_univ, true_and]
      exact card4 (by rw [ne_eq, Fin.ext_iff]; omega) (by rw [ne_eq, Fin.ext_iff]; omega)
        (by rw [ne_eq, Fin.ext_iff]; omega) (by rw [ne_eq, Fin.ext_iff]; omega)
        (by rw [ne_eq, Fin.ext_iff]; omega) (by rw [ne_eq, Fin.ext_iff]; omega)
    · rintro ⟨i, j, k, l⟩ hx ⟨i', j', k', l'⟩ hy h
      simp only [X4, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      simp only at h
      have mem : ∀ v, v ∈ ({i, j, k, l} : Finset (Fin n)) ↔ v ∈ ({i', j', k', l'} : Finset (Fin n)) :=
        fun v => by rw [h]
      have g := fun v hv => (mem v).mp hv
      have g' := fun v hv => (mem v).mpr hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at g g'
      obtain ⟨e1, e2, e3, e4⟩ := sorted4 hx.1 hx.2.1 hx.2.2 hy.1 hy.2.1 hy.2.2
        (g i (by simp)) (g j (by simp)) (g k (by simp)) (g l (by simp))
        (g' i' (by simp)) (g' j' (by simp)) (g' k' (by simp)) (g' l' (by simp))
      rw [e1, e2, e3, e4]
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] at h1
  have h2 : ((n.choose 4 : ℕ) : ℝ) ≤ (n : ℝ) ^ 4 / (Nat.factorial 4 : ℝ) := Nat.choose_le_pow_div 4 n
  have h3 : ((X4 n).card : ℝ) ≤ n.choose 4 := by exact_mod_cast h1
  norm_num [Nat.factorial] at h2
  linarith

end RBA_sm

namespace RBA_sm
open RGGDetect RGGThreshold

def FC {n : ℕ} (i j k l : Fin n) : Fin 3 → Finset (Sym2 (Fin n)) :=
  ![{s(i, j), s(j, k), s(k, l), s(l, i)},
    {s(i, j), s(j, l), s(l, k), s(k, i)},
    {s(i, k), s(k, j), s(j, l), s(l, i)}]

def FCz {n : ℕ} (z : (Fin n × Fin n × Fin n × Fin n) × Fin 3) : Finset (Sym2 (Fin n)) :=
  FC z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2

lemma C_eq {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) :
    signedC4 p H Finset.univ = ∑ z ∈ X4 n ×ˢ (Finset.univ : Finset (Fin 3)), ∏ e ∈ FCz z, cc p H e := by
  rw [Finset.sum_product]
  unfold signedC4 X4
  dsimp only
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  dsimp only
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := h
    rw [Fin.lt_def] at h1 h2 h3
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, FCz, FC, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Fin.succ_zero_eq_one]
    rw [prod4 (cc p H) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega))]
    rw [prod4 (cc p H) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega))]
    rw [prod4 (cc p H) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega))]
    simp only [cc_mk]
    ring
  · rfl

lemma memVC {n : ℕ} {a b i j k l : Fin n} (t : Fin 3) (h : s(a, b) ∈ FC i j k l t) :
    (a = i ∨ a = j ∨ a = k ∨ a = l) ∧ (b = i ∨ b = j ∨ b = k ∨ b = l) := by
  fin_cases t <;> simp only [FC, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at h <;> tauto

lemma coverC {n : ℕ} (i j k l : Fin n) (t : Fin 3) :
    (∃ w, s(i, w) ∈ FC i j k l t) ∧ (∃ w, s(j, w) ∈ FC i j k l t) ∧
    (∃ w, s(k, w) ∈ FC i j k l t) ∧ (∃ w, s(l, w) ∈ FC i j k l t) := by
  fin_cases t <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> first | (refine ⟨i, ?_⟩; simp [FC]; done) | (refine ⟨j, ?_⟩; simp [FC]; done) | (refine ⟨k, ?_⟩; simp [FC]; done) | (refine ⟨l, ?_⟩; simp [FC]; done)

lemma C_inj (n : ℕ) : Set.InjOn (FCz (n := n)) (((X4 n ×ˢ (Finset.univ : Finset (Fin 3)) : Finset _)) : Set _) := by
  rintro ⟨⟨i, j, k, l⟩, t⟩ hx ⟨⟨i', j', k', l'⟩, t'⟩ hy h
  simp only [X4, Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
    and_true] at hx hy
  simp only [FCz] at h
  obtain ⟨⟨w1, c1⟩, ⟨w2, c2⟩, ⟨w3, c3⟩, ⟨w4, c4⟩⟩ := coverC i j k l t
  obtain ⟨⟨u1, d1⟩, ⟨u2, d2⟩, ⟨u3, d3⟩, ⟨u4, d4⟩⟩ := coverC i' j' k' l' t'
  rw [h] at c1 c2 c3 c4
  rw [← h] at d1 d2 d3 d4
  obtain ⟨e1, e2, e3, e4⟩ := sorted4 hx.1 hx.2.1 hx.2.2 hy.1 hy.2.1 hy.2.2
    (memVC t' c1).1 (memVC t' c2).1 (memVC t' c3).1 (memVC t' c4).1
    (memVC t d1).1 (memVC t d2).1 (memVC t d3).1 (memVC t d4).1
  subst e1 e2 e3 e4
  obtain ⟨h1, h2, h3⟩ := hx
  rw [Fin.lt_def] at h1 h2 h3
  congr 1
  fin_cases t <;> fin_cases t' <;> first | rfl | (exfalso; have hh := congrArg (fun F => s(i, j) ∈ F) h; simp [FC, Sym2.eq_iff, Fin.ext_iff] at hh <;> omega) | (exfalso; have hh := congrArg (fun F => s(i, k) ∈ F) h; simp [FC, Sym2.eq_iff, Fin.ext_iff] at hh <;> omega) | (exfalso; have hh := congrArg (fun F => s(i, l) ∈ F) h; simp [FC, Sym2.eq_iff, Fin.ext_iff] at hh <;> omega) | (exfalso; have hh := congrArg (fun F => s(j, k) ∈ F) h; simp [FC, Sym2.eq_iff, Fin.ext_iff] at hh <;> omega) | (exfalso; have hh := congrArg (fun F => s(j, l) ∈ F) h; simp [FC, Sym2.eq_iff, Fin.ext_iff] at hh <;> omega) | (exfalso; have hh := congrArg (fun F => s(k, l) ∈ F) h; simp [FC, Sym2.eq_iff, Fin.ext_iff] at hh <;> omega)

lemma C_F (n : ℕ) : ∀ z ∈ X4 n ×ˢ (Finset.univ : Finset (Fin 3)), (FCz z).card = 4 ∧ ∀ e ∈ FCz z, ¬ e.IsDiag := by
  rintro ⟨⟨i, j, k, l⟩, t⟩ hz
  simp only [X4, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
    Fin.lt_def] at hz
  obtain ⟨h1, h2, h3⟩ := hz
  simp only [FCz]
  constructor
  · fin_cases t <;> simp only [FC, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> exact card4 (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega))
  · intro e he
    fin_cases t <;> simp only [FC, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Finset.mem_insert, Finset.mem_singleton] at he <;>
      rcases he with rfl | rfl | rfl | rfl <;> exact nd (by omega)

def FD {n : ℕ} (i j k l : Fin n) : Fin 6 → Finset (Sym2 (Fin n)) :=
  ![{s(i, k), s(i, l), s(j, k), s(j, l), s(k, l)},
    {s(i, j), s(i, l), s(j, k), s(j, l), s(k, l)},
    {s(i, j), s(i, k), s(j, k), s(j, l), s(k, l)},
    {s(i, j), s(i, k), s(i, l), s(j, l), s(k, l)},
    {s(i, j), s(i, k), s(i, l), s(j, k), s(k, l)},
    {s(i, j), s(i, k), s(i, l), s(j, k), s(j, l)}]

def FDz {n : ℕ} (z : (Fin n × Fin n × Fin n × Fin n) × Fin 6) : Finset (Sym2 (Fin n)) :=
  FD z.1.1 z.1.2.1 z.1.2.2.1 z.1.2.2.2 z.2

lemma D_eq {n : ℕ} (p : ℝ) (H : SimpleGraph (Fin n)) :
    signedDia p H Finset.univ = ∑ z ∈ X4 n ×ˢ (Finset.univ : Finset (Fin 6)), ∏ e ∈ FDz z, cc p H e := by
  rw [Finset.sum_product]
  unfold signedDia X4
  dsimp only
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  dsimp only
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := h
    rw [Fin.lt_def] at h1 h2 h3
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, FDz, FD, Matrix.cons_val_zero,
      Matrix.cons_val_succ, Fin.succ_zero_eq_one]
    rw [prod5 (cc p H) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega))]
    rw [prod5 (cc p H) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega))]
    rw [prod5 (cc p H) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega))]
    rw [prod5 (cc p H) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega))]
    rw [prod5 (cc p H) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega))]
    rw [prod5 (cc p H) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega))]
    simp only [cc_mk]
    ring
  · rfl

lemma memVD {n : ℕ} {a b i j k l : Fin n} (t : Fin 6) (h : s(a, b) ∈ FD i j k l t) :
    (a = i ∨ a = j ∨ a = k ∨ a = l) ∧ (b = i ∨ b = j ∨ b = k ∨ b = l) := by
  fin_cases t <;> simp only [FD, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at h <;> tauto

lemma coverD {n : ℕ} (i j k l : Fin n) (t : Fin 6) :
    (∃ w, s(i, w) ∈ FD i j k l t) ∧ (∃ w, s(j, w) ∈ FD i j k l t) ∧
    (∃ w, s(k, w) ∈ FD i j k l t) ∧ (∃ w, s(l, w) ∈ FD i j k l t) := by
  fin_cases t <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> first | (refine ⟨i, ?_⟩; simp [FD]; done) | (refine ⟨j, ?_⟩; simp [FD]; done) | (refine ⟨k, ?_⟩; simp [FD]; done) | (refine ⟨l, ?_⟩; simp [FD]; done)

lemma D_typ0 {n : ℕ} {i j k l : Fin n} (h1 : i.val < j.val) (h2 : j.val < k.val) (h3 : k.val < l.val)
    (t' : Fin 6) (h : FD i j k l 0 = FD i j k l t') : (0 : Fin 6) = t' := by
  fin_cases t' <;> first | rfl | (exfalso; have hh := congrArg (fun F => s(i, j) ∈ F) h; simp [FD, Fin.ext_iff] at hh <;> omega)

lemma D_typ1 {n : ℕ} {i j k l : Fin n} (h1 : i.val < j.val) (h2 : j.val < k.val) (h3 : k.val < l.val)
    (t' : Fin 6) (h : FD i j k l 1 = FD i j k l t') : (1 : Fin 6) = t' := by
  fin_cases t' <;> first | rfl | (exfalso; have hh := congrArg (fun F => s(i, k) ∈ F) h; simp [FD, Fin.ext_iff] at hh <;> omega)

lemma D_typ2 {n : ℕ} {i j k l : Fin n} (h1 : i.val < j.val) (h2 : j.val < k.val) (h3 : k.val < l.val)
    (t' : Fin 6) (h : FD i j k l 2 = FD i j k l t') : (2 : Fin 6) = t' := by
  fin_cases t' <;> first | rfl | (exfalso; have hh := congrArg (fun F => s(i, l) ∈ F) h; simp [FD, Fin.ext_iff] at hh <;> omega)

lemma D_typ3 {n : ℕ} {i j k l : Fin n} (h1 : i.val < j.val) (h2 : j.val < k.val) (h3 : k.val < l.val)
    (t' : Fin 6) (h : FD i j k l 3 = FD i j k l t') : (3 : Fin 6) = t' := by
  fin_cases t' <;> first | rfl | (exfalso; have hh := congrArg (fun F => s(j, k) ∈ F) h; simp [FD, Fin.ext_iff] at hh <;> omega)

lemma D_typ4 {n : ℕ} {i j k l : Fin n} (h1 : i.val < j.val) (h2 : j.val < k.val) (h3 : k.val < l.val)
    (t' : Fin 6) (h : FD i j k l 4 = FD i j k l t') : (4 : Fin 6) = t' := by
  fin_cases t' <;> first | rfl | (exfalso; have hh := congrArg (fun F => s(j, l) ∈ F) h; simp [FD, Fin.ext_iff] at hh <;> omega)

lemma D_typ5 {n : ℕ} {i j k l : Fin n} (h1 : i.val < j.val) (h2 : j.val < k.val) (h3 : k.val < l.val)
    (t' : Fin 6) (h : FD i j k l 5 = FD i j k l t') : (5 : Fin 6) = t' := by
  fin_cases t' <;> first | rfl | (exfalso; have hh := congrArg (fun F => s(k, l) ∈ F) h; simp [FD, Fin.ext_iff] at hh <;> omega)

lemma D_inj (n : ℕ) : Set.InjOn (FDz (n := n)) (((X4 n ×ˢ (Finset.univ : Finset (Fin 6)) : Finset _)) : Set _) := by
  rintro ⟨⟨i, j, k, l⟩, t⟩ hx ⟨⟨i', j', k', l'⟩, t'⟩ hy h
  simp only [X4, Finset.mem_coe, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and,
    and_true] at hx hy
  simp only [FDz] at h
  obtain ⟨⟨w1, c1⟩, ⟨w2, c2⟩, ⟨w3, c3⟩, ⟨w4, c4⟩⟩ := coverD i j k l t
  obtain ⟨⟨u1, d1⟩, ⟨u2, d2⟩, ⟨u3, d3⟩, ⟨u4, d4⟩⟩ := coverD i' j' k' l' t'
  rw [h] at c1 c2 c3 c4
  rw [← h] at d1 d2 d3 d4
  obtain ⟨e1, e2, e3, e4⟩ := sorted4 hx.1 hx.2.1 hx.2.2 hy.1 hy.2.1 hy.2.2
    (memVD t' c1).1 (memVD t' c2).1 (memVD t' c3).1 (memVD t' c4).1
    (memVD t d1).1 (memVD t d2).1 (memVD t d3).1 (memVD t d4).1
  subst e1 e2 e3 e4
  obtain ⟨h1, h2, h3⟩ := hx
  rw [Fin.lt_def] at h1 h2 h3
  congr 1
  fin_cases t
  · exact D_typ0 h1 h2 h3 t' h
  · exact D_typ1 h1 h2 h3 t' h
  · exact D_typ2 h1 h2 h3 t' h
  · exact D_typ3 h1 h2 h3 t' h
  · exact D_typ4 h1 h2 h3 t' h
  · exact D_typ5 h1 h2 h3 t' h

lemma D_F (n : ℕ) : ∀ z ∈ X4 n ×ˢ (Finset.univ : Finset (Fin 6)), (FDz z).card = 5 ∧ ∀ e ∈ FDz z, ¬ e.IsDiag := by
  rintro ⟨⟨i, j, k, l⟩, t⟩ hz
  simp only [X4, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true,
    Fin.lt_def] at hz
  obtain ⟨h1, h2, h3⟩ := hz
  simp only [FDz]
  constructor
  · fin_cases t <;> simp only [FD, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val] <;> exact card5 (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega)) (sym2_ne (by omega) (by omega))
  · intro e he
    fin_cases t <;> simp only [FD, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val, Finset.mem_insert, Finset.mem_singleton] at he <;>
      rcases he with rfl | rfl | rfl | rfl | rfl <;> exact nd (by omega)

end RBA_sm

open RBA_sm RGGThreshold in
theorem solution (n : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ H : SimpleGraph (Fin n), RGGDetect.erWeight p H * signedTri p H Finset.univ ^ 2 ≤
      (n : ℝ) ^ 3 * p ^ 3 ∧
    ∑ H : SimpleGraph (Fin n), RGGDetect.erWeight p H * signedC4 p H Finset.univ ^ 2 ≤
      (n : ℝ) ^ 4 * p ^ 4 ∧
    ∑ H : SimpleGraph (Fin n), RGGDetect.erWeight p H * signedDia p H Finset.univ ^ 2 ≤
      (n : ℝ) ^ 4 * p ^ 5 := by
  have hq0 : 0 ≤ p * (1 - p) := mul_nonneg hp0 (by linarith)
  have hq1 : p * (1 - p) ≤ p := by nlinarith
  have hpow : ∀ m : ℕ, (p * (1 - p)) ^ m ≤ p ^ m := fun m => pow_le_pow_left₀ hq0 hq1 m
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hX4 := card_X4 n
  have hX4' : (0 : ℝ) ≤ (X4 n).card := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · simp_rw [tri_eq p]
    rw [generic p (X3 n) FT 3 (tri_F n) (tri_inj n)]
    have hc : ((X3 n).card : ℝ) ≤ (n : ℝ) ^ 3 := by
      have : (X3 n).card ≤ n ^ 3 := by
        refine le_trans (Finset.card_filter_le _ _) (le_of_eq ?_)
        simp [Finset.card_univ]
        ring
      exact_mod_cast this
    exact mul_le_mul hc (hpow 3) (pow_nonneg hq0 3) (pow_nonneg hn0 3)
  · simp_rw [C_eq p]
    rw [generic p _ FCz 4 (C_F n) (C_inj n), Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hc : (((X4 n).card * 3 : ℕ) : ℝ) ≤ (n : ℝ) ^ 4 := by
      push_cast; nlinarith
    exact mul_le_mul hc (hpow 4) (pow_nonneg hq0 4) (pow_nonneg hn0 4)
  · simp_rw [D_eq p]
    rw [generic p _ FDz 5 (D_F n) (D_inj n), Finset.card_product, Finset.card_univ, Fintype.card_fin]
    have hc : (((X4 n).card * 6 : ℕ) : ℝ) ≤ (n : ℝ) ^ 4 := by
      push_cast; nlinarith
    exact mul_le_mul hc (hpow 5) (pow_nonneg hq0 5) (pow_nonneg hn0 4)
