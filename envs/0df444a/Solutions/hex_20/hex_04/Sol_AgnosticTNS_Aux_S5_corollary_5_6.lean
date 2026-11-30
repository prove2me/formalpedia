-- Prove2me | solution 1 for AgnosticTNS.Aux.S5.corollary_5_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:50:17.196556+00:00
-- url     : https://prove2.me/submissions/20cffe78-b721-4bc2-8e39-68b3c54dcb94

import Mathlib
import Definitions.hex_03.hex_17.Def_AgnosticTNS_Supplement_cc
import Definitions.hex_36.hex_f1.Def_AgnosticTNS_Supplement_lcGraph
import Definitions.hex_ea.hex_25.Def_AgnosticTNS_LearningSequence
import Definitions.hex_ee.hex_c1.Def_AgnosticTNS_cut
open AgnosticTNS AgnosticTNS.Supplement
namespace AgnosticTNS.Aux.S5L

variable {n : ℕ}

def mergeP (P : Finset (Finset (Fin n))) (s : Finset (Fin n) × Finset (Fin n)) :
    Finset (Finset (Fin n)) :=
  insert (s.1 ∪ s.2) ((P.erase s.1).erase s.2)

lemma contrParts_take_succ (steps : List (Finset (Fin n) × Finset (Fin n))) (k : ℕ)
    (hk : k < steps.length) :
    contrParts (steps.take (k+1)) = mergeP (contrParts (steps.take k)) steps[k] := by
  unfold contrParts
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.foldl_append]
  rfl

structure IsPart (P : Finset (Finset (Fin n))) : Prop where
  ne : ∀ X ∈ P, X.Nonempty
  disj : ∀ X ∈ P, ∀ Y ∈ P, X ≠ Y → Disjoint X Y
  cover : ∀ v, ∃ X ∈ P, v ∈ X

lemma isPart_init : IsPart (Finset.univ.image fun v : Fin n => ({v} : Finset (Fin n))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro X hX; simp only [Finset.mem_image] at hX; obtain ⟨v, _, rfl⟩ := hX; simp
  · intro X hX Y hY hXY
    simp only [Finset.mem_image] at hX hY
    obtain ⟨v, _, rfl⟩ := hX; obtain ⟨w, _, rfl⟩ := hY
    simp only [Finset.disjoint_singleton]
    intro h; exact hXY (by rw [h])
  · intro v; exact ⟨{v}, by simp, by simp⟩

lemma card_init : (Finset.univ.image fun v : Fin n => ({v} : Finset (Fin n))).card = n := by
  rw [Finset.card_image_of_injective _ (fun a b h => by simpa using h)]; simp

lemma eq_of_mem_inter {P : Finset (Finset (Fin n))} (hP : IsPart P) {X Y : Finset (Fin n)}
    (hX : X ∈ P) (hY : Y ∈ P) (h : (X ∩ Y).Nonempty) : X = Y := by
  by_contra hne
  have := hP.disj X hX Y hY hne
  rw [Finset.disjoint_iff_inter_eq_empty] at this
  rw [this] at h; simp at h

lemma isPart_merge {P : Finset (Finset (Fin n))} (hP : IsPart P) {A B : Finset (Fin n)}
    (hA : A ∈ P) (hB : B ∈ P) (hAB : A ≠ B) : IsPart (mergeP P (A, B)) := by
  unfold mergeP
  refine ⟨?_, ?_, ?_⟩
  · intro X hX
    simp only [Finset.mem_insert, Finset.mem_erase] at hX
    rcases hX with rfl | ⟨_, _, hX⟩
    · exact (hP.ne A hA).mono Finset.subset_union_left
    · exact hP.ne X hX
  · intro X hX Y hY hXY
    simp only [Finset.mem_insert, Finset.mem_erase] at hX hY
    have key : ∀ Z, Z ≠ B → Z ≠ A → Z ∈ P → Disjoint (A ∪ B) Z := by
      intro Z h1 h2 hZ
      rw [Finset.disjoint_union_left]
      exact ⟨hP.disj A hA Z hZ (Ne.symm h2), hP.disj B hB Z hZ (Ne.symm h1)⟩
    rcases hX with rfl | ⟨hX1, hX2, hX⟩ <;> rcases hY with rfl | ⟨hY1, hY2, hY⟩
    · exact absurd rfl hXY
    · exact key Y hY1 hY2 hY
    · exact (key X hX1 hX2 hX).symm
    · exact hP.disj X hX Y hY hXY
  · intro v
    obtain ⟨X, hX, hv⟩ := hP.cover v
    by_cases h1 : X = A
    · subst h1; exact ⟨X ∪ B, by simp, Finset.mem_union_left _ hv⟩
    by_cases h2 : X = B
    · subst h2; exact ⟨A ∪ X, by simp, Finset.mem_union_right _ hv⟩
    exact ⟨X, by simp [h1, h2, hX], hv⟩

lemma card_merge {P : Finset (Finset (Fin n))} (hP : IsPart P) {A B : Finset (Fin n)}
    (hA : A ∈ P) (hB : B ∈ P) (hAB : A ≠ B) : (mergeP P (A, B)).card + 1 = P.card := by
  unfold mergeP
  have hnot : A ∪ B ∉ (P.erase A).erase B := by
    intro h
    simp only [Finset.mem_erase] at h
    obtain ⟨h1, h2, h3⟩ := h
    have := eq_of_mem_inter hP h3 hA (by
      obtain ⟨a, ha⟩ := hP.ne A hA
      exact ⟨a, Finset.mem_inter.2 ⟨Finset.mem_union_left _ ha, ha⟩⟩)
    have hBsub : B ⊆ A := this ▸ Finset.subset_union_right
    obtain ⟨b, hb⟩ := hP.ne B hB
    exact hAB (eq_of_mem_inter hP hA hB ⟨b, Finset.mem_inter.2 ⟨hBsub hb, hb⟩⟩)
  rw [Finset.card_insert_of_notMem hnot]
  have hBA : B ∈ P.erase A := Finset.mem_erase.2 ⟨Ne.symm hAB, hB⟩
  rw [Finset.card_erase_of_mem hBA, Finset.card_erase_of_mem hA]
  have : 2 ≤ P.card := by
    have : ({A, B} : Finset _) ⊆ P := by
      intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
    have := Finset.card_le_card this
    rw [Finset.card_pair hAB] at this; exact this
  omega

/-- one-step coarsening -/
lemma coarse_merge {P : Finset (Finset (Fin n))} (hP : IsPart P) {A B : Finset (Fin n)}
    (hA : A ∈ P) (hB : B ∈ P) {X Y : Finset (Fin n)} (hX : X ∈ mergeP P (A, B)) (hY : Y ∈ P)
    (h : (X ∩ Y).Nonempty) : Y ⊆ X := by
  unfold mergeP at hX
  simp only [Finset.mem_insert, Finset.mem_erase] at hX
  rcases hX with rfl | ⟨_, _, hX⟩
  · obtain ⟨v, hv⟩ := h
    rw [Finset.mem_inter, Finset.mem_union] at hv
    rcases hv with ⟨hvA | hvB, hvY⟩
    · rw [← eq_of_mem_inter hP hA hY ⟨v, Finset.mem_inter.2 ⟨hvA, hvY⟩⟩]
      exact Finset.subset_union_left
    · rw [← eq_of_mem_inter hP hB hY ⟨v, Finset.mem_inter.2 ⟨hvB, hvY⟩⟩]
      exact Finset.subset_union_right
  · rw [eq_of_mem_inter hP hX hY h]


section Seq
variable (steps : List (Finset (Fin n) × Finset (Fin n)))

def PP (k : ℕ) : Finset (Finset (Fin n)) := contrParts (steps.take k)
def sA (k : ℕ) : Finset (Fin n) := (steps.getD k (∅, ∅)).1
def sB (k : ℕ) : Finset (Fin n) := (steps.getD k (∅, ∅)).2
def sS (k : ℕ) : Finset (Fin n) := sA steps k ∪ sB steps k

def Valid : Prop := ∀ (k : ℕ) (hk : k < steps.length),
  steps[k].1 ∈ contrParts (steps.take k) ∧ steps[k].2 ∈ contrParts (steps.take k) ∧
    steps[k].1 ≠ steps[k].2

variable {steps}

lemma getD_eq {k : ℕ} (hk : k < steps.length) : steps.getD k (∅, ∅) = steps[k] :=
  List.getD_eq_getElem _ _ hk

lemma PP_succ {k : ℕ} (hk : k < steps.length) :
    PP steps (k+1) = mergeP (PP steps k) (sA steps k, sB steps k) := by
  unfold PP sA sB; rw [contrParts_take_succ _ _ hk, getD_eq hk]

lemma valid_k (hv : Valid steps) {k : ℕ} (hk : k < steps.length) :
    sA steps k ∈ PP steps k ∧ sB steps k ∈ PP steps k ∧ sA steps k ≠ sB steps k := by
  unfold sA sB PP; rw [getD_eq hk]; exact hv k hk

lemma PP_zero : PP steps 0 = Finset.univ.image fun v : Fin n => ({v} : Finset (Fin n)) := by
  simp [PP, contrParts]

theorem inv (hv : Valid steps) : ∀ k ≤ steps.length, IsPart (PP steps k) ∧ (PP steps k).card + k = n := by
  intro k
  induction k with
  | zero => intro _; rw [PP_zero]; exact ⟨isPart_init, by rw [card_init, Nat.add_zero]⟩
  | succ k ih =>
    intro hk
    have hk' : k < steps.length := by omega
    obtain ⟨hP, hc⟩ := ih (by omega)
    obtain ⟨hA, hB, hAB⟩ := valid_k hv hk'
    rw [PP_succ hk']
    refine ⟨isPart_merge hP hA hB hAB, ?_⟩
    have := card_merge hP hA hB hAB; omega

lemma coarse (hv : Valid steps) {j : ℕ} : ∀ (t : ℕ), j + t ≤ steps.length →
    ∀ {X Y : Finset (Fin n)}, X ∈ PP steps (j + t) → Y ∈ PP steps j → (X ∩ Y).Nonempty → Y ⊆ X := by
  intro t
  induction t with
  | zero =>
    intro hk X Y hX hY h
    rw [eq_of_mem_inter (inv hv j (by omega)).1 hX hY h]
  | succ t ih =>
    intro hk X Y hX hY h
    have hk' : j + t < steps.length := by omega
    obtain ⟨v, hv'⟩ := h
    rw [Finset.mem_inter] at hv'
    obtain ⟨Z, hZ, hvZ⟩ := (inv hv (j+t) (by omega)).1.cover v
    have h1 := ih (by omega) hZ hY ⟨v, Finset.mem_inter.2 ⟨hvZ, hv'.2⟩⟩
    obtain ⟨hA, hB, _⟩ := valid_k hv hk'
    rw [show j + (t+1) = (j+t) + 1 by omega, PP_succ hk'] at hX
    have h2 := coarse_merge (inv hv (j+t) (by omega)).1 hA hB hX hZ ⟨v, Finset.mem_inter.2 ⟨hv'.1, hvZ⟩⟩
    exact h1.trans h2

lemma coarse' (hv : Valid steps) {j k : ℕ} (hjk : j ≤ k) (hk : k ≤ steps.length)
    {X Y : Finset (Fin n)} (hX : X ∈ PP steps k) (hY : Y ∈ PP steps j) (h : (X ∩ Y).Nonempty) :
    Y ⊆ X := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hjk
  exact coarse hv t hk hX hY h

lemma sS_mem (hv : Valid steps) {k : ℕ} (hk : k < steps.length) : sS steps k ∈ PP steps (k+1) := by
  rw [PP_succ hk]; simp [mergeP, sS]

lemma sS_card (hv : Valid steps) {k : ℕ} (hk : k < steps.length) : 2 ≤ (sS steps k).card := by
  obtain ⟨hA, hB, hAB⟩ := valid_k hv hk
  have hP := (inv hv k (by omega)).1
  unfold sS
  rw [Finset.card_union_of_disjoint (hP.disj _ hA _ hB hAB)]
  have := (hP.ne _ hA).card_pos; have := (hP.ne _ hB).card_pos; omega

lemma origin (hv : Valid steps) : ∀ k ≤ steps.length, ∀ X ∈ PP steps k,
    X.card = 1 ∨ ∃ j < k, sS steps j = X := by
  intro k
  induction k with
  | zero =>
    intro _ X hX; rw [PP_zero] at hX; simp only [Finset.mem_image] at hX
    obtain ⟨v, _, rfl⟩ := hX; left; simp
  | succ k ih =>
    intro hk X hX
    have hk' : k < steps.length := by omega
    rw [PP_succ hk'] at hX
    unfold mergeP at hX
    simp only [Finset.mem_insert, Finset.mem_erase] at hX
    rcases hX with rfl | ⟨_, _, hX⟩
    · right; exact ⟨k, by omega, rfl⟩
    · rcases ih (by omega) X hX with h | ⟨j, hj, h⟩
      · left; exact h
      · right; exact ⟨j, by omega, h⟩

lemma inj (hv : Valid steps) {j k : ℕ} (hjk : j < k) (hk : k < steps.length) :
    sS steps j ≠ sS steps k := by
  intro h
  obtain ⟨hA, hB, hAB⟩ := valid_k hv hk
  have hP := (inv hv k (by omega)).1
  have hSj := sS_mem hv (show j < steps.length by omega)
  obtain ⟨a, ha⟩ := hP.ne _ hA
  have haj : a ∈ sS steps j := h ▸ Finset.mem_union_left _ ha
  have h1 : sS steps j ⊆ sA steps k :=
    coarse' hv (show j + 1 ≤ k by omega) (by omega) hA hSj ⟨a, Finset.mem_inter.2 ⟨ha, haj⟩⟩
  obtain ⟨b, hb⟩ := hP.ne _ hB
  have hbA : b ∈ sA steps k := h1 (h ▸ Finset.mem_union_right _ hb)
  exact Finset.disjoint_left.1 (hP.disj _ hA _ hB hAB) hbA hb

lemma not_singleton_later (hv : Valid steps) {i j : ℕ} (hij : i < j) (hj : j < steps.length)
    {v : Fin n} (hv1 : v ∈ sS steps i) : sA steps j ≠ {v} ∧ sB steps j ≠ {v} := by
  obtain ⟨hA, hB, _⟩ := valid_k hv hj
  have hSi := sS_mem hv (show i < steps.length by omega)
  have hc := sS_card hv (show i < steps.length by omega)
  constructor
  · intro h
    have := coarse' hv (show i + 1 ≤ j by omega) (by omega) hA hSi
      ⟨v, Finset.mem_inter.2 ⟨by rw [h]; simp, hv1⟩⟩
    rw [h] at this; have := Finset.card_le_card this; simp at this; omega
  · intro h
    have := coarse' hv (show i + 1 ≤ j by omega) (by omega) hB hSi
      ⟨v, Finset.mem_inter.2 ⟨by rw [h]; simp, hv1⟩⟩
    rw [h] at this; have := Finset.card_le_card this; simp at this; omega

lemma consumer_lt (hv : Valid steps) {j i i' : ℕ} (hji : j < i) (hii' : i < i')
    (hi' : i' < steps.length) (h1 : sS steps j = sA steps i ∨ sS steps j = sB steps i)
    (h2 : sS steps j = sA steps i' ∨ sS steps j = sB steps i') : False := by
  obtain ⟨hA, hB, _⟩ := valid_k hv hi'
  have hmem : sS steps j ∈ PP steps i' := by rcases h2 with h | h <;> rw [h] <;> assumption
  have hSi := sS_mem hv (show i < steps.length by omega)
  have hsub : sS steps j ⊆ sS steps i := by
    rcases h1 with h | h <;> rw [h] <;> simp [sS]
  have hc := sS_card hv (show j < steps.length by omega)
  obtain ⟨a, ha⟩ : (sS steps j).Nonempty := Finset.card_pos.1 (by omega)
  have := coarse' hv (show i + 1 ≤ i' by omega) (by omega) hmem hSi
    ⟨a, Finset.mem_inter.2 ⟨ha, hsub ha⟩⟩
  exact inj hv hji (by omega) (Finset.Subset.antisymm hsub this)

lemma consumer_exists (hv : Valid steps) {j : ℕ} (hj : j < steps.length)
    (hnot : sS steps j ∉ PP steps steps.length) :
    ∃ i, j < i ∧ i < steps.length ∧ (sS steps j = sA steps i ∨ sS steps j = sB steps i) := by
  classical
  have hex : ∃ t, sS steps j ∉ PP steps (j + 1 + t) := ⟨steps.length - (j+1), by
    rw [show j + 1 + (steps.length - (j+1)) = steps.length by omega]; exact hnot⟩
  set m := Nat.find hex with hm
  have hspec : sS steps j ∉ PP steps (j + 1 + m) := Nat.find_spec hex
  have hm0 : m ≠ 0 := by
    intro h0; rw [h0] at hspec; exact hspec (sS_mem hv hj)
  have hmin : sS steps j ∈ PP steps (j + 1 + (m - 1)) := by
    have := Nat.find_min hex (show m - 1 < m by omega); simpa using this
  have hle : m ≤ steps.length - (j+1) := Nat.find_min' hex (by
    rw [show j + 1 + (steps.length - (j+1)) = steps.length by omega]; exact hnot)
  refine ⟨j + m, by omega, by omega, ?_⟩
  rw [show j + 1 + (m - 1) = j + m by omega] at hmin
  rw [show j + 1 + m = (j + m) + 1 by omega, PP_succ (show j + m < steps.length by omega)] at hspec
  by_contra hc
  push Not at hc
  apply hspec
  unfold mergeP
  simp only [Finset.mem_insert, Finset.mem_erase]
  right; exact ⟨hc.2, hc.1, hmin⟩

end Seq


section Build
open Classical
variable {steps : List (Finset (Fin n) × Finset (Fin n))}

noncomputable def lsI (steps : List (Finset (Fin n) × Finset (Fin n))) (i : Fin steps.length) :
    Finset (Fin steps.length) :=
  Finset.univ.filter fun j => j < i ∧
    (sS steps j.val = sA steps i.val ∨ sS steps j.val = sB steps i.val)

noncomputable def lsF (steps : List (Finset (Fin n) × Finset (Fin n))) (i : Fin steps.length) :
    Finset (Fin n) :=
  (if (sA steps i.val).card = 1 then sA steps i.val else ∅) ∪
    (if (sB steps i.val).card = 1 then sB steps i.val else ∅)

lemma cnt (hv : Valid steps) (i : Fin steps.length) {X : Finset (Fin n)}
    (hX : X ∈ PP steps i.val) :
    (Finset.univ.filter fun j : Fin steps.length => j < i ∧ sS steps j.val = X).card =
      if X.card = 1 then 0 else 1 := by
  split_ifs with h1
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro j _ hj
    have := sS_card hv j.2; rw [hj.2] at this; omega
  · rcases origin hv i.val (by omega) X hX with h | ⟨j0, hj0, hS⟩
    · exact absurd h h1
    · rw [Finset.card_eq_one]
      refine ⟨⟨j0, by omega⟩, ?_⟩
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hj, hjS⟩
        apply Fin.ext
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
        · exact inj hv hlt (by omega) (hjS.trans hS.symm)
        · exact inj hv hlt (by have := j.2; omega) (hS.trans hjS.symm)
      · rintro rfl; exact ⟨hj0, hS⟩

lemma lsI_eq (i : Fin steps.length) : lsI steps i =
    (Finset.univ.filter fun j : Fin steps.length => j < i ∧ sS steps j.val = sA steps i.val) ∪
    (Finset.univ.filter fun j : Fin steps.length => j < i ∧ sS steps j.val = sB steps i.val) := by
  ext j; simp [lsI, and_or_left]

lemma card_IF (hv : Valid steps) (i : Fin steps.length) :
    (lsI steps i).card + (lsF steps i).card = 2 := by
  obtain ⟨hA, hB, hAB⟩ := valid_k hv i.2
  have hP := (inv hv i.val (by omega)).1
  rw [lsI_eq, Finset.card_union_of_disjoint, cnt hv i hA, cnt hv i hB]
  · unfold lsF
    rw [Finset.card_union_of_disjoint]
    · split_ifs <;> simp_all
    · split_ifs <;> simp [hP.disj _ hA _ hB hAB]
  · rw [Finset.disjoint_filter]
    intro j _ h1 h2; exact hAB (h1.2.symm.trans h2.2)

lemma lsF_sub (i : Fin steps.length) : lsF steps i ⊆ sS steps i.val := by
  unfold lsF sS
  apply Finset.union_subset_union <;> split_ifs <;> simp

lemma S_eq' (hv : Valid steps) (i : Fin steps.length) :
    sS steps i.val = lsF steps i ∪ (lsI steps i).biUnion fun j => sS steps j.val := by
  obtain ⟨hA, hB, _⟩ := valid_k hv i.2
  apply Finset.Subset.antisymm
  · have key : ∀ X, X ∈ PP steps i.val → (X = sA steps i.val ∨ X = sB steps i.val) →
        X ⊆ lsF steps i ∪ (lsI steps i).biUnion fun j => sS steps j.val := by
      intro X hX hXAB
      rcases origin hv i.val (by omega) X hX with h | ⟨j0, hj0, hS⟩
      · apply Finset.subset_union_left.trans'
        unfold lsF
        rcases hXAB with rfl | rfl
        · rw [if_pos h]; exact Finset.subset_union_left
        · rw [if_pos h]; exact Finset.subset_union_right
      · apply Finset.subset_union_right.trans'
        intro x hx
        rw [Finset.mem_biUnion]
        refine ⟨⟨j0, by omega⟩, ?_, hS ▸ hx⟩
        simp only [lsI, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hj0, by rw [hS]; exact hXAB⟩
    exact Finset.union_subset (key _ hA (Or.inl rfl)) (key _ hB (Or.inr rfl))
  · apply Finset.union_subset (lsF_sub i)
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨j, hj, hx⟩ := hx
    simp only [lsI, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rcases hj.2 with h | h <;> rw [h] at hx <;> simp [sS, hx]

lemma le_foldr_max : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.foldr max 0
  | [], x, hx => by simp at hx
  | a :: l, x, hx => by
    simp only [List.mem_cons] at hx
    simp only [List.foldr_cons]
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact (le_foldr_max l x hx).trans (le_max_right _ _)

end Build


open Classical in
theorem lemma_5_5_core {G : SimpleGraph (Fin n)} (hG : G.Connected) (hn : 2 ≤ n)
    (steps : List (Finset (Fin n) × Finset (Fin n))) (hs : IsContractionSeq G steps) :
    ∃ Ls : LearningSequence n, Ls.L = n - 1 ∧ (∀ i, (Ls.I i).card + (Ls.F i).card = 2) ∧
      ∀ i, (cut G (Ls.S i)).card ≤ contrComplexity G steps := by
  have hv : Valid steps := fun k hk => ⟨(hs.1 k hk).1, (hs.1 k hk).2.1, (hs.1 k hk).2.2.1⟩
  set L := steps.length with hL
  have hPL : PP steps L = contrParts steps := by simp [PP, hL]
  have hinvL := inv hv L le_rfl
  have hfinal : ∀ X ∈ PP steps L, X = Finset.univ := by
    intro X hX
    obtain ⟨u, hu⟩ := hinvL.1.ne X hX
    rw [hPL] at hX
    ext v; simp only [Finset.mem_univ, iff_true]
    exact hs.2 X hX u hu v (hG.preconnected u v)
  have hcard1 : (PP steps L).card = 1 := by
    rw [Finset.card_eq_one]
    obtain ⟨X, hX, _⟩ := hinvL.1.cover ⟨0, by omega⟩
    refine ⟨X, ?_⟩
    ext Y; simp only [Finset.mem_singleton]
    constructor
    · intro hY; rw [hfinal Y hY, hfinal X hX]
    · rintro rfl; exact hX
  have hLn : L = n - 1 := by have := hinvL.2; omega
  have hLpos : 0 < L := by omega
  refine ⟨LearningSequence.mk L hLpos (fun i => sS steps i.val) (lsI steps) (lsF steps)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, hLn, fun i => card_IF hv i, ?_⟩
  · intro i; exact Finset.card_pos.1 (by have := sS_card hv i.2; omega)
  · intro i j hj; simp only [lsI, Finset.mem_filter] at hj; exact hj.2.1
  · intro i; exact S_eq' hv i
  · intro i j hj
    simp only [lsI, Finset.mem_filter, Finset.mem_univ, true_and] at hj
    obtain ⟨hA, hB, hAB⟩ := valid_k hv i.2
    have hP := (inv hv i.val (by omega)).1
    have hc := sS_card hv j.2
    unfold lsF
    rcases hj.2 with h | h
    · rw [h] at hc ⊢
      rw [if_neg (by omega)]
      split_ifs
      · simpa using (hP.disj _ hA _ hB hAB).symm
      · simp
    · rw [h] at hc ⊢
      rw [if_neg (show ¬ (sB steps i.val).card = 1 by omega)]
      split_ifs
      · simpa using hP.disj _ hA _ hB hAB
      · simp
  · intro i j hj k hk hjk
    simp only [lsI, Finset.mem_filter, Finset.mem_univ, true_and] at hj hk
    obtain ⟨hA, hB, hAB⟩ := valid_k hv i.2
    have hP := (inv hv i.val (by omega)).1
    have hne : sS steps j.val ≠ sS steps k.val := by
      intro h
      rcases Nat.lt_or_gt_of_ne (fun e => hjk (Fin.ext e)) with hlt | hlt
      · exact inj hv hlt k.2 h
      · exact inj hv hlt j.2 h.symm
    rcases hj.2 with h1 | h1 <;> rcases hk.2 with h2 | h2 <;> rw [h1, h2] at hne ⊢
    · exact absurd rfl hne
    · exact hP.disj _ hA _ hB hAB
    · exact hP.disj _ hB _ hA (Ne.symm hAB)
    · exact absurd rfl hne
  · have key : ∀ i j : Fin L, i < j → Disjoint (lsF steps i) (lsF steps j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro v hvi hvj
      have hvS := lsF_sub i hvi
      obtain ⟨h1, h2⟩ := not_singleton_later hv hij j.2 hvS
      unfold lsF at hvj
      rw [Finset.mem_union] at hvj
      rcases hvj with h | h
      · split_ifs at h with hc
        · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc
          rw [ha, Finset.mem_singleton] at h; subst h; exact h1 ha
        · simp at h
      · split_ifs at h with hc
        · obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hc
          rw [ha, Finset.mem_singleton] at h; subst h; exact h2 ha
        · simp at h
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · exact (key j i h).symm
  · intro j hj
    have hjlt : j.val + 1 < L := by have := j.2; omega
    have hnot : sS steps j.val ∉ PP steps L := by
      intro hmem
      have huniv := hfinal _ hmem
      have hinvj := inv hv (j.val + 1) (by omega)
      have hcj : 2 ≤ (PP steps (j.val + 1)).card := by have := hinvj.2; omega
      obtain ⟨Y, hY, hYne⟩ := Finset.exists_mem_ne hcj (sS steps j.val)
      have hd := hinvj.1.disj _ hY _ (sS_mem hv j.2) hYne
      rw [huniv] at hd
      obtain ⟨y, hy⟩ := hinvj.1.ne Y hY
      exact Finset.disjoint_left.1 hd hy (Finset.mem_univ y)
    obtain ⟨i, hji, hiL, hcons⟩ := consumer_exists hv j.2 hnot
    refine ⟨⟨i, hiL⟩, ?_, ?_⟩
    · simp only [lsI, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Fin.mk_lt_mk.2 hji, hcons⟩
    · intro i' hi'
      simp only [lsI, Finset.mem_filter, Finset.mem_univ, true_and] at hi'
      apply Fin.ext
      by_contra hne
      have hji' : j.val < i'.val := hi'.1
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · exact consumer_lt hv hji' h hiL hi'.2 hcons
      · exact consumer_lt hv hji h i'.2 hcons hi'.2
  · intro i hi
    simp only [lsI, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have h1 : L - 1 < i.val := hi.1
    have h2 : i.val < L := i.2
    omega
  · show sS steps (L - 1) = Finset.univ
    apply hfinal
    have := sS_mem hv (show L - 1 < steps.length by omega)
    rwa [show L - 1 + 1 = L by omega] at this
  · intro i
    show (cut G (sS steps i.val)).card ≤ contrComplexity G steps
    unfold contrComplexity
    apply le_foldr_max
    rw [List.mem_map]
    refine ⟨steps[i.val], List.getElem_mem _, ?_⟩
    simp only [sS, sA, sB]; rw [getD_eq i.2]

end AgnosticTNS.Aux.S5L

namespace AgnosticTNS.Aux.S5L
open AgnosticTNS AgnosticTNS.Supplement

def VS {n : ℕ} (G : SimpleGraph (Fin n)) (steps : List (Finset (Fin n) × Finset (Fin n))) : Prop :=
  ∀ (k : ℕ) (hk : k < steps.length),
      steps[k].1 ∈ contrParts (steps.take k) ∧ steps[k].2 ∈ contrParts (steps.take k) ∧
      steps[k].1 ≠ steps[k].2 ∧ ∃ u ∈ steps[k].1, ∃ v ∈ steps[k].2, G.Adj u v

lemma VS_valid {n : ℕ} {G : SimpleGraph (Fin n)} {steps : List (Finset (Fin n) × Finset (Fin n))}
    (h : VS G steps) : Valid steps :=
  fun k hk => ⟨(h k hk).1, (h k hk).2.1, (h k hk).2.2.1⟩

lemma final_parts {n : ℕ} {G : SimpleGraph (Fin n)} {steps : List (Finset (Fin n) × Finset (Fin n))}
    (h : VS G steps) : IsPart (contrParts steps) ∧ (contrParts steps).card + steps.length = n := by
  have hI := inv (VS_valid h) steps.length le_rfl
  have hP : PP steps steps.length = contrParts steps := by simp [PP]
  rwa [hP] at hI

lemma exists_VS {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected) :
    ∀ k, k + 1 ≤ n → ∃ steps : List (Finset (Fin n) × Finset (Fin n)), steps.length = k ∧ VS G steps := by
  intro k
  induction k with
  | zero => intro _; exact ⟨[], rfl, fun k hk => absurd hk (by simp)⟩
  | succ k ih =>
    intro hk
    obtain ⟨steps, hlen, hvs⟩ := ih (by omega)
    have hI := final_parts hvs
    have hc : 1 < (contrParts steps).card := by have := hI.2; omega
    obtain ⟨X, hX⟩ := Finset.card_pos.1 (by omega : 0 < (contrParts steps).card)
    obtain ⟨Y, hY, hYX⟩ := Finset.exists_mem_ne hc X
    obtain ⟨u, hu⟩ := hI.1.ne X hX
    obtain ⟨v, hv'⟩ := hI.1.ne Y hY
    have hvX : v ∉ X := fun h => Finset.disjoint_left.1 (hI.1.disj Y hY X hX hYX) hv' h
    obtain ⟨p⟩ := hG.preconnected u v
    obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (↑X : Set (Fin n))
      (by simpa using hu) (by simpa using hvX)
    obtain ⟨Z, hZ, hbZ⟩ := hI.1.cover d.toProd.2
    have hZX : X ≠ Z := by
      rintro rfl; exact hd2 (by simpa using hbZ)
    refine ⟨steps ++ [(X, Z)], by simp [hlen], ?_⟩
    intro k' hk'
    simp only [List.length_append, List.length_singleton] at hk'
    rcases Nat.lt_or_ge k' steps.length with h | h
    · rw [List.getElem_append_left h, List.take_append_of_le_length h.le]
      exact hvs k' h
    · have he : k' = steps.length := by omega
      subst he
      rw [List.getElem_concat_length rfl, List.take_append_of_le_length le_rfl, List.take_length]
      exact ⟨hX, hZ, hZX, d.toProd.1, by simpa using hd1, d.toProd.2, hbZ, d.adj⟩

lemma exists_cs {n : ℕ} {G : SimpleGraph (Fin n)} (hG : G.Connected) (hn : 1 ≤ n) :
    ∃ steps, IsContractionSeq G steps := by
  obtain ⟨steps, hlen, hvs⟩ := exists_VS hG (n - 1) (by omega)
  refine ⟨steps, hvs, ?_⟩
  have hI := final_parts hvs
  have h1 : (contrParts steps).card = 1 := by have := hI.2; omega
  intro S hS u _ v _
  obtain ⟨X, hX, hvX⟩ := hI.1.cover v
  obtain ⟨W, hW⟩ := Finset.card_eq_one.1 h1
  rw [hW, Finset.mem_singleton] at hS hX
  rw [hS, ← hX]; exact hvX

lemma cut_univ {n : ℕ} (G : SimpleGraph (Fin n)) : (cut G Finset.univ).card = 0 := by
  unfold cut
  simp

/-- The one-step learning sequence `S_1 = F_1 = V`, `I_1 = ∅`. -/
def oneStep (n : ℕ) (hn : 1 ≤ n) : LearningSequence n :=
  LearningSequence.mk 1 one_pos (fun _ => Finset.univ) (fun _ => ∅) (fun _ => Finset.univ)
    (fun _ => Finset.univ_nonempty_iff.2 ⟨⟨0, by omega⟩⟩)
    (fun _ j hj => absurd hj (Finset.notMem_empty j))
    (fun _ => by simp)
    (fun _ j hj => absurd hj (Finset.notMem_empty j))
    (fun _ j hj => absurd hj (Finset.notMem_empty j))
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun j hj => absurd (by have := j.2; omega) hj)
    (fun _ => Finset.notMem_empty _)
    rfl

lemma lc_le_n {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n)) (χ : ℕ) (hn : 1 ≤ n) :
    lcGraph d G χ ≤ n := by
  have h : lcSeq d (oneStep n hn) (rr G χ (oneStep n hn)) = n := by
    unfold lcSeq aR rr
    have : ∀ i : Fin (oneStep n hn).L, ((oneStep n hn).F i).card +
        ∑ j ∈ (oneStep n hn).I i, Nat.clog d (χ ^ (cut G ((oneStep n hn).S j)).card) +
        Nat.clog d (χ ^ (cut G ((oneStep n hn).S i)).card) = n := by
      intro i
      show (Finset.univ : Finset (Fin n)).card + ∑ j ∈ (∅ : Finset (Fin 1)), _ +
        Nat.clog d (χ ^ (cut G Finset.univ).card) = n
      rw [cut_univ]; simp
    rw [Finset.sup_congr rfl (fun i _ => this i)]
    exact Finset.sup_const ⟨(⟨0, one_pos⟩ : Fin 1), Finset.mem_univ _⟩ n
  calc lcGraph d G χ ≤ lcSeq d (oneStep n hn) (rr G χ (oneStep n hn)) :=
        Nat.sInf_le ⟨oneStep n hn, rfl⟩
    _ = n := h

theorem cor_core : ∀ (n d χ : ℕ) (G : SimpleGraph (Fin n)), G.Connected → 2 ≤ n → 2 ≤ d → 1 ≤ χ →
    lcGraph d G χ ≤ min n (3 * max 1 (Nat.clog d (χ ^ cc G))) := by
  intro n d χ G hG hn hd hχ
  refine le_min (lc_le_n d G χ (by omega)) ?_
  obtain ⟨steps0, hs0⟩ := exists_cs hG (by omega)
  have hne : {c | ∃ steps, IsContractionSeq G steps ∧ contrComplexity G steps = c}.Nonempty :=
    ⟨_, steps0, hs0, rfl⟩
  obtain ⟨steps, hs, hcc⟩ := Nat.sInf_mem hne
  obtain ⟨Ls, -, hIF, hcut⟩ := lemma_5_5_core hG hn steps hs
  set Q := max 1 (Nat.clog d (χ ^ cc G)) with hQ
  have hq : ∀ i, Nat.clog d (rr G χ Ls i) ≤ Q := by
    intro i
    refine le_trans (Nat.clog_mono_right d (pow_le_pow_right₀ hχ ?_)) (le_max_right _ _)
    have := hcut i
    unfold cc
    rw [← hcc]; exact this
  have hQ1 : 1 ≤ Q := le_max_left _ _
  have hle : lcSeq d Ls (rr G χ Ls) ≤ 3 * Q := by
    unfold lcSeq aR
    apply Finset.sup_le
    intro i _
    have h1 : ∑ j ∈ Ls.I i, Nat.clog d (rr G χ Ls j) ≤ (Ls.I i).card * Q := by
      have := Finset.sum_le_card_nsmul (Ls.I i) (fun j => Nat.clog d (rr G χ Ls j)) Q
        (fun j _ => hq j)
      simpa using this
    have h2 : (Ls.F i).card ≤ (Ls.F i).card * Q := Nat.le_mul_of_pos_right _ hQ1
    have h3 := hq i
    have h4 := hIF i
    have h5 : (Ls.I i).card * Q + (Ls.F i).card * Q = 2 * Q := by
      rw [← Nat.add_mul, h4]
    omega
  exact le_trans (Nat.sInf_le ⟨Ls, rfl⟩) hle

end AgnosticTNS.Aux.S5L

open AgnosticTNS AgnosticTNS.Supplement

theorem solution : ∀ (n d χ : ℕ) (G : SimpleGraph (Fin n)), G.Connected → 2 ≤ n → 2 ≤ d → 1 ≤ χ →
      lcGraph d G χ ≤ min n (3 * max 1 (Nat.clog d (χ ^ cc G))) :=
  AgnosticTNS.Aux.S5L.cor_core
