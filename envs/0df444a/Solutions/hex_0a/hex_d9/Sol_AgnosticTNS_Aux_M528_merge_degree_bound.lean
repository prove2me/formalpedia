-- Prove2me | solution 1 for AgnosticTNS.Aux.M528.merge_degree_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:32:29.853223+00:00
-- url     : https://prove2.me/submissions/f108d00a-e2b8-47a6-8fc3-f1fb2bc8462c

import Mathlib
import Definitions.hex_03.hex_17.Def_AgnosticTNS_Supplement_cc
import Definitions.hex_fe.hex_f8.Def_AgnosticTNS_Supplement_IsContractionSeq
import Definitions.hex_6f.hex_8b.Def_AgnosticTNS_Supplement_contrComplexity
import Definitions.hex_ee.hex_c1.Def_AgnosticTNS_cut
open AgnosticTNS AgnosticTNS.Supplement
namespace AgnosticTNS.Aux.M528pf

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
lemma le_foldr_max : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.foldr max 0
  | [], x, hx => by simp at hx
  | a :: l, x, hx => by
    simp only [List.mem_cons] at hx
    simp only [List.foldr_cons]
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact (le_foldr_max l x hx).trans (le_max_right _ _)


section Seq
variable {steps : List (Finset (Fin n) × Finset (Fin n))}

/-- edges joining `A` and `B` -/
noncomputable def between (G : SimpleGraph (Fin n)) (A B : Finset (Fin n)) : Finset G.edgeSet := by
  classical
  exact Finset.univ.filter fun e => ∃ u ∈ A, ∃ v ∈ B, e.1 = s(u, v)

lemma step_cut_le (G : SimpleGraph (Fin n)) {k : ℕ} (hk : k < steps.length) :
    (cut G (steps[k].1 ∪ steps[k].2)).card ≤ contrComplexity G steps := by
  unfold contrComplexity
  apply le_foldr_max
  rw [List.mem_map]
  exact ⟨steps[k], List.getElem_mem hk, rfl⟩

lemma part_cut_le (G : SimpleGraph (Fin n)) (hv : Valid steps) {k : ℕ} (hk : k < steps.length)
    {X : Finset (Fin n)} (hX : X ∈ PP steps k) (h1 : X.card ≠ 1) :
    (cut G X).card ≤ contrComplexity G steps := by
  rcases origin hv k hk.le X hX with h | ⟨j, hj, rfl⟩
  · exact absurd h h1
  · have hj' : j < steps.length := by omega
    unfold sS sA sB; rw [getD_eq hj']
    exact step_cut_le G hj'

lemma between_sub_left (G : SimpleGraph (Fin n)) {A B : Finset (Fin n)} (hAB : Disjoint A B) :
    between G A B ⊆ cut G A := by
  classical
  intro e he
  unfold between at he; unfold cut
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  obtain ⟨u, hu, v, hv, h⟩ := he
  exact ⟨u, hu, v, Finset.disjoint_right.1 hAB hv, h⟩

lemma between_sub_right (G : SimpleGraph (Fin n)) {A B : Finset (Fin n)} (hAB : Disjoint A B) :
    between G A B ⊆ cut G B := by
  classical
  intro e he
  unfold between at he; unfold cut
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
  obtain ⟨u, hu, v, hv, h⟩ := he
  exact ⟨v, hv, u, Finset.disjoint_left.1 hAB hu, by rw [h, Sym2.eq_swap]⟩

lemma between_singletons (G : SimpleGraph (Fin n)) {A B : Finset (Fin n)} (hA : A.card = 1)
    (hB : B.card = 1) : (between G A B).card ≤ 1 := by
  classical
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hA
  obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 hB
  rw [Finset.card_le_one]
  intro e1 h1 e2 h2
  unfold between at h1 h2
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at h1 h2
  obtain ⟨u, rfl, v, rfl, h1⟩ := h1
  obtain ⟨u', rfl, v', rfl, h2⟩ := h2
  exact Subtype.ext (h1.trans h2.symm)

theorem merge_bound (G : SimpleGraph (Fin n)) (hs : IsContractionSeq G steps)
    (k : ℕ) (hk : k < steps.length) :
    (cut G (steps[k].1 ∪ steps[k].2)).card ≤ contrComplexity G steps ∧
    (between G steps[k].1 steps[k].2).card ≤ max (contrComplexity G steps) 1 ∧
    (cut G (steps[k].1 ∪ steps[k].2)).card + (between G steps[k].1 steps[k].2).card ≤
      2 * contrComplexity G steps + 1 := by
  have hv : Valid steps := fun k hk => ⟨(hs.1 k hk).1, (hs.1 k hk).2.1, (hs.1 k hk).2.2.1⟩
  have hA : steps[k].1 ∈ PP steps k := (hs.1 k hk).1
  have hB : steps[k].2 ∈ PP steps k := (hs.1 k hk).2.1
  have hne : steps[k].1 ≠ steps[k].2 := (hs.1 k hk).2.2.1
  have hP := (inv hv k hk.le).1
  have hdisj : Disjoint steps[k].1 steps[k].2 := hP.disj _ hA _ hB hne
  have h1 := step_cut_le G hk
  set C := contrComplexity G steps
  have h2 : (between G steps[k].1 steps[k].2).card ≤ max C 1 := by
    by_cases ha : steps[k].1.card = 1
    · by_cases hb : steps[k].2.card = 1
      · exact (between_singletons G ha hb).trans (le_max_right _ _)
      · exact ((Finset.card_le_card (between_sub_right G hdisj)).trans
          (part_cut_le G hv hk hB hb)).trans (le_max_left _ _)
    · exact ((Finset.card_le_card (between_sub_left G hdisj)).trans
          (part_cut_le G hv hk hA ha)).trans (le_max_left _ _)
  refine ⟨h1, h2, ?_⟩
  rcases Nat.eq_zero_or_pos C with h0 | h0
  · rw [h0] at h1 h2 ⊢; simp at h2; omega
  · rw [max_eq_left h0] at h2; omega

end Seq
end AgnosticTNS.Aux.M528pf

open Classical
open AgnosticTNS AgnosticTNS.Supplement AgnosticTNS.Aux.M528pf in
theorem solution {n : ℕ} (G : SimpleGraph (Fin n)) (steps : List (Finset (Fin n) × Finset (Fin n)))
    (hs : IsContractionSeq G steps) (k : ℕ) (hk : k < steps.length) :
    (cut G (steps[k].1 ∪ steps[k].2)).card ≤ contrComplexity G steps ∧
    ((Finset.univ : Finset G.edgeSet).filter fun e =>
        ∃ u ∈ steps[k].1, ∃ v ∈ steps[k].2, e.1 = s(u, v)).card ≤ max (contrComplexity G steps) 1 ∧
    (cut G (steps[k].1 ∪ steps[k].2)).card + ((Finset.univ : Finset G.edgeSet).filter fun e =>
        ∃ u ∈ steps[k].1, ∃ v ∈ steps[k].2, e.1 = s(u, v)).card ≤ 2 * contrComplexity G steps + 1 := by
  classical
  have := merge_bound G hs k hk
  unfold between at this
  convert this using 3 <;> simp
