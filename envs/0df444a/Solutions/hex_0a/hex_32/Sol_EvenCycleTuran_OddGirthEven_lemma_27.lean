-- Prove2me | solution 1 for EvenCycleTuran.OddGirthEven.lemma_27
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T14:24:57.605174+00:00
-- url     : https://prove2.me/submissions/019841bf-f63c-4275-9b1f-d09b806851d8

import Mathlib
import Definitions.hex_01.hex_23.Def_EvenCycleTuran_OddGirthEven_Setting

open Finset

namespace OddGirthEvenL27Aux

variable {V : Type*} (G : SimpleGraph V)

/-- Ordered adjacent pairs inside `S`. -/
def D [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) : ℕ := ((S ×ˢ S).filter (fun x => G.Adj x.1 x.2)).card

lemma D_erase_le [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) (v : V) :
    D G S ≤ D G (S.erase v) + 2 * (S.filter (G.Adj v)).card := by
  unfold D
  have hsub : (S ×ˢ S).filter (fun x => G.Adj x.1 x.2) ⊆
      ((S.erase v ×ˢ S.erase v).filter (fun x => G.Adj x.1 x.2) ∪
        (S.filter (G.Adj v)).image (fun b => (v, b))) ∪
        (S.filter (G.Adj v)).image (fun a => (a, v)) := by
    rintro ⟨a, b⟩ h
    simp only [mem_filter, mem_product] at h
    obtain ⟨⟨ha, hb⟩, hab⟩ := h
    by_cases hav : a = v
    · subst hav
      simp [hb, hab]
    by_cases hbv : b = v
    · subst hbv
      simp [ha, hab.symm]
    simp [ha, hb, hab, hav, hbv]
  refine (card_le_card hsub).trans ?_
  refine (card_union_le _ _).trans ?_
  have h1 := card_union_le ((S.erase v ×ˢ S.erase v).filter (fun x => G.Adj x.1 x.2))
    ((S.filter (G.Adj v)).image (fun b => (v, b)))
  have h2 := card_image_le (s := S.filter (G.Adj v)) (f := fun b => (v, b))
  have h3 := card_image_le (s := S.filter (G.Adj v)) (f := fun a => (a, v))
  omega

lemma snoc_path {k : ℕ} (f : Fin (k + 1) → V) (hf : Function.Injective f)
    (hadj : ∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ)) (w : V)
    (hw : w ∉ Set.range f) (hlast : G.Adj (f (Fin.last k)) w) :
    Function.Injective (Fin.snoc (α := fun _ => V) f w) ∧
    (∀ i : Fin (k + 1), G.Adj (Fin.snoc (α := fun _ => V) f w i.castSucc)
      (Fin.snoc (α := fun _ => V) f w i.succ)) ∧
    Fin.snoc (α := fun _ => V) f w 0 = f 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact absurd ⟨j, hij.symm⟩ hw
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact absurd ⟨i, hij⟩ hw
      | cast j =>
        simp only [Fin.snoc_castSucc] at hij
        rw [hf hij]
  · intro i
    induction i using Fin.lastCases with
    | last =>
      simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last] using hlast
    | cast i =>
      rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
      exact hadj i
  · exact Fin.snoc_castSucc (α := fun _ => V) (p := f) (x := w) (i := 0)

lemma greedy_path [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) (m : ℕ) (hdeg : ∀ v ∈ S, m + 1 ≤ (S.filter (G.Adj v)).card)
    (v₀ : V) (hv₀ : v₀ ∈ S) :
    ∀ k, k < m → ∃ f : Fin (k + 1) → V, Function.Injective f ∧ f 0 = v₀ ∧ (∀ i, f i ∈ S) ∧
      ∀ i : Fin k, G.Adj (f i.castSucc) (f i.succ) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ => v₀, fun i j _ => Fin.ext (by have := i.2; have := j.2; omega), rfl, fun _ => hv₀, ?_⟩
    intro i; exact i.elim0
  | succ k ih =>
    intro hk
    obtain ⟨f, hf, h0, hS, hadj⟩ := ih (by omega)
    have hcard : (univ.image f).card < (S.filter (G.Adj (f (Fin.last k)))).card := by
      have := card_image_le (s := (univ : Finset (Fin (k + 1)))) (f := f)
      have := hdeg _ (hS (Fin.last k))
      simp only [card_univ, Fintype.card_fin] at *
      omega
    obtain ⟨w, hwN, hwf⟩ := exists_mem_notMem_of_card_lt_card hcard
    simp only [mem_filter] at hwN
    have hw : w ∉ Set.range f := by
      rintro ⟨i, rfl⟩; exact hwf (mem_image_of_mem f (mem_univ i))
    obtain ⟨hinj, hadj', h0'⟩ := snoc_path G f hf hadj w hw hwN.2
    refine ⟨_, hinj, h0'.trans h0, ?_, hadj'⟩
    intro i
    induction i using Fin.lastCases with
    | last => simpa using hwN.1
    | cast i => simpa using hS i

end OddGirthEvenL27Aux

open OddGirthEvenL27Aux in
theorem solution {V : Type*} [Fintype V] (G : SimpleGraph V)
    (m s : ℕ) (hm : 0 < m) (part : V → Fin (s + 1))
    (hP3 : ∀ a b c : V, a ≠ b → part a = part b →
      part a ≠ Fin.last s → G.Adj a c → G.Adj c b → False)
    (hPath : ∀ p : Fin (m + 1) ↪ V,
      (∀ i : Fin m, G.Adj (p i.castSucc) (p i.succ)) →
      part (p 0) = part (p (Fin.last m)))
    (hIndependent : ∀ a b : V, part a = Fin.last s → part b = Fin.last s →
      ¬ G.Adj a b) :
    (by classical exact G.edgeFinset.card) ≤ m * Fintype.card V := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  -- no nonempty set has all inner degrees ≥ m + 1
  have key : ∀ S : Finset V, S.Nonempty →
      ∃ v ∈ S, (S.filter (G.Adj v)).card ≤ n + 1 := by
    intro S hS
    by_contra hcon
    push Not at hcon
    have hdeg : ∀ v ∈ S, n + 1 + 1 ≤ (S.filter (G.Adj v)).card := fun v hv => hcon v hv
    obtain ⟨x, hx⟩ := hS
    obtain ⟨v₀, hv₀, hpart⟩ : ∃ v₀ ∈ S, part v₀ ≠ Fin.last s := by
      by_cases hxp : part x = Fin.last s
      · obtain ⟨y, hy⟩ : (S.filter (G.Adj x)).Nonempty := by
          rw [← card_pos]; have := hdeg x hx; omega
        rw [mem_filter] at hy
        exact ⟨y, hy.1, fun hyp => hIndependent x y hxp hyp hy.2⟩
      · exact ⟨x, hx, hxp⟩
    obtain ⟨f, hf, h0, hS, hadj⟩ := greedy_path G S (n + 1) hdeg v₀ hv₀ n (by omega)
    set u := f (Fin.last n)
    have hu : u ∉ S.filter (G.Adj u) := by simp
    have hT1 : ((univ.image f).erase u).card < (S.filter (G.Adj u)).card := by
      have hc : ((univ.image f).erase u).card ≤ n := by
        have hc0 : (univ.image f).card ≤ n + 1 := card_image_le.trans (by simp)
        rw [card_erase_of_mem (mem_image_of_mem f (mem_univ (Fin.last n)))]
        omega
      have := hdeg u (hS _)
      omega
    obtain ⟨w₁, hw₁N, hw₁T⟩ := exists_mem_notMem_of_card_lt_card hT1
    have hT2 : (insert w₁ ((univ.image f).erase u)).card < (S.filter (G.Adj u)).card := by
      have := card_insert_le w₁ ((univ.image f).erase u)
      have hc : ((univ.image f).erase u).card ≤ n := by
        have hc0 : (univ.image f).card ≤ n + 1 := card_image_le.trans (by simp)
        rw [card_erase_of_mem (mem_image_of_mem f (mem_univ (Fin.last n)))]
        omega
      have := hdeg u (hS _)
      omega
    obtain ⟨w₂, hw₂N, hw₂T⟩ := exists_mem_notMem_of_card_lt_card hT2
    have offpath : ∀ w ∈ S.filter (G.Adj u), w ∉ (univ.image f).erase u → w ∉ Set.range f := by
      rintro w hwN hwT ⟨i, rfl⟩
      have hne : f i ≠ u := fun h => hu (h ▸ hwN)
      exact hwT (mem_erase.2 ⟨hne, mem_image_of_mem f (mem_univ i)⟩)
    have hw₁ := offpath w₁ hw₁N hw₁T
    have hw₂ := offpath w₂ hw₂N (fun h => hw₂T (mem_insert_of_mem h))
    have hne : w₁ ≠ w₂ := fun h => hw₂T (h ▸ mem_insert_self _ _)
    rw [mem_filter] at hw₁N hw₂N
    have endpoint : ∀ w, w ∉ Set.range f → G.Adj u w → part w = part v₀ := by
      intro w hw hadjw
      obtain ⟨hinj, hadj', h0'⟩ := snoc_path G f hf hadj w hw hadjw
      have := hPath ⟨_, hinj⟩ hadj'
      simp only [Function.Embedding.coeFn_mk, Fin.snoc_last] at this
      rw [← this, h0', h0]
    have e₁ := endpoint w₁ hw₁ hw₁N.2
    have e₂ := endpoint w₂ hw₂ hw₂N.2
    exact hP3 w₁ w₂ u hne (e₁.trans e₂.symm) (e₁ ▸ hpart) hw₁N.2.symm hw₂N.2
  have bound : ∀ S : Finset V, D G S ≤ 2 * (n + 1) * S.card := by
    intro S
    induction S using Finset.strongInduction with
    | H S ih =>
      rcases S.eq_empty_or_nonempty with hS | hS
      · subst hS; simp [D]
      obtain ⟨v, hv, hdv⟩ := key S hS
      have h1 := D_erase_le G S v
      have h2 := ih (S.erase v) (erase_ssubset hv)
      have h3 := card_erase_of_mem hv
      have h4 : 1 ≤ S.card := card_pos.2 hS
      rw [h3] at h2
      have : 2 * (n + 1) * (S.card - 1) + 2 * (n + 1) = 2 * (n + 1) * S.card := by
        rw [← Nat.mul_succ]; congr 1; omega
      omega
  have hD : D G univ = 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges, D, card_filter, sum_product]
    refine sum_congr rfl fun a _ => ?_
    rw [← card_filter, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  have := bound univ
  rw [hD, card_univ] at this
  convert (show G.edgeFinset.card ≤ (n + 1) * Fintype.card V by nlinarith)
