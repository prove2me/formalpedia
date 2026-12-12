-- Prove2me | solution 1 for MinSharing.pairCode_cover
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T01:21:33.276221+00:00
-- url     : https://prove2.me/submissions/8e96e3ff-cbb8-4080-b34e-ad11589e2b88

import Definitions.hex_68.hex_8f.Def_MinSharing_PairCode
import Theorems.hex_a0.hex_2c.Thm_MinSharing_lemma_2_3

set_option autoImplicit false
open CompetitiveChores.RichFamily MinSharing MinSharing.PairCode
namespace PairCoverage
private theorem anchor_exists {m : ℕ} (hm : 1 ≤ m) (v u : Fin m → ℝ)
    (s : ℝ) (hs : 0 < s) :
    ∃ o : Fin m, let t := if 0 < v o / u o then v o / u o else 1
                 0 < t ∧ ∀ j, (s * u j ≤ v j → t * u j ≤ v j) ∧
                   (v j ≤ s * u j → v j ≤ t * u j) := by
  let T := fun o => if 0 < v o / u o then v o / u o else 1
  have pick : ∃ o, 0 < T o ∧ ∀ j, 0 < v j / u j →
      (s ≤ v j / u j → T o ≤ v j / u j) ∧
      (v j / u j ≤ s → v j / u j ≤ T o) := by
    let A := Finset.univ.filter (fun j => s ≤ v j / u j)
    by_cases hA : A.Nonempty
    · obtain ⟨o,ho,hmin⟩ := Finset.exists_min_image A (fun j => v j / u j) hA
      have hlo : s ≤ v o / u o := (Finset.mem_filter.mp ho).2
      have hp := hs.trans_le hlo
      refine ⟨o, ?_⟩
      simp only [T, if_pos hp]
      exact ⟨hp, fun j _ => ⟨fun hj => hmin j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩),
        fun hj => hj.trans hlo⟩⟩
    let B := Finset.univ.filter (fun j => 0 < v j / u j)
    by_cases hB : B.Nonempty
    · obtain ⟨o,ho,hmax⟩ := Finset.exists_max_image B (fun j => v j / u j) hB
      have hp : 0 < v o / u o := (Finset.mem_filter.mp ho).2
      refine ⟨o, ?_⟩
      simp only [T, if_pos hp]
      exact ⟨hp, fun j hj => ⟨fun h => False.elim
        (hA ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩),
        fun _ => hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)⟩⟩
    refine ⟨⟨0,hm⟩, ?_, fun j hj => False.elim
      (hB ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩)⟩
    unfold T
    split <;> first | assumption | norm_num
  obtain ⟨o,ht,h⟩ := pick
  refine ⟨o,ht,?_⟩
  intro j
  have left (hl : s ≤ v j / u j) : T o ≤ v j / u j := (h j (hs.trans_le hl)).1 hl
  have right (hr : v j / u j ≤ s) : v j / u j ≤ T o := by
    rcases lt_or_ge 0 (v j / u j) with hp|hp
    · exact (h j hp).2 hr
    · exact hp.trans ht.le
  rcases lt_trichotomy (u j) 0 with hn|hz|hp
  · exact ⟨fun h1 => (div_le_iff_of_neg hn).mp (right ((div_le_iff_of_neg hn).mpr h1)),
      fun h2 => (le_div_iff_of_neg hn).mp (left ((le_div_iff_of_neg hn).mpr h2))⟩
  · simp [hz]
  · exact ⟨fun h1 => (le_div_iff₀ hp).mp (left ((le_div_iff₀ hp).mpr h1)),
      fun h2 => (div_le_iff₀ hp).mp (right ((div_le_iff₀ hp).mpr h2))⟩

variable {n m : ℕ}

private def rule (l r x : ℝ) : Prop :=
  (0 < l → x < 1 ∨ 2 ≤ x) ∧ (0 < r → 1 ≤ x) ∧
  (¬0 < l → 0 < r → ¬(x < 1 ∨ 2 ≤ x)) ∧ (¬0 < r → 0 < l → ¬1 ≤ x)

private theorem oneDigit (l r c : ℝ) (hc : 0 ≤ c) (hc' : c < 1) :
    ∃ d : ℕ, d < 3 ∧
      shift (((d : ℝ)+c)/3) = c ∧ rule l r (3 * (((d : ℝ)+c)/3)) := by
  by_cases hl : 0 < l
  · by_cases hr : 0 < r
    · refine ⟨2, by decide, ?_, ?_⟩
      · unfold shift
        push_cast
        split_ifs <;> linarith
      · simp only [rule, hl, hr, Nat.cast_ofNat]
        grind
    · refine ⟨0, by decide, ?_, ?_⟩
      · unfold shift
        push_cast
        split_ifs <;> linarith
      · simp only [rule, hl, hr, Nat.cast_zero]
        grind
  · refine ⟨1, by decide, ?_, ?_⟩
    · unfold shift
      push_cast
      split_ifs <;> linarith
    · simp only [rule, hl, Nat.cast_one]
      grind

private noncomputable def ties (v : Fin n → Fin m → ℝ) (p : Pair n) (t : ℝ) (j : ℕ) :=
  Finset.univ.filter (fun o : Fin m => o.val < j ∧ v p.val.1 o = t * v p.val.2 o)

private theorem encodePrefix (v y : Fin n → Fin m → ℝ) (p : Pair n) (t : ℝ)
    (j : ℕ) (hj : j ≤ m) (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1) :
    ∃ k : ℕ, k < 3 ^ (ties v p t j).card ∧
      let u := ((k : ℝ) + c) / 3 ^ (ties v p t j).card
      tail v p t u j = c ∧ ∀ o ∈ ties v p t j,
        rule (y p.val.1 o) (y p.val.2 o) (3 * tail v p t u o.val) := by
  induction j generalizing c with
  | zero =>
    refine ⟨0,by positivity,?_⟩
    simp [ties,tail]
  | succ j ih =>
    have h : j < m := hj
    let q : Fin m := ⟨j,h⟩
    by_cases eq : v p.val.1 q = t * v p.val.2 q
    · have e : ties v p t (j+1) = insert q (ties v p t j) := by
        ext o
        simp only [ties,Finset.mem_filter,Finset.mem_univ,true_and, Finset.mem_insert]
        by_cases he : o = q
        · subst o; simp [q, show v p.val.1 ⟨j,h⟩ = t * v p.val.2 ⟨j,h⟩ from eq]
        · have ne : o.val ≠ j := fun hh => he (Fin.ext hh)
          rw [or_iff_right he, show (o.val < j+1) = (o.val < j) by apply propext; omega]
      have nq : q ∉ ties v p t j := by simp [ties,q]
      obtain ⟨d,hd,hshift,hr⟩ := oneDigit (y p.val.1 q) (y p.val.2 q) c hc hc'
      have hd' : (d : ℝ) ≤ 2 := by exact_mod_cast (show d ≤ 2 by omega)
      obtain ⟨k,hk,ht,ho⟩ := ih h.le (((d:ℝ)+c)/3) (by positivity) (by linarith)
      rw [e,Finset.card_insert_of_notMem nq,pow_succ]
      refine ⟨3*k+d,by omega,?_⟩
      dsimp only
      rw [pow_succ, show ((↑(3*k+d : ℕ) : ℝ) + c) / (3 ^ (ties v p t j).card * 3) =
        ((k : ℝ) + ((d:ℝ) + c) / 3) / 3 ^ (ties v p t j).card by
          push_cast
          field_simp
          <;> ring]
      constructor
      · rw [tail,ht]
        simp only [dif_pos h, if_pos (show v p.val.1 ⟨j,h⟩ = t * v p.val.2 ⟨j,h⟩ from eq)]
        exact hshift
      · intro o hmem
        rcases Finset.mem_insert.mp hmem with rfl|ho'
        · simpa only [show q.val = j from rfl,ht] using hr
        · exact ho _ ho'
    · have e : ties v p t (j+1) = ties v p t j := by
        ext o
        simp only [ties,Finset.mem_filter,Finset.mem_univ,true_and]
        by_cases he : o = q
        · subst o; simp [eq]
        · have ne : o.val ≠ j := fun hh => he (Fin.ext hh)
          rw [show (o.val < j+1) = (o.val < j) by apply propext; omega]
      obtain ⟨k,hk,ht,ho⟩ := ih h.le c hc hc'
      rw [e]
      refine ⟨k,hk,?_,ho⟩
      rw [tail,ht]
      simp [h,show v p.val.1 ⟨j,h⟩ ≠ t * v p.val.2 ⟨j,h⟩ from eq]

private theorem choosePair (hm : 1 ≤ m) (v y : Fin n → Fin m → ℝ)
    (w : Fin n → ℝ) (hw : ∀ i, 0 < w i)
    (hmax : ∀ i j o, 0 < y i o → w j * v j o ≤ w i * v i o)
    (p : Pair n) :
    ∃ (a : Fin m) (k : ℕ), k < count v p a ∧
      let M := permits v p (threshold v p a) ((k : ℝ) / (count v p a : ℝ))
      ∀ o, (0 < y p.val.1 o → M p.val.1 o) ∧
           (0 < y p.val.2 o → M p.val.2 o) ∧
           (¬0 < y p.val.1 o → 0 < y p.val.2 o → ¬ M p.val.1 o) ∧
           (¬0 < y p.val.2 o → 0 < y p.val.1 o → ¬ M p.val.2 o) := by
  let l := p.val.1
  let r := p.val.2
  have ne : l ≠ r := p.property.ne
  obtain ⟨a,_,ha⟩ := anchor_exists hm (v l) (v r) (w r / w l) (div_pos (hw r) (hw l))
  let t := threshold v p a
  have left (o) (h : 0 < y l o) : t * v r o ≤ v l o := by
    apply (ha o).1
    rw [div_mul_eq_mul_div, div_le_iff₀ (hw l),mul_comm (v l o)]
    exact hmax _ _ _ h
  have right (o) (h : 0 < y r o) : v l o ≤ t * v r o := by
    apply (ha o).2
    rw [div_mul_eq_mul_div, le_div_iff₀ (hw l),mul_comm (v l o)]
    exact hmax _ _ _ h
  have e : count v p a = 3 ^ (ties v p t m).card := by
    simp [count,proportionalCount,ties,t]
  obtain ⟨k,hk,_,hd⟩ := encodePrefix v y p t m le_rfl 0 le_rfl zero_lt_one
  let c := (k : ℝ) / (count v p a : ℝ)
  have digit (o) (ho : v l o = t * v r o) :
      rule (y l o) (y r o) (3 * tail v p t c o.val) := by
    have hm' : o ∈ ties v p t m :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,o.isLt,ho⟩
    simpa only [c, e, Nat.cast_pow, Nat.cast_ofNat, add_zero] using hd o hm'
  refine ⟨a,k,by rw [e]; exact hk,?_⟩
  dsimp only
  intro o
  change (0 < y l o → permits v p t c l o) ∧ (0 < y r o → permits v p t c r o) ∧
    (¬0 < y l o → 0 < y r o → ¬ permits v p t c l o) ∧
    (¬0 < y r o → 0 < y l o → ¬ permits v p t c r o)
  refine ⟨fun h => ⟨fun _ => ?_,fun he => (ne he).elim⟩,
    fun h => ⟨fun he => (ne he.symm).elim,fun _ => ?_⟩,?_,?_⟩
  · rcases (left o h).lt_or_eq with lt|eq
    · exact Or.inl lt
    · exact Or.inr ⟨eq.symm,(digit o eq.symm).1 h⟩
  · rcases (right o h).lt_or_eq with lt|eq
    · exact Or.inl lt
    · exact Or.inr ⟨eq,(digit o eq).2.1 h⟩
  · intro h h' hp
    rcases hp.1 rfl with lt|⟨eq,he⟩
    · exact lt.not_ge (right o h')
    · exact (digit o eq).2.2.1 h h' he
  · intro h h' hp
    rcases hp.2 rfl with lt|⟨eq,he⟩
    · exact lt.not_ge (left o h')
    · exact (digit o eq).2.2.2 h h' he

end PairCoverage

theorem solution {n m : ℕ} (hm : 1 ≤ m) (v y : Fin n → Fin m → ℝ)
    (hy : IsParetoOptimal v y) :
    ∃ (a : Pair n → Fin m) (k : Pair n → ℕ), (∀ p, k p < count v p (a p)) ∧
      ∀ i j, 0 < y i j ↔ allows v a (fun p => (k p : ℝ) / (count v p (a p) : ℝ)) i j := by
  obtain ⟨w,hw,hmax⟩ := (lemma_2_3 v y hy.1).mp hy
  choose a k hk h using PairCoverage.choosePair hm v y w hw hmax
  refine ⟨a,k,hk,?_⟩
  intro i o
  constructor
  · intro hi p
    by_cases h1 : i = p.val.1
    · subst i
      exact (h p o).1 hi
    by_cases h2 : i = p.val.2
    · subst i
      exact (h p o).2.1 hi
    exact ⟨fun e => (h1 e).elim, fun e => (h2 e).elim⟩
  · intro hall
    by_contra hi
    have pos : ∃ j, 0 < y j o := by
      by_contra! hn
      have h0 : ∀ j, y j o = 0 := fun j => le_antisymm (hn j) (hy.1.1 j o)
      simpa [h0] using hy.1.2 o
    obtain ⟨j,hj⟩ := pos
    rcases lt_trichotomy i j with lt|eq|gt
    · let p : Pair n := ⟨(i,j),lt⟩
      exact (h p o).2.2.1 hi hj (hall p)
    · exact hi (eq.symm ▸ hj)
    · let p : Pair n := ⟨(j,i),gt⟩
      exact (h p o).2.2.2 hi hj (hall p)
