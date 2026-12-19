-- Prove2me | solution 1 for CSPSubsample.lemma_5_1
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-19T02:15:18.180438+00:00
-- url     : https://prove2.me/submissions/87a5dd1c-dde1-4abc-bf24-f333e63d5269

import Mathlib
import Definitions.hex_c4.hex_f2.Def_CSPSubsample_Instance
import Definitions.hex_dd.hex_e3.Def_CSPSubsample_valbal

set_option autoImplicit false

open CSPSubsample

namespace P2MHole01_724da03b
/- Membership of `balancedOn`: `w ∈ balancedOn b U` iff `b ∘ w` is injective and every coordinate
   of `w` lies in `U`. -/
theorem balancedOn_mem {n k T : ℕ} (b : Fin n → Fin T) (U : Finset (Fin n)) (w : Fin k ↪ Fin n) :
    w ∈ balancedOn b U ↔ Function.Injective (b ∘ w) ∧ ∀ j, w j ∈ U := by
  simp [balancedOn, Finset.mem_filter, Finset.mem_univ]

/- Membership of `blockCompl`: `i ∈ blockCompl b U t` iff `i ∈ U` and `b i ≠ t`. -/
theorem blockCompl_mem {n T : ℕ} (b : Fin n → Fin T) (U : Finset (Fin n)) (t : Fin T) (i : Fin n) :
    i ∈ blockCompl b U t ↔ i ∈ U ∧ b i ≠ t := by
  simp [blockCompl, Finset.mem_filter, Finset.mem_univ]

/- Membership of `blockPart`: `i ∈ blockPart b U t` iff `i ∈ U` and `b i = t`. -/
theorem blockPart_mem {n T : ℕ} (b : Fin n → Fin T) (U : Finset (Fin n)) (t : Fin T) (i : Fin n) :
    i ∈ blockPart b U t ↔ i ∈ U ∧ b i = t := by
  simp [blockPart, Finset.mem_filter, Finset.mem_univ]

/- Membership of `balancedThrough`: `w ∈ balancedThrough b U i` iff `w ∈ balancedOn b U` and some
   coordinate of `w` is `i`. -/
theorem balancedThrough_mem {n k T : ℕ} (b : Fin n → Fin T) (U : Finset (Fin n)) (i : Fin n)
    (w : Fin k ↪ Fin n) :
    w ∈ balancedThrough b U i ↔ w ∈ balancedOn b U ∧ ∃ j, w j = i := by
  simp [balancedThrough, Finset.mem_filter]

theorem solution {n k T : ℕ} (b : Fin n → Fin T) (U : Finset (Fin n)) (t : Fin T) :
    balancedOn b U = (balancedOn b (blockCompl b U t) ∪ (blockPart b U t).biUnion
      fun i => balancedThrough b (insert i (blockCompl b U t)) i : Finset (Fin k ↪ Fin n)) := by
  apply Finset.ext
  intro w
  constructor
  · -- LHS → RHS: w is balanced on U, so it is either balanced on U_{-t} or balanced through some
    -- i ∈ U_t (the unique coordinate of w lying in block t).
    intro hw
    rw [balancedOn_mem] at hw
    by_cases hblock : ∃ j : Fin k, b (w j) = t
    · -- Some coordinate of w lies in block t; let j₀ be it and i = w j₀.
      obtain ⟨j₀, hj₀⟩ := hblock
      have hb : w ∈ (blockPart b U t).biUnion
          fun i => balancedThrough b (insert i (blockCompl b U t)) i := by
        rw [Finset.mem_biUnion]
        use w j₀
        constructor
        · rw [blockPart_mem]
          constructor
          · exact (hw.2 j₀)
          · exact hj₀
        · rw [balancedThrough_mem]
          constructor
          · rw [balancedOn_mem]
            constructor
            · exact hw.1
            · intro j
              rw [Finset.mem_insert]
              by_cases hjt : b (w j) = t
              · -- b (w j) = t, so by injectivity of b ∘ w the coordinate j is j₀ and w j = w j₀.
                left
                have hj_eq : j = j₀ := by
                  apply hw.1
                  simp only [Function.comp_apply]
                  rw [hjt, hj₀]
                rw [hj_eq]
              · -- b (w j) ≠ t, so w j ∈ blockCompl b U t.
                right
                rw [blockCompl_mem]
                constructor
                · exact (hw.2 j)
                · exact hjt
          · use j₀
      exact Finset.mem_union.mpr (Or.inr hb)
    · -- No coordinate of w lies in block t, so w is balanced on U_{-t}.
      have ha : w ∈ balancedOn b (blockCompl b U t) := by
        rw [balancedOn_mem]
        constructor
        · exact hw.1
        · intro j
          rw [blockCompl_mem]
          constructor
          · exact (hw.2 j)
          · intro hb_t
            exact hblock ⟨j, hb_t⟩
      exact Finset.mem_union.mpr (Or.inl ha)
  · -- RHS → LHS: each piece of the union is balanced on a subset of U, hence on U.
    intro h
    rw [Finset.mem_union] at h
    rcases h with hA | hB
    · rw [balancedOn_mem] at hA
      rw [balancedOn_mem]
      constructor
      · exact hA.1
      · intro j
        have hj : w j ∈ blockCompl b U t := hA.2 j
        rw [blockCompl_mem] at hj
        exact hj.1
    · rw [Finset.mem_biUnion] at hB
      obtain ⟨i, hi, ht⟩ := hB
      have hiU : i ∈ U := by
        rw [blockPart_mem] at hi
        exact hi.1
      rw [balancedThrough_mem] at ht
      have hbal : w ∈ balancedOn b (insert i (blockCompl b U t)) := ht.1
      rw [balancedOn_mem] at hbal
      rw [balancedOn_mem]
      constructor
      · exact hbal.1
      · intro j
        have hj : w j ∈ insert i (blockCompl b U t) := hbal.2 j
        rw [Finset.mem_insert] at hj
        rcases hj with hij | hcomp
        · -- w j = i and i ∈ U.
          rw [hij]
          exact hiU
        · -- w j ∈ blockCompl b U t ⊆ U.
          rw [blockCompl_mem] at hcomp
          exact hcomp.1
end P2MHole01_724da03b

--riskiest: a balanced constraint on U meets block t in at most one variable; if it meets it
--at i, its other coordinates all lie in U_{-t}, so w ∈ balancedThrough b (insert i U_{-t}) i.
lemma partition_balanced {n k T : ℕ} (b : Fin n → Fin T) (U : Finset (Fin n)) (t : Fin T) :
    balancedOn b U = (balancedOn b (blockCompl b U t) ∪
        (blockPart b U t).biUnion fun i => balancedThrough b (insert i (blockCompl b U t)) i :
      Finset (Fin k ↪ Fin n)) := by
  (first | exact P2MHole01_724da03b.solution b U t | (apply P2MHole01_724da03b.solution <;> assumption))

namespace P2MHole02_69d9f2cd
/-- `w ∈ M_i(U)` iff `w` is a balanced tuple on `U` (injective `b ∘ w`, all entries in `U`)
    and some entry equals `i`. -/
theorem balancedThrough_mem {n k T : ℕ} (b : Fin n → Fin T) (U : Finset (Fin n)) (i : Fin n) (w : Fin k ↪ Fin n) :
    w ∈ balancedThrough b U i ↔ (Function.Injective (b ∘ w) ∧ ∀ j, w j ∈ U) ∧ ∃ j, w j = i := by
  simp [balancedThrough, balancedOn, Finset.mem_filter]

theorem solution {n k T : ℕ} (b : Fin n → Fin T) (U : Finset (Fin n)) (t : Fin T) :
    ((blockPart b U t) : Set (Fin n)).PairwiseDisjoint (fun i => (balancedThrough b (insert i (blockCompl b U t)) i : Finset (Fin k ↪ Fin n))) := by
  intro i hi j hj hij
  by_contra h
  -- h : ¬ Disjoint (f i) (f j), i.e. the two sets have a common element.
  have hfg : ¬ ((balancedThrough b (insert i (blockCompl b U t)) i : Finset (Fin k ↪ Fin n)) ∩ (balancedThrough b (insert j (blockCompl b U t)) j : Finset (Fin k ↪ Fin n)) = ∅) := by
    simpa [Finset.disjoint_iff_inter_eq_empty] using h
  have hw : ∃ w, w ∈ (balancedThrough b (insert i (blockCompl b U t)) i : Finset (Fin k ↪ Fin n)) ∧ w ∈ (balancedThrough b (insert j (blockCompl b U t)) j : Finset (Fin k ↪ Fin n)) := by
    by_contra h'
    have hempty : (balancedThrough b (insert i (blockCompl b U t)) i : Finset (Fin k ↪ Fin n)) ∩ (balancedThrough b (insert j (blockCompl b U t)) j : Finset (Fin k ↪ Fin n)) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro w hw0
      rw [Finset.mem_inter] at hw0
      exact h' ⟨w, hw0⟩
    exact hfg hempty
  obtain ⟨w, hwi, hwj⟩ := hw
  simp only [balancedThrough_mem] at hwi hwj
  obtain ⟨hir, hwi_thru⟩ := hwi
  obtain ⟨hjr, hwj_thru⟩ := hwj
  obtain ⟨_, hwj_supp⟩ := hjr
  obtain ⟨a, ha⟩ := hwi_thru
  -- i = w a and w a ∈ insert j (blockCompl b U t).
  have hi_mem : i ∈ insert j (blockCompl b U t) := by
    simpa [ha] using hwj_supp a
  -- Since i ≠ j, i ∈ blockCompl b U t, so b i ≠ t.
  have hi_in_compl : i ∈ blockCompl b U t := by
    rw [Finset.mem_insert] at hi_mem
    tauto
  have hb_i_ne : b i ≠ t := by
    rw [blockCompl, Finset.mem_filter] at hi_in_compl
    exact hi_in_compl.2
  -- But i ∈ blockPart b U t gives b i = t. Contradiction.
  have hb_i_eq : b i = t := by
    rw [Finset.mem_coe, blockPart, Finset.mem_filter] at hi
    exact hi.2
  exact hb_i_ne hb_i_eq
end P2MHole02_69d9f2cd

-- The sets `balancedThrough b (insert i U_{-t}) i` for `i ∈ U_t` are pairwise disjoint
-- (a balanced constraint contains at most one variable of block t).
lemma through_pairwise {n k T : ℕ} (b : Fin n → Fin T) (U : Finset (Fin n)) (t : Fin T) :
    ((blockPart b U t) : Set (Fin n)).PairwiseDisjoint
      (fun i => (balancedThrough b (insert i (blockCompl b U t)) i : Finset (Fin k ↪ Fin n))) := by
  (first | exact P2MHole02_69d9f2cd.solution b U t | (apply P2MHole02_69d9f2cd.solution <;> assumption))

namespace P2MHole03_ea095345
theorem solution {n k T : ℕ} (b : Fin n → Fin T) (U : Finset (Fin n)) (t : Fin T) : Disjoint (balancedOn b (blockCompl b U t)) ((blockPart b U t).biUnion fun i => balancedThrough b (insert i (blockCompl b U t)) i : Finset (Fin k ↪ Fin n)) := by
  intro x hx_s hx_t w hw
  have hL : w ∈ balancedOn b (blockCompl b U t) := hx_s hw
  have hR : w ∈ (blockPart b U t).biUnion fun i => balancedThrough b (insert i (blockCompl b U t)) i := hx_t hw
  obtain ⟨i, hi_i, hi_w⟩ := Finset.mem_biUnion.1 hR
  obtain ⟨_, hw_thru⟩ := Finset.mem_filter.1 hi_w
  obtain ⟨j₀, hj₀⟩ := hw_thru
  obtain ⟨_, ⟨_, hw_compl⟩⟩ := Finset.mem_filter.1 hL
  have hw_j₀_mem : w j₀ ∈ blockCompl b U t := hw_compl j₀
  have hb_ne : b (w j₀) ≠ t := (Finset.mem_filter.1 hw_j₀_mem).2
  have hb_eq : b i = t := (Finset.mem_filter.1 hi_i).2
  rw [hj₀] at hb_ne
  exact (hb_ne hb_eq).elim
end P2MHole03_ea095345

-- A balanced constraint entirely inside U_{-t} cannot contain a variable of U_t.
lemma through_disjoint {n k T : ℕ} (b : Fin n → Fin T) (U : Finset (Fin n)) (t : Fin T) :
    Disjoint (balancedOn b (blockCompl b U t))
      ((blockPart b U t).biUnion fun i => balancedThrough b (insert i (blockCompl b U t)) i :
        Finset (Fin k ↪ Fin n)) := by
  (first | exact P2MHole03_ea095345.solution b U t | (apply P2MHole03_ea095345.solution <;> assumption))

/-! The decomposition (paper §5.1) is proved by decomposing the constraint set
`balancedOn b U`: every balanced constraint either avoids block `t` or contains exactly
one variable `i` of `U_t`, and then its other coordinates lie in `U_{-t}`. -/
theorem solution {n k q T : ℕ} (I : Instance n k q) (b : Fin n → Fin T) (U : Finset (Fin n))
    (ϕ : Fin n → Fin q) (t : Fin T) :
    valbal I b U ϕ = 1 / (U.card : ℝ) ^ k * sumBal I b (blockCompl b U t) ϕ +
      1 / (U.card : ℝ) ^ k * ∑ i ∈ blockPart b U t, Hval I b i (blockCompl b U t) (ϕ i) ϕ := by
  let C : Finset (Fin n) := blockCompl b U t
  let T : Finset (Fin n) := blockPart b U t
  let M : Finset (Fin k ↪ Fin n) := balancedOn b U
  let MC : Finset (Fin k ↪ Fin n) := balancedOn b C
  let Th : Fin n → Finset (Fin k ↪ Fin n) := fun i => balancedThrough b (insert i C) i
  have hpart : M = MC ∪ T.biUnion Th := partition_balanced b U t
  have hpd : (T : Set (Fin n)).PairwiseDisjoint Th := through_pairwise b U t
  have hdis : Disjoint MC (T.biUnion Th) := through_disjoint b U t
  have hsum : sumBal I b U ϕ = sumBal I b C ϕ + ∑ i ∈ T, ∑ w ∈ Th i, I.P w (ϕ ∘ w) := by
    calc
      sumBal I b U ϕ = ∑ w ∈ M, I.P w (ϕ ∘ w) := rfl
      _ = ∑ w ∈ MC ∪ T.biUnion Th, I.P w (ϕ ∘ w) := by rw [hpart]
      _ = ∑ w ∈ MC, I.P w (ϕ ∘ w) + ∑ w ∈ T.biUnion Th, I.P w (ϕ ∘ w) := by
        rw [Finset.sum_union hdis]
      _ = sumBal I b C ϕ + ∑ w ∈ T.biUnion Th, I.P w (ϕ ∘ w) := rfl
      _ = sumBal I b C ϕ + ∑ i ∈ T, ∑ w ∈ Th i, I.P w (ϕ ∘ w) := by
        rw [Finset.sum_biUnion hpd]
  have hval : ∑ i ∈ T, Hval I b i C (ϕ i) ϕ = ∑ i ∈ T, ∑ w ∈ Th i, I.P w (ϕ ∘ w) := by
    congr
    funext i
    rw [Hval]
    have hup : Function.update ϕ i (ϕ i) = ϕ := by
      ext a
      rw [Function.update_apply]
      split_ifs <;> simp_all
    rw [hup]
  calc
    valbal I b U ϕ = sumBal I b U ϕ / (U.card : ℝ) ^ k := rfl
    _ = (sumBal I b C ϕ + ∑ i ∈ T, ∑ w ∈ Th i, I.P w (ϕ ∘ w)) / (U.card : ℝ) ^ k := by rw [hsum]
    _ = (sumBal I b C ϕ + ∑ i ∈ T, Hval I b i C (ϕ i) ϕ) / (U.card : ℝ) ^ k := by
      rw [← hval]
    _ = 1 / (U.card : ℝ) ^ k * sumBal I b C ϕ + 1 / (U.card : ℝ) ^ k *
        ∑ i ∈ T, Hval I b i C (ϕ i) ϕ := by
      ring_nf
