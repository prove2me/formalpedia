-- Prove2me | solution 1 for Hsu2026.lemma2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T08:47:48.807517+00:00
-- url     : https://prove2.me/submissions/f9a4fd0e-3212-4da8-9c57-36a217ed713a

import Definitions.hex_66.hex_de.Def_Hsu2026_Defs
import Mathlib
open Hsu2026

lemma l1_prod_snoc {n k : ℕ} (As : Fin (k + 1) → Mat n) :
    (List.ofFn As).prod = (List.ofFn fun t : Fin k => As t.castSucc).prod * As (Fin.last k) := by
  rw [List.ofFn_succ', List.prod_concat]

lemma l1_prod_nonneg {n k : ℕ} (As : Fin k → Mat n) (h : ∀ t, ∀ a b, 0 ≤ As t a b) :
    ∀ a b, 0 ≤ (List.ofFn As).prod a b := by
  induction k with
  | zero =>
    intro a b
    simp only [List.ofFn_zero, List.prod_nil, Matrix.one_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    intro a b
    rw [l1_prod_snoc, Matrix.mul_apply]
    exact Finset.sum_nonneg fun m _ =>
      mul_nonneg (ih (fun t => As t.castSucc) (fun t => h _) a m) (h _ m b)

lemma l1_cons_mul {n : ℕ} (M A : Mat n) (hM : ∀ a b, 0 ≤ M a b) (hA : ∀ a b, 0 ≤ A a b)
    (I : Finset (Fin n)) :
    consequent (M * A) I = consequent A (consequent M I) := by
  ext l
  simp only [consequent, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, hpos⟩
    rw [Matrix.mul_apply] at hpos
    obtain ⟨m, _, hm⟩ := Finset.exists_lt_of_sum_lt (by simpa using hpos :
      ∑ m : Fin n, (0 : ℝ) < ∑ m, M i m * A m l)
    refine ⟨m, ⟨i, hi, ?_⟩, ?_⟩
    · rcases (hM i m).lt_or_eq with h | h
      · exact h
      · rw [← h, zero_mul] at hm; exact absurd hm (lt_irrefl 0)
    · rcases (hA m l).lt_or_eq with h | h
      · exact h
      · rw [← h, mul_zero] at hm; exact absurd hm (lt_irrefl 0)
  · rintro ⟨m, ⟨i, hi, him⟩, hml⟩
    refine ⟨i, hi, ?_⟩
    rw [Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos him hml)
      (Finset.single_le_sum (f := fun m => M i m * A m l)
        (fun m _ => mul_nonneg (hM i m) (hA m l)) (Finset.mem_univ m))

lemma l1_cons_mono {n : ℕ} (A : Mat n) {I J : Finset (Fin n)} (h : I ⊆ J) :
    consequent A I ⊆ consequent A J := by
  intro l
  simp only [consequent, Finset.mem_filter, Finset.mem_univ, true_and]
  rintro ⟨i, hi, hp⟩
  exact ⟨i, h hi, hp⟩

lemma l1_cons_nonempty {n : ℕ} (A : Mat n) (hA : IsStochastic A) {I : Finset (Fin n)}
    (hI : I.Nonempty) : (consequent A I).Nonempty := by
  obtain ⟨i, hi⟩ := hI
  have hs := hA.2 i
  have : ∃ l, 0 < A i l := by
    by_contra hc
    push Not at hc
    have : ∑ l, A i l ≤ 0 := Finset.sum_nonpos fun l _ => hc l
    linarith
  obtain ⟨l, hl⟩ := this
  exact ⟨l, by simp only [consequent, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨i, hi, hl⟩⟩

lemma l1_cons_one {n : ℕ} (I : Finset (Fin n)) : consequent (1 : Mat n) I = I := by
  ext l
  simp only [consequent, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [Matrix.one_apply]
  constructor
  · rintro ⟨i, hi, hp⟩
    split_ifs at hp with h
    · rwa [← h]
    · exact absurd hp (lt_irrefl 0)
  · intro hl
    exact ⟨l, hl, by simp⟩

lemma l1_main {n : ℕ} (K : Set (Mat n)) (hK : IsCrossSarymsakov K) (i j : Fin n) :
    ∀ k (As Bs : Fin k → Mat n), (∀ t, As t ∈ K) → (∀ t, Bs t ∈ K) →
      (consequent (List.ofFn As).prod {i} ∩ consequent (List.ofFn Bs).prod {j}).Nonempty ∨
      (Disjoint (consequent (List.ofFn As).prod {i}) (consequent (List.ofFn Bs).prod {j}) ∧
        (consequent (List.ofFn As).prod {i}).Nonempty ∧
        (consequent (List.ofFn Bs).prod {j}).Nonempty ∧
        k + 2 ≤ (consequent (List.ofFn As).prod {i} ∪ consequent (List.ofFn Bs).prod {j}).card) := by
  obtain ⟨_, hstoch, hpair⟩ := hK
  intro k
  induction k with
  | zero =>
    intro As Bs _ _
    simp only [List.ofFn_zero, List.prod_nil, l1_cons_one]
    by_cases hij : i = j
    · left; subst hij; simp
    · right
      refine ⟨Finset.disjoint_singleton.2 hij, by simp, by simp, ?_⟩
      rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton.2 hij)]
      simp
  | succ k ih =>
    intro As Bs hA hB
    have hAn : ∀ t, ∀ a b, 0 ≤ As t a b := fun t => (hstoch _ (hA t)).1
    have hBn : ∀ t, ∀ a b, 0 ≤ Bs t a b := fun t => (hstoch _ (hB t)).1
    rw [l1_prod_snoc As, l1_prod_snoc Bs,
      l1_cons_mul _ _ (l1_prod_nonneg _ fun t => hAn _) (hAn _),
      l1_cons_mul _ _ (l1_prod_nonneg _ fun t => hBn _) (hBn _)]
    set A := As (Fin.last k)
    set B := Bs (Fin.last k)
    have hAK : A ∈ K := hA _
    have hBK : B ∈ K := hB _
    obtain ⟨h7, h89⟩ := hpair A hAK B hBK
    rcases ih (fun t => As t.castSucc) (fun t => Bs t.castSucc) (fun t => hA _) (fun t => hB _)
      with hint | ⟨hdis, hX, hY, hcard⟩
    · left
      obtain ⟨l, hl⟩ := hint
      rw [Finset.mem_inter] at hl
      obtain ⟨m, hm⟩ := h7 l
      rw [Finset.mem_inter] at hm
      exact ⟨m, Finset.mem_inter.2
        ⟨l1_cons_mono A (Finset.singleton_subset_iff.2 hl.1) hm.1,
         l1_cons_mono B (Finset.singleton_subset_iff.2 hl.2) hm.2⟩⟩
    · rcases h89 _ _ hX hY hdis with h | h
      · left; exact h
      · by_cases h' : (consequent A (consequent (List.ofFn fun t : Fin k => As t.castSucc).prod {i}) ∩
            consequent B (consequent (List.ofFn fun t : Fin k => Bs t.castSucc).prod {j})).Nonempty
        · left; exact h'
        · right
          refine ⟨?_, l1_cons_nonempty A (hstoch _ hAK) hX,
            l1_cons_nonempty B (hstoch _ hBK) hY, by omega⟩
          rw [Finset.disjoint_iff_inter_eq_empty]
          exact Finset.not_nonempty_iff_eq_empty.1 h'

lemma hsu_lemma1 {n : ℕ} (hn : 2 ≤ n) (K : Set (Mat n)) (hK : IsCrossSarymsakov K)
    (As Bs : Fin (n - 1) → Mat n) (hA : ∀ t, As t ∈ K) (hB : ∀ t, Bs t ∈ K) (i j : Fin n) :
    ∃ l, 0 < (List.ofFn As).prod i l ∧ 0 < (List.ofFn Bs).prod j l := by
  rcases l1_main K hK i j (n - 1) As Bs hA hB with h | ⟨_, _, _, hcard⟩
  · obtain ⟨l, hl⟩ := h
    simp only [Finset.mem_inter, consequent, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, exists_eq_left] at hl
    exact ⟨l, hl.1, hl.2⟩
  · exfalso
    have := Finset.card_le_univ
      (consequent (List.ofFn As).prod {i} ∪ consequent (List.ofFn Bs).prod {j})
    simp at this
    omega

lemma l2_simplex_compact (n : ℕ) : IsCompact {μ : Fin n → ℝ | IsProbRow μ} := by
  apply (isCompact_univ_pi (fun _ : Fin n => isCompact_Icc (a := (0 : ℝ)) (b := 1))).of_isClosed_subset
  · have h1 : {μ : Fin n → ℝ | IsProbRow μ} =
        (⋂ i, {μ : Fin n → ℝ | 0 ≤ μ i}) ∩ {μ | ∑ i, μ i = 1} := by
      ext μ; simp [IsProbRow]
    rw [h1]
    apply IsClosed.inter
    · exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
    · exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  · intro μ hμ
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_true_left]
    intro i
    refine ⟨hμ.1 i, ?_⟩
    have := Finset.single_le_sum (f := μ) (fun j _ => hμ.1 j) (Finset.mem_univ i)
    rw [hμ.2] at this; exact this

lemma l2_chain_prob {n : ℕ} (P : (Fin n → ℝ) → Mat n)
    (hP : ∀ μ, IsProbRow μ → IsStochastic (P μ)) (μ : Fin n → ℝ) (hμ : IsProbRow μ) :
    IsProbRow (chainMap P μ) := by
  have hst := hP μ hμ
  refine ⟨fun j => ?_, ?_⟩
  · unfold chainMap
    simp only [Matrix.vecMul, dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hμ.1 i) (hst.1 i j)
  · unfold chainMap
    simp only [Matrix.vecMul, dotProduct]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hst.2, mul_one, hμ.2]

lemma l2_iter_prob {n : ℕ} (P : (Fin n → ℝ) → Mat n)
    (hP : ∀ μ, IsProbRow μ → IsStochastic (P μ)) (μ : Fin n → ℝ) (hμ : IsProbRow μ) (t : ℕ) :
    IsProbRow ((chainMap P)^[t] μ) := by
  induction t with
  | zero => simpa using hμ
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact l2_chain_prob P hP _ ih

theorem solution {n : ℕ} (hn : 2 ≤ n) (P : (Fin n → ℝ) → Mat n)
    (hcont : ContinuousOn P {μ | IsProbRow μ})
    (hK : IsCrossSarymsakov (P '' {μ | IsProbRow μ})) :
    ∃ a > 0,
      (∀ As Bs : Fin (n - 1) → Mat n, (∀ t, As t ∈ P '' {μ | IsProbRow μ}) →
        (∀ t, Bs t ∈ P '' {μ | IsProbRow μ}) →
        ∀ i j, a ≤ overlap ((List.ofFn As).prod i) ((List.ofFn Bs).prod j)) ∧
      ∀ μ ν, IsProbRow μ → IsProbRow ν → ∀ i j,
        a ≤ overlap (prodSeq P (n - 1) μ i) (prodSeq P (n - 1) ν j) := by
  set Δ := {μ : Fin n → ℝ | IsProbRow μ} with hΔ
  have hP : ∀ μ, IsProbRow μ → IsStochastic (P μ) := fun μ hμ =>
    hK.2.1 _ ⟨μ, hμ, rfl⟩
  set S : Set ((Fin (n - 1) → Fin n → ℝ) × (Fin (n - 1) → Fin n → ℝ)) :=
    Set.pi Set.univ (fun _ => Δ) ×ˢ Set.pi Set.univ (fun _ => Δ) with hS
  have hScpt : IsCompact S :=
    (isCompact_univ_pi fun _ => l2_simplex_compact n).prod
      (isCompact_univ_pi fun _ => l2_simplex_compact n)
  set e0 : Fin n → ℝ := fun i => if i = ⟨0, by omega⟩ then 1 else 0 with he0
  have he0p : IsProbRow e0 := by
    refine ⟨fun i => by simp only [he0]; split_ifs <;> norm_num, ?_⟩
    simp [he0]
  have hSne : S.Nonempty := ⟨(fun _ => e0, fun _ => e0), by simp [hS, he0p, hΔ]⟩
  let F : Fin n → Fin n → ((Fin (n - 1) → Fin n → ℝ) × (Fin (n - 1) → Fin n → ℝ)) → ℝ :=
    fun i j x => overlap ((List.ofFn fun t => P (x.1 t)).prod i)
      ((List.ofFn fun t => P (x.2 t)).prod j)
  have hprodcont : ∀ (g : ((Fin (n - 1) → Fin n → ℝ) × (Fin (n - 1) → Fin n → ℝ)) →
      Fin (n - 1) → Fin n → ℝ), Continuous g → (∀ x ∈ S, ∀ t, g x t ∈ Δ) →
      ContinuousOn (fun x => (List.ofFn fun t => P (g x t)).prod) S := by
    intro g hg hgS
    have : (fun x => (List.ofFn fun t => P (g x t)).prod) =
        fun x => ((List.finRange (n - 1)).map fun t => P (g x t)).prod := by
      funext x; rw [List.ofFn_eq_map]
    rw [this]
    apply continuousOn_list_prod
    intro t _
    exact hcont.comp ((continuous_apply t).comp hg).continuousOn (fun x hx => hgS x hx t)
  have hFcont : ∀ i j, ContinuousOn (F i j) S := by
    intro i j
    have h1 := hprodcont (fun x => x.1) continuous_fst (fun x hx t => hx.1 t (Set.mem_univ _))
    have h2 := hprodcont (fun x => x.2) continuous_snd (fun x hx t => hx.2 t (Set.mem_univ _))
    simp only [F, overlap]
    apply continuousOn_finsetSum
    intro l _
    apply ContinuousOn.inf
    · exact (continuous_apply l).comp_continuousOn ((continuous_apply i).comp_continuousOn h1)
    · exact (continuous_apply l).comp_continuousOn ((continuous_apply j).comp_continuousOn h2)
  have hFpos : ∀ i j, ∀ x ∈ S, 0 < F i j x := by
    intro i j x hx
    have hA : ∀ t, P (x.1 t) ∈ P '' Δ := fun t => ⟨_, hx.1 t (Set.mem_univ _), rfl⟩
    have hB : ∀ t, P (x.2 t) ∈ P '' Δ := fun t => ⟨_, hx.2 t (Set.mem_univ _), rfl⟩
    obtain ⟨l, hl1, hl2⟩ := hsu_lemma1 hn _ hK _ _ hA hB i j
    have hnA := l1_prod_nonneg (fun t => P (x.1 t)) (fun t => (hK.2.1 _ (hA t)).1)
    have hnB := l1_prod_nonneg (fun t => P (x.2 t)) (fun t => (hK.2.1 _ (hB t)).1)
    simp only [F, overlap]
    exact lt_of_lt_of_le (lt_min hl1 hl2)
      (Finset.single_le_sum (f := fun m => min ((List.ofFn fun t => P (x.1 t)).prod i m)
          ((List.ofFn fun t => P (x.2 t)).prod j m))
        (fun m _ => le_min (hnA i m) (hnB j m)) (Finset.mem_univ l))
  have key : ∀ i j, ∃ c > 0, ∀ x ∈ S, c ≤ F i j x := by
    intro i j
    obtain ⟨x0, hx0, hmin⟩ := hScpt.exists_isMinOn hSne (hFcont i j)
    exact ⟨F i j x0, hFpos i j x0 hx0, fun x hx => hmin hx⟩
  choose c hc0 hc using key
  have hne : (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
    ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩
  set a := Finset.univ.inf' hne (fun p : Fin n × Fin n => c p.1 p.2) with ha
  have ha0 : 0 < a := by
    rw [ha, Finset.lt_inf'_iff]
    intro p _; exact hc0 _ _
  have hale : ∀ i j, a ≤ c i j := fun i j =>
    Finset.inf'_le (fun p : Fin n × Fin n => c p.1 p.2) (Finset.mem_univ (i, j))
  refine ⟨a, ha0, ?_, ?_⟩
  · intro As Bs hA hB i j
    choose μs hμs hPμ using hA
    choose νs hνs hPν using hB
    have hAs : As = fun t => P (μs t) := funext fun t => (hPμ t).symm
    have hBs : Bs = fun t => P (νs t) := funext fun t => (hPν t).symm
    have hx : ((μs, νs) : (Fin (n - 1) → Fin n → ℝ) × (Fin (n - 1) → Fin n → ℝ)) ∈ S :=
      ⟨fun t _ => hμs t, fun t _ => hνs t⟩
    rw [hAs, hBs]
    exact (hale i j).trans (hc i j _ hx)
  · intro μ ν hμ hν i j
    have hx : ((fun t : Fin (n - 1) => (chainMap P)^[t] μ, fun t : Fin (n - 1) => (chainMap P)^[t] ν) :
        (Fin (n - 1) → Fin n → ℝ) × (Fin (n - 1) → Fin n → ℝ)) ∈ S :=
      ⟨fun t _ => l2_iter_prob P hP μ hμ t, fun t _ => l2_iter_prob P hP ν hν t⟩
    exact (hale i j).trans (hc i j _ hx)
