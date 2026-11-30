-- Prove2me | solution 1 for AgnosticTNS.Aux.RS.rooted_subtree_params
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:46:08.784667+00:00
-- url     : https://prove2.me/submissions/1f1efdbe-f237-4e7b-9adf-910b99fec7c7

import Mathlib
import Definitions.hex_95.hex_26.Def_AgnosticTNS_IsRootedSubtreeSeq
import Definitions.hex_36.hex_31.Def_AgnosticTNS_LearningSequence_root
import Definitions.hex_1c.hex_19.Def_AgnosticTNS_pP
import Definitions.hex_d7.hex_8b.Def_AgnosticTNS_aAgn
import Definitions.hex_1a.hex_2d.Def_AgnosticTNS_rr
open Classical
namespace AgnosticTNS.Aux.RSpf

variable {n : ℕ} {T : SimpleGraph (Fin n)}

lemma tri (hT : T.IsTree) (a b c : Fin n) : T.dist a c ≤ T.dist a b + T.dist b c :=
  hT.connected.dist_triangle

lemma dist_zero_iff (hT : T.IsTree) {a b : Fin n} : T.dist a b = 0 ↔ a = b := by
  constructor
  · intro h
    rcases (SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable).1 h with h | h
    · exact h
    · exact absurd (hT.connected.preconnected a b) h
  · rintro rfl; exact SimpleGraph.dist_self

lemma dist_adj {a b : Fin n} (h : T.Adj a b) : T.dist a b = 1 :=
  SimpleGraph.dist_eq_one_iff_adj.mpr h

lemma exists_pen (hT : T.IsTree) {a u : Fin n} {m : ℕ} (h : T.dist a u = m + 1) :
    ∃ w, T.Adj w u ∧ T.dist a w = m := by
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist a u
  cases hr : p.reverse with
  | nil => simp at h
  | cons hadj rest =>
    rename_i w
    have hlen : rest.length + 1 = m + 1 := by
      have := congrArg SimpleGraph.Walk.length hr
      simp [SimpleGraph.Walk.length_reverse] at this; omega
    have h1 : T.dist a w ≤ m := by
      rw [SimpleGraph.dist_comm]; have := SimpleGraph.dist_le rest; omega
    have h2 := tri hT a w u
    rw [SimpleGraph.dist_comm (u := w), dist_adj hadj] at h2
    exact ⟨w, hadj.symm, by omega⟩

lemma exists_fst (hT : T.IsTree) {a u : Fin n} {m : ℕ} (h : T.dist a u = m + 1) :
    ∃ c, T.Adj a c ∧ T.dist c u = m := by
  rw [SimpleGraph.dist_comm] at h
  obtain ⟨c, hc, hd⟩ := exists_pen hT h
  exact ⟨c, hc.symm, by rw [SimpleGraph.dist_comm]; exact hd⟩

lemma dist_ne_of_adj (hT : T.IsTree) (ℓ : Fin n) {u w : Fin n} (h : T.Adj u w) :
    T.dist ℓ u ≠ T.dist ℓ w := by
  intro heq
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist ℓ u
  have pp := p.isPath_of_length_eq_dist hp
  by_cases hw : w ∈ p.support
  · have hlt := p.length_takeUntil_lt_length hw h.ne.symm
    have := SimpleGraph.dist_le (p.takeUntil w hw)
    omega
  · have hq := pp.concat hw h
    obtain ⟨p2, hp2⟩ := hT.connected.exists_walk_length_eq_dist ℓ w
    have pp2 := p2.isPath_of_length_eq_dist hp2
    have := (hT.isAcyclic.subsingleton_path ℓ w).elim ⟨_, hq⟩ ⟨_, pp2⟩
    have hl := congrArg (fun q : T.Path ℓ w => q.1.length) this
    simp only [SimpleGraph.Walk.length_concat] at hl
    omega

lemma parent_unique' (hT : T.IsTree) (ℓ : Fin n) {u w1 w2 : Fin n} (h1 : T.Adj w1 u)
    (h2 : T.Adj w2 u) (e1 : T.dist ℓ w1 + 1 = T.dist ℓ u) (e2 : T.dist ℓ w2 + 1 = T.dist ℓ u) :
    w1 = w2 := by
  obtain ⟨p1, hp1⟩ := hT.connected.exists_walk_length_eq_dist ℓ w1
  obtain ⟨p2, hp2⟩ := hT.connected.exists_walk_length_eq_dist ℓ w2
  have nu1 : u ∉ p1.support := by
    intro hu
    have := SimpleGraph.dist_le (p1.takeUntil u hu)
    have := p1.length_takeUntil_le_length hu
    omega
  have nu2 : u ∉ p2.support := by
    intro hu
    have := SimpleGraph.dist_le (p2.takeUntil u hu)
    have := p2.length_takeUntil_le_length hu
    omega
  have q1 := (p1.isPath_of_length_eq_dist hp1).concat nu1 h1
  have q2 := (p2.isPath_of_length_eq_dist hp2).concat nu2 h2
  have := (hT.isAcyclic.subsingleton_path ℓ u).elim ⟨_, q1⟩ ⟨_, q2⟩
  have he : p1.concat h1 = p2.concat h2 := congrArg Subtype.val this
  obtain ⟨hv, _⟩ := SimpleGraph.Walk.concat_inj he
  exact hv

/-- ancestor uniqueness -/
lemma anc_unique (hT : T.IsTree) (ℓ : Fin n) : ∀ (m : ℕ) (u a b : Fin n),
    T.dist a u = m → T.dist b u = m → T.dist ℓ a = T.dist ℓ b →
    T.dist ℓ u = T.dist ℓ a + m → a = b := by
  intro m
  induction m with
  | zero =>
    intro u a b ha hb _ _
    rw [dist_zero_iff hT] at ha hb; rw [ha, hb]
  | succ m ih =>
    intro u a b ha hb hab hu
    obtain ⟨wa, hwa, hda⟩ := exists_pen hT ha
    obtain ⟨wb, hwb, hdb⟩ := exists_pen hT hb
    have t1 := tri hT ℓ a wa
    have t2 := tri hT ℓ wa u
    rw [dist_adj hwa] at t2
    have t3 := tri hT ℓ b wb
    have t4 := tri hT ℓ wb u
    rw [dist_adj hwb] at t4
    have ea : T.dist ℓ wa + 1 = T.dist ℓ u := by omega
    have eb : T.dist ℓ wb + 1 = T.dist ℓ u := by omega
    have hw := parent_unique' hT ℓ hwa hwb ea eb
    subst hw
    exact ih wa a b hda hdb hab (by omega)

/-- an edge leaving the subtree of `v` is the edge from `v` to its parent -/
lemma cut_edge (hT : T.IsTree) (ℓ v : Fin n) {u w : Fin n}
    (hu : T.dist ℓ u = T.dist ℓ v + T.dist v u) (hw : ¬ T.dist ℓ w = T.dist ℓ v + T.dist v w)
    (h : T.Adj u w) : u = v ∧ T.Adj w v ∧ T.dist ℓ w + 1 = T.dist ℓ v := by
  have hne := dist_ne_of_adj hT ℓ h
  rcases SimpleGraph.Adj.diff_dist_adj (u := ℓ) h with e | e | e
  · exact absurd e.symm hne
  · exfalso; apply hw
    have := tri hT ℓ v w
    have := tri hT v u w
    rw [dist_adj h] at this
    omega
  · have e' : T.dist ℓ w + 1 = T.dist ℓ u := by
      rcases Nat.eq_zero_or_pos (T.dist ℓ u) with h0 | h0
      · exact absurd (by omega) hne
      · omega
    by_cases huv : u = v
    · subst huv; exact ⟨rfl, h.symm, e'⟩
    · exfalso
      obtain ⟨m, hm⟩ : ∃ m, T.dist v u = m + 1 := by
        rcases Nat.exists_eq_succ_of_ne_zero (fun h0 => huv ((dist_zero_iff hT).1 h0).symm) with
          ⟨m, hm⟩
        exact ⟨m, hm⟩
      obtain ⟨w', hw', hdw'⟩ := exists_pen hT hm
      have t1 := tri hT ℓ v w'
      have t2 := tri hT ℓ w' u
      rw [dist_adj hw'] at t2
      have e2 : T.dist ℓ w' + 1 = T.dist ℓ u := by omega
      have := parent_unique' hT ℓ hw' h.symm e2 e'
      subst this
      apply hw; omega


lemma subtree_decomp (hT : T.IsTree) (ℓ v u : Fin n) :
    T.dist ℓ u = T.dist ℓ v + T.dist v u ↔ u = v ∨ ∃ c, (T.Adj v c ∧ T.dist ℓ c = T.dist ℓ v + 1) ∧
      T.dist ℓ u = T.dist ℓ c + T.dist c u := by
  constructor
  · intro hu
    by_cases huv : u = v
    · exact Or.inl huv
    · right
      have hne : T.dist v u ≠ 0 := fun h0 => huv ((dist_zero_iff hT).1 h0).symm
      obtain ⟨m, hm⟩ : ∃ m, T.dist v u = m + 1 := ⟨T.dist v u - 1, by omega⟩
      obtain ⟨c, hc, hdc⟩ := exists_fst hT hm
      have t1 := tri hT ℓ v c
      rw [dist_adj hc] at t1
      have t2 := tri hT ℓ c u
      exact ⟨c, ⟨hc, by omega⟩, by omega⟩
  · rintro (rfl | ⟨c, ⟨hc1, hc2⟩, hc3⟩)
    · simp [SimpleGraph.dist_self]
    · have t1 := tri hT ℓ v u
      have t2 := tri hT v c u
      rw [dist_adj hc1] at t2
      omega

noncomputable def ord (T : SimpleGraph (Fin n)) (ℓ : Fin n) : Equiv.Perm (Fin n) :=
  Tuple.sort (fun v => OrderDual.toDual (T.dist ℓ v))

lemma ord_anti (ℓ : Fin n) {k j : Fin n} (h : k ≤ j) :
    T.dist ℓ (ord T ℓ j) ≤ T.dist ℓ (ord T ℓ k) := by
  have := Tuple.monotone_sort (fun v => OrderDual.toDual (T.dist ℓ v)) h
  simpa [ord] using this

lemma ord_last (hT : T.IsTree) (ℓ : Fin n) (h : 0 < n) : ord T ℓ ⟨n - 1, by omega⟩ = ℓ := by
  have hle : (ord T ℓ).symm ℓ ≤ ⟨n - 1, by omega⟩ := by
    rw [Fin.le_iff_val_le_val]; have := ((ord T ℓ).symm ℓ).isLt; simp only; omega
  have := ord_anti (T := T) ℓ hle
  rw [Equiv.apply_symm_apply, SimpleGraph.dist_self] at this
  exact ((dist_zero_iff hT).1 (by omega)).symm

noncomputable def rsSeq (hT : T.IsTree) (ℓ : Fin n) (hn : 2 ≤ n) : LearningSequence n where
  L := n
  L_pos := by omega
  S k := Finset.univ.filter fun u => T.dist ℓ u = T.dist ℓ (ord T ℓ k) + T.dist (ord T ℓ k) u
  I k := Finset.univ.filter fun j => T.Adj (ord T ℓ k) (ord T ℓ j) ∧
      T.dist ℓ (ord T ℓ j) = T.dist ℓ (ord T ℓ k) + 1
  F k := {ord T ℓ k}
  S_nonempty k := ⟨ord T ℓ k, by simp [SimpleGraph.dist_self]⟩
  I_lt k j hj := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    by_contra hc
    push Not at hc
    have := ord_anti (T := T) ℓ hc
    omega
  S_eq k := by
    ext u
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_biUnion, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rw [subtree_decomp hT ℓ (ord T ℓ k) u]
    constructor
    · rintro (h | ⟨c, hc1, hc2⟩)
      · exact Or.inl h
      · refine Or.inr ⟨(ord T ℓ).symm c, ?_⟩
        rw [Equiv.apply_symm_apply]; exact ⟨hc1, hc2⟩
    · rintro (h | ⟨j, hj1, hj2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨_, hj1, hj2⟩
  F_disjoint_S k j hj := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    rw [Finset.disjoint_singleton_left]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  S_disjoint k j hj j' hj' hne := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj hj'
    rw [Finset.disjoint_left]
    intro u hu hu'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hu'
    exact hne ((ord T ℓ).injective (anc_unique hT ℓ _ u _ _ rfl (by omega) (by omega) hu))
  F_disjoint i j hij := by
    rw [Finset.disjoint_singleton]
    exact fun h => hij ((ord T ℓ).injective h)
  parent_unique j hj := by
    have hσj : ord T ℓ j ≠ ℓ := by
      intro h
      apply hj
      have := (ord T ℓ).injective (h.trans (ord_last hT ℓ (by omega)).symm)
      rw [this]
    have hne : T.dist ℓ (ord T ℓ j) ≠ 0 := fun h0 => hσj ((dist_zero_iff hT).1 h0).symm
    obtain ⟨m, hm⟩ : ∃ m, T.dist ℓ (ord T ℓ j) = m + 1 := ⟨_ - 1, (Nat.succ_pred_eq_of_ne_zero hne).symm⟩
    obtain ⟨p, hp, hdp⟩ := exists_pen hT hm
    refine ⟨(ord T ℓ).symm p, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]
      exact ⟨hp, by omega⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have := parent_unique' hT ℓ hi.1 hp (by omega) (by omega)
      rw [Equiv.eq_symm_apply]; exact this
  root_no_parent i := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    intro _
    rw [ord_last hT ℓ (by omega), SimpleGraph.dist_self]
    omega
  S_root := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rw [ord_last hT ℓ (by omega), SimpleGraph.dist_self, zero_add]

lemma rsSeq_isRooted (hT : T.IsTree) (ℓ : Fin n) (hn : 2 ≤ n) :
    IsRootedSubtreeSeq T ℓ (rsSeq hT ℓ hn) := by
  refine ⟨ord T ℓ, fun k => ⟨rfl, fun u => ?_, fun j => ?_⟩⟩ <;>
    exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

lemma L_eq {ℓ : Fin n} {Ls : LearningSequence n} (h : IsRootedSubtreeSeq T ℓ Ls) : Ls.L = n := by
  obtain ⟨σ, -⟩ := h
  simpa using Fintype.card_congr σ

lemma cut_card_le (hT : T.IsTree) {ℓ : Fin n} {Ls : LearningSequence n}
    (h : IsRootedSubtreeSeq T ℓ Ls) (i : Fin Ls.L) : (cut T (Ls.S i)).card ≤ 1 := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨-, hS, -⟩ := hσ i
  have key : ∀ e ∈ cut T (Ls.S i), ∃ p, T.Adj p (σ i) ∧ T.dist ℓ p + 1 = T.dist ℓ (σ i) ∧
      e.1 = s(σ i, p) := by
    intro e he
    unfold cut at he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨u, hu, w, hw, he⟩ := he
    have hadj : T.Adj u w := (SimpleGraph.mem_edgeSet T).1 (he ▸ e.2)
    rw [hS] at hu
    rw [hS] at hw
    obtain ⟨rfl, h1, h2⟩ := cut_edge hT ℓ (σ i) hu hw hadj
    exact ⟨w, h1, h2, he⟩
  rw [Finset.card_le_one]
  intro a ha b hb
  obtain ⟨p, hp1, hp2, hpa⟩ := key a ha
  obtain ⟨q, hq1, hq2, hqb⟩ := key b hb
  have := parent_unique' hT ℓ hp1 hq1 hp2 hq2
  subst this
  exact Subtype.ext (hpa.trans hqb.symm)

lemma rr_le (hT : T.IsTree) {χ : ℕ} (hχ : 1 ≤ χ) {ℓ : Fin n} {Ls : LearningSequence n}
    (h : IsRootedSubtreeSeq T ℓ Ls) (i : Fin Ls.L) : rr T χ Ls i ≤ χ := by
  unfold rr
  calc χ ^ (cut T (Ls.S i)).card ≤ χ ^ 1 := Nat.pow_le_pow_right hχ (cut_card_le hT h i)
    _ = χ := pow_one _

lemma rr_root (χ : ℕ) (Ls : LearningSequence n) : rr T χ Ls Ls.root = 1 := by
  unfold rr
  have hroot : Ls.S Ls.root = Finset.univ := Ls.S_root
  have : cut T (Ls.S Ls.root) = ∅ := by
    rw [hroot]; unfold cut; ext e; simp
  rw [this]
  simp

lemma pP_le (d χ : ℕ) (ε ϑ : ℝ) (hε : 0 < ε) (hϑ : 0 < ϑ) (hn : 2 ≤ n) (Ls : LearningSequence n)
    (hL : Ls.L = n) (hrr : ∀ i, rr T χ Ls i ≤ χ) (i : Fin Ls.L) :
    pP d T χ Ls ε ϑ i ≤ max 1 (Nat.clog d ⌈2048 * (n : ℝ) ^ 2 * χ / (min ε ϑ) ^ 2⌉₊) := by
  unfold pP LambdaP alphaP
  apply max_le_max le_rfl
  apply Nat.clog_mono_right
  apply Nat.ceil_mono
  rw [hL]
  have hu : 0 < min ε ϑ := lt_min hε hϑ
  have hr : (rr T χ Ls i : ℝ) ≤ χ := by exact_mod_cast hrr i
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_pow, div_div_eq_mul_div, div_le_div_iff_of_pos_right (by positivity)]
  have h0 : (0 : ℝ) ≤ (n : ℝ) ^ 2 := by positivity
  have hχ0 : (0 : ℝ) ≤ χ := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hr h0]

lemma aAgn_le (d χ : ℕ) (ε ϑ : ℝ) {ℓ : Fin n} {Ls : LearningSequence n}
    (h : IsRootedSubtreeSeq T ℓ Ls) (P : ℕ) (hP : ∀ j, pP d T χ Ls ε ϑ j ≤ P) (i : Fin Ls.L) :
    aAgn d T χ Ls ε ϑ i ≤ 1 + (Finset.univ.sup fun v =>
      (Finset.univ.filter fun u => T.Adj v u ∧ T.dist ℓ u = T.dist ℓ v + 1).card) * P := by
  obtain ⟨σ, hσ⟩ := h
  obtain ⟨hF, -, hI⟩ := hσ i
  unfold aAgn
  rw [hF, Finset.card_singleton]
  have h1 : ∑ j ∈ Ls.I i, pP d T χ Ls ε ϑ j ≤ (Ls.I i).card * P := by
    simpa using Finset.sum_le_card_nsmul (Ls.I i) _ P (fun j _ => hP j)
  have h2 : (Ls.I i).card ≤ (Finset.univ.filter fun u =>
      T.Adj (σ i) u ∧ T.dist ℓ u = T.dist ℓ (σ i) + 1).card := by
    apply Finset.card_le_card_of_injOn σ
    · intro j hj
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (hI j).1 hj⟩
    · intro a _ b _ hab; exact σ.injective hab
  have h3 := Finset.le_sup (f := fun v =>
      (Finset.univ.filter fun u => T.Adj v u ∧ T.dist ℓ u = T.dist ℓ v + 1).card)
      (Finset.mem_univ (σ i))
  have := Nat.mul_le_mul_right P (h2.trans h3)
  omega

lemma part3 (n d χ : ℕ) (ε ϑ : ℝ) (hn : 2 ≤ n) (hd : 2 ≤ d) (hχ : 1 ≤ χ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hϑ : 0 < ϑ) :
    (d : ℝ) ^ max 1 (Nat.clog d ⌈2048 * (n : ℝ) ^ 2 * χ / (min ε ϑ) ^ 2⌉₊) ≤
      d * (2048 * (n : ℝ) ^ 2 * χ / (min ε ϑ) ^ 2) := by
  obtain ⟨X, hX⟩ : ∃ X, X = 2048 * (n : ℝ) ^ 2 * χ / (min ε ϑ) ^ 2 := ⟨_, rfl⟩
  rw [← hX]
  have hu : 0 < min ε ϑ := lt_min hε hϑ
  have hu1 : min ε ϑ ≤ 1 := min_le_of_left_le hε1
  have hX2 : 2 ≤ X := by
    rw [hX, le_div_iff₀ (by positivity)]
    have : (min ε ϑ) ^ 2 ≤ 1 := by nlinarith
    have : (1 : ℝ) ≤ χ := by exact_mod_cast hχ
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < d := by linarith
  rcases Nat.eq_zero_or_pos (Nat.clog d ⌈X⌉₊) with h0 | h0
  · rw [h0]; simp only [zero_le_one, max_eq_left, pow_one]; nlinarith
  · rw [max_eq_right h0]
    have hc := Nat.pow_pred_clog_lt_self (by omega : 1 < d) (x := ⌈X⌉₊)
      (Nat.lt_ceil.2 (by push_cast; linarith))
    have hc' : ((d ^ (Nat.clog d ⌈X⌉₊).pred : ℕ) : ℝ) + 1 ≤ (⌈X⌉₊ : ℝ) := by exact_mod_cast hc
    have hceil := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ X)
    have hlt : (d : ℝ) ^ (Nat.clog d ⌈X⌉₊).pred < X := by push_cast at hc'; linarith
    have hpow : (d : ℝ) ^ (Nat.clog d ⌈X⌉₊) = d * (d : ℝ) ^ (Nat.clog d ⌈X⌉₊).pred := by
      conv_lhs => rw [← Nat.succ_pred_eq_of_pos h0]
      rw [pow_succ']
    rw [hpow]
    exact mul_le_mul_of_nonneg_left hlt.le hd0.le

end AgnosticTNS.Aux.RSpf

open AgnosticTNS AgnosticTNS.Aux.RSpf in
theorem solution (n d χ : ℕ) (T : SimpleGraph (Fin n)) (ℓ : Fin n) (ε ϑ : ℝ)
    (hn : 2 ≤ n) (hT : T.IsTree) (_hℓ : T.degree ℓ = 1) (hd : 2 ≤ d) (hχ : 1 ≤ χ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hϑ : 0 < ϑ) (_hϑ1 : ϑ ≤ 1) :
    (∃ Ls : LearningSequence n, IsRootedSubtreeSeq T ℓ Ls) ∧
    (∀ Ls : LearningSequence n, IsRootedSubtreeSeq T ℓ Ls →
      Ls.L = n ∧ (∀ i, rr T χ Ls i ≤ χ) ∧ rr T χ Ls Ls.root = 1 ∧
      (∀ i, pP d T χ Ls ε ϑ i ≤ max 1 (Nat.clog d ⌈2048 * (n : ℝ) ^ 2 * χ / (min ε ϑ) ^ 2⌉₊)) ∧
      (∀ i, aAgn d T χ Ls ε ϑ i ≤ 1 + (Finset.univ.sup fun v =>
          (Finset.univ.filter fun u => T.Adj v u ∧ T.dist ℓ u = T.dist ℓ v + 1).card) *
          max 1 (Nat.clog d ⌈2048 * (n : ℝ) ^ 2 * χ / (min ε ϑ) ^ 2⌉₊))) ∧
    (d : ℝ) ^ max 1 (Nat.clog d ⌈2048 * (n : ℝ) ^ 2 * χ / (min ε ϑ) ^ 2⌉₊) ≤
      d * (2048 * (n : ℝ) ^ 2 * χ / (min ε ϑ) ^ 2) := by
  refine ⟨⟨rsSeq hT ℓ hn, rsSeq_isRooted hT ℓ hn⟩, fun Ls h => ?_,
    part3 n d χ ε ϑ hn hd hχ hε hε1 hϑ⟩
  have hL := L_eq h
  have hrr := fun i => rr_le hT hχ h i
  exact ⟨hL, hrr, rr_root χ Ls, fun i => pP_le d χ ε ϑ hε hϑ hn Ls hL hrr i,
    fun i => aAgn_le d χ ε ϑ h _ (fun j => pP_le d χ ε ϑ hε hϑ hn Ls hL hrr j) i⟩
