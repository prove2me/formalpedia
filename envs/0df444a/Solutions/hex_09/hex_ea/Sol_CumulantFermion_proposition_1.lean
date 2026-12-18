-- Prove2me | solution 1 for CumulantFermion.proposition_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T22:28:33.307641+00:00
-- url     : https://prove2.me/submissions/36dfd45f-6225-4b57-9b71-f5fbbf9ff927

import Mathlib
import Definitions.hex_41.hex_53.Def_CumulantFermion_Tree

set_option autoImplicit false

open CumulantFermion MeasureTheory

namespace P1Aux

lemma integral_pow01 (k : ℕ) : ∫ x in Set.Icc (0 : ℝ) 1, x ^ k = 1 / ((k : ℝ) + 1) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num), integral_pow]
  simp

lemma integral_prod_pow (m : ℕ) (e : Fin m → ℕ) :
    ∫ t in Set.Icc (0 : Fin m → ℝ) 1, ∏ q, t q ^ e q = ∏ q, 1 / ((e q : ℝ) + 1) := by
  have hbox : Set.Icc (0 : Fin m → ℝ) 1 = Set.univ.pi fun _ => Set.Icc (0 : ℝ) 1 := by
    rw [← Set.pi_univ_Icc]
    rfl
  rw [hbox, volume_pi, Measure.restrict_pi_pi]
  rw [integral_fintype_prod_eq_prod (fun q (x : ℝ) => x ^ e q)]
  refine Finset.prod_congr rfl fun q _ => ?_
  exact integral_pow01 (e q)

variable {n : ℕ}

lemma growing_injective_mem {T : SimpleGraph (Fin n)} (ω : Equiv.Perm (Fin n)) (i : ℕ) (v : Fin n)
    (hv : v ∈ prefixSet ω i) : (ω.symm v).val < i := by
  unfold prefixSet at hv
  rw [Finset.mem_image] at hv
  obtain ⟨k, hk, rfl⟩ := hv
  rw [Finset.mem_filter] at hk
  simpa using hk.2

lemma mem_prefixSet (ω : Equiv.Perm (Fin n)) (i : ℕ) (k : Fin n) (hk : k.val < i) :
    ω k ∈ prefixSet ω i := by
  unfold prefixSet
  exact Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, rfl⟩

lemma not_mem_prefixSet (ω : Equiv.Perm (Fin n)) (i : ℕ) (k : Fin n) (hk : i ≤ k.val) :
    ω k ∉ prefixSet ω i := by
  intro h
  unfold prefixSet at h
  rw [Finset.mem_image] at h
  obtain ⟨k', hk', he⟩ := h
  rw [Finset.mem_filter] at hk'
  have := ω.injective he
  subst this
  omega

/-- An edge between two adjacent vertices. -/
def mkEdge (T : SimpleGraph (Fin n)) (a b : Fin n) (h : T.Adj a b) : TEdge T :=
  if hab : a < b then ⟨(a, b), hab, h⟩
  else ⟨(b, a), lt_of_le_of_ne (not_lt.mp hab) (T.ne_of_adj h).symm, h.symm⟩

lemma crosses_mkEdge (T : SimpleGraph (Fin n)) (X : Finset (Fin n)) (a b : Fin n) (h : T.Adj a b)
    (ha : a ∈ X) (hb : b ∉ X) : Crosses X (mkEdge T a b h).1.1 (mkEdge T a b h).1.2 := by
  unfold Crosses
  by_cases hab : a < b <;> simp [mkEdge, hab, ha, hb]

lemma bcount_pos (T : SimpleGraph (Fin n)) (ω : Equiv.Perm (Fin n)) (hω : IsGrowingPath T ω)
    (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i < n) : 1 ≤ bcount T ω i := by
  obtain ⟨k', hk', hadj⟩ := hω.2 ⟨i, hi2⟩ (by simp; omega)
  have hin : ω k' ∈ prefixSet ω i := mem_prefixSet ω i k' (by simpa [Fin.lt_def] using hk')
  have hout : ω ⟨i, hi2⟩ ∉ prefixSet ω i := not_mem_prefixSet ω i _ le_rfl
  unfold bcount
  apply Finset.card_pos.mpr
  exact ⟨mkEdge T _ _ hadj, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    crosses_mkEdge T _ _ _ hadj hin hout⟩⟩

end P1Aux

namespace P1Aux

variable {n : ℕ}

/-- A growing prefix of length `k`. -/
def IsGP (T : SimpleGraph (Fin n)) {k : ℕ} (p : Fin k → Fin n) : Prop :=
  Function.Injective p ∧ (∀ j : Fin k, j.val = 0 → (p j).val = 0) ∧
    ∀ j : Fin k, j.val ≠ 0 → ∃ j' : Fin k, j' < j ∧ T.Adj (p j') (p j)

lemma walk_in (T : SimpleGraph (Fin n)) {k : ℕ} (p : Fin k → Fin n) (hp : IsGP T p) (hk : 0 < k) :
    ∀ j : Fin k, ∃ w : T.Walk (p j) (p ⟨0, hk⟩), ∀ u ∈ w.support, u ∈ Finset.univ.image p := by
  intro j
  induction' h : j.val using Nat.strong_induction_on with m ih generalizing j
  by_cases hm : m = 0
  · have hj : j = ⟨0, hk⟩ := Fin.ext (by simp only [Fin.val_mk]; omega)
    subst hj
    refine ⟨SimpleGraph.Walk.nil, fun u hu => ?_⟩
    rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hu
    rw [hu]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · obtain ⟨j', hj', hadj⟩ := hp.2.2 j (by omega)
    obtain ⟨w', hw'⟩ := ih j'.val (by rw [← h]; exact hj') j' rfl
    refine ⟨SimpleGraph.Walk.cons hadj.symm w', fun u hu => ?_⟩
    rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    · exact hw' u hu

lemma unique_nbr (T : SimpleGraph (Fin n)) (hT : T.IsTree) {k : ℕ} (p : Fin k → Fin n)
    (hp : IsGP T p) (hk : 0 < k) (v : Fin n) (hv : v ∉ Finset.univ.image p) (x1 x2 : Fin n)
    (h1 : x1 ∈ Finset.univ.image p) (h2 : x2 ∈ Finset.univ.image p)
    (a1 : T.Adj x1 v) (a2 : T.Adj x2 v) : x1 = x2 := by
  by_contra hne
  obtain ⟨j1, -, rfl⟩ := Finset.mem_image.mp h1
  obtain ⟨j2, -, rfl⟩ := Finset.mem_image.mp h2
  obtain ⟨w1, hw1⟩ := walk_in T p hp hk j1
  obtain ⟨w2, hw2⟩ := walk_in T p hp hk j2
  set W := w1.append w2.reverse with hW
  have hWs : ∀ u ∈ W.support, u ∈ Finset.univ.image p := by
    intro u hu
    rw [hW, SimpleGraph.Walk.mem_support_append_iff, SimpleGraph.Walk.support_reverse,
      List.mem_reverse] at hu
    rcases hu with hu | hu
    · exact hw1 u hu
    · exact hw2 u hu
  have hvx2 : v ≠ p j2 := fun e => hv (e ▸ h2)
  have hvx1 : p j1 ≠ v := fun e => hv (e ▸ h1)
  have hP2 : (SimpleGraph.Walk.cons a1 (SimpleGraph.Walk.cons a2.symm SimpleGraph.Walk.nil)).IsPath := by
    apply SimpleGraph.Walk.IsPath.cons
    · apply SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
      simp [hvx2]
    · simp [hvx1, hne]
  have huniq := hT.IsAcyclic.path_unique W.toPath ⟨_, hP2⟩
  have hvmem : v ∈ (W.toPath : T.Path (p j1) (p j2)).1.support := by
    rw [huniq]
    simp
  exact hv (hWs v (SimpleGraph.Walk.support_toPath_subset_support W hvmem))

open Classical in
/-- Outside neighbours and crossing edges are equinumerous. -/
lemma card_nbr_eq (T : SimpleGraph (Fin n)) (hT : T.IsTree) {k : ℕ} (p : Fin k → Fin n)
    (hp : IsGP T p) (hk : 0 < k) :
    (Finset.univ.filter (fun e : TEdge T => Crosses (Finset.univ.image p) e.1.1 e.1.2)).card =
      (Finset.univ.filter (fun v : Fin n => v ∉ Finset.univ.image p ∧
        ∃ x ∈ Finset.univ.image p, T.Adj x v)).card := by
  classical
  set X := Finset.univ.image p with hX
  apply Finset.card_bij (fun (e : TEdge T) _ => if e.1.1 ∈ X then e.1.2 else e.1.1)
  · intro e he
    rw [Finset.mem_filter] at he ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases he.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [if_pos ha]; exact ⟨hb, e.1.1, ha, e.2.2⟩
    · rw [if_neg ha]; exact ⟨ha, e.1.2, hb, e.2.2.symm⟩
  · intro e he e' he' heq
    rw [Finset.mem_filter] at he he'
    obtain ⟨⟨a, b⟩, hab, hadj⟩ := e
    obtain ⟨⟨a', b'⟩, hab', hadj'⟩ := e'
    simp only at heq hab hab' hadj hadj' he he'
    rcases he.2 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rcases he'.2 with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
    · rw [if_pos ha, if_pos ha'] at heq
      subst heq
      have := unique_nbr T hT p hp hk b hb a a' ha ha' hadj hadj'
      subst this; rfl
    · rw [if_pos ha, if_neg ha'] at heq
      subst heq
      have := unique_nbr T hT p hp hk b hb a b' ha hb' hadj hadj'.symm
      subst this
      exact absurd (hab.trans hab') (lt_irrefl _)
    · rw [if_neg ha, if_pos ha'] at heq
      subst heq
      have := unique_nbr T hT p hp hk a ha b a' hb ha' hadj.symm hadj'
      subst this
      exact absurd (hab.trans hab') (lt_irrefl _)
    · rw [if_neg ha, if_neg ha'] at heq
      subst heq
      have := unique_nbr T hT p hp hk a ha b b' hb hb' hadj.symm hadj'.symm
      subst this; rfl
  · intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨-, hvX, x, hx, hadj⟩ := hv
    refine ⟨mkEdge T x v hadj, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      crosses_mkEdge T X x v hadj hx hvX⟩, ?_⟩
    by_cases hxv : x < v
    · simp [mkEdge, hxv, hx]
    · simp [mkEdge, hxv, hvX]

end P1Aux

namespace P1Aux

variable {n : ℕ}

/-- `ω` extends the prefix `p`. -/
def Ext {k : ℕ} (ω : Equiv.Perm (Fin n)) (p : Fin k → Fin n) : Prop :=
  ∀ (j : ℕ) (hj : j < k) (hjn : j < n), ω ⟨j, hjn⟩ = p ⟨j, hj⟩

lemma isGP_snoc (T : SimpleGraph (Fin n)) {k : ℕ} (p : Fin k → Fin n) (hp : IsGP T p) (hk : 0 < k)
    (v : Fin n) (hvX : v ∉ Finset.univ.image p) (hadj : ∃ x ∈ Finset.univ.image p, T.Adj x v) :
    IsGP T (Fin.snoc (α := fun _ => Fin n) p v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => rfl
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact absurd (hij ▸ Finset.mem_image_of_mem p (Finset.mem_univ j)) hvX
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc] at hij
        exact absurd (hij.symm ▸ Finset.mem_image_of_mem p (Finset.mem_univ i)) hvX
      | cast j =>
        simp only [Fin.snoc_castSucc] at hij
        rw [hp.1 hij]
  · intro j hj
    have hjk : j.val < k := by omega
    have : j = Fin.castSucc ⟨j.val, hjk⟩ := Fin.ext rfl
    rw [this, Fin.snoc_castSucc]
    exact hp.2.1 _ hj
  · intro j hj
    induction j using Fin.lastCases with
    | last =>
      obtain ⟨x, hx, hxv⟩ := hadj
      obtain ⟨j1, -, rfl⟩ := Finset.mem_image.mp hx
      refine ⟨Fin.castSucc j1, Fin.castSucc_lt_last j1, ?_⟩
      simp only [Fin.snoc_last, Fin.snoc_castSucc]
      exact hxv
    | cast j =>
      obtain ⟨j', hj', hadj'⟩ := hp.2.2 j (by simpa using hj)
      refine ⟨Fin.castSucc j', Fin.castSucc_lt_castSucc_iff.mpr hj', ?_⟩
      simp only [Fin.snoc_castSucc]
      exact hadj'

lemma ext_snoc_iff {k : ℕ} (hkn : k < n) (ω : Equiv.Perm (Fin n)) (p : Fin k → Fin n) (v : Fin n) :
    Ext ω (Fin.snoc (α := fun _ => Fin n) p v) ↔ Ext ω p ∧ ω ⟨k, hkn⟩ = v := by
  constructor
  · intro h
    refine ⟨fun j hj hjn => ?_, ?_⟩
    · have := h j (by omega) hjn
      rw [this]
      have e : (⟨j, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨j, hj⟩ := rfl
      rw [e, Fin.snoc_castSucc]
    · have := h k (by omega) hkn
      rw [this]
      have e : (⟨k, by omega⟩ : Fin (k + 1)) = Fin.last k := rfl
      rw [e, Fin.snoc_last]
  · rintro ⟨h, hv⟩ j hj hjn
    by_cases hjk : j < k
    · rw [h j hjk hjn]
      have e : (⟨j, hj⟩ : Fin (k + 1)) = Fin.castSucc ⟨j, hjk⟩ := rfl
      rw [e, Fin.snoc_castSucc]
    · have hjk' : j = k := by omega
      subst hjk'
      rw [hv]
      have e : (⟨j, hj⟩ : Fin (j + 1)) = Fin.last j := rfl
      rw [e, Fin.snoc_last]

lemma prefixSet_ext {k : ℕ} (hkn : k ≤ n) (ω : Equiv.Perm (Fin n)) (p : Fin k → Fin n)
    (h : Ext ω p) : prefixSet ω k = Finset.univ.image p := by
  ext v
  unfold prefixSet
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j.val, hj⟩, (h j.val hj j.2).symm⟩
  · rintro ⟨j, rfl⟩
    exact ⟨⟨j.val, by omega⟩, j.2, h j.val j.2 _⟩

end P1Aux

namespace P1Aux

variable {n : ℕ}

open Classical in
/-- The weight of the steps `k, k+1, …`. -/
noncomputable def Wt (T : SimpleGraph (Fin n)) (k : ℕ) (ω : Equiv.Perm (Fin n)) : ℝ :=
  ∏ q ∈ Finset.univ.filter (fun q : Fin (n - 1) => k ≤ q.val + 1),
    (1 / (bcount T ω (q.val + 1) : ℝ))

open Classical in
/-- The total weight of the growing paths extending `p`. -/
noncomputable def Sm (T : SimpleGraph (Fin n)) {k : ℕ} (p : Fin k → Fin n) : ℝ :=
  ∑ ω ∈ Finset.univ.filter (fun ω : Equiv.Perm (Fin n) => IsGrowingPath T ω ∧ Ext ω p), Wt T k ω

lemma Sm_base (T : SimpleGraph (Fin n)) (hn : 1 ≤ n) (p : Fin n → Fin n) (hp : IsGP T p) :
    Sm T p = 1 := by
  classical
  have hbij : Function.Bijective p := Finite.injective_iff_bijective.mp hp.1
  set σ := Equiv.ofBijective p hbij with hσ
  have hσg : IsGrowingPath T σ := by
    refine ⟨fun k hk => ?_, fun k hk => ?_⟩
    · simpa [hσ] using hp.2.1 k hk
    · obtain ⟨j', hj', hadj⟩ := hp.2.2 k hk
      exact ⟨j', hj', by simpa [hσ] using hadj⟩
  have hσe : Ext σ p := fun j hj hjn => by simp [hσ]
  have hmem : σ ∈ Finset.univ.filter (fun ω : Equiv.Perm (Fin n) => IsGrowingPath T ω ∧ Ext ω p) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσg, hσe⟩
  unfold Sm
  rw [Finset.sum_eq_single_of_mem σ hmem]
  · unfold Wt
    rw [Finset.prod_eq_one]
    intro q hq
    rw [Finset.mem_filter] at hq
    have := q.2
    omega
  · intro ω hω hne
    exfalso
    apply hne
    rw [Finset.mem_filter] at hω
    ext x
    have := hω.2.2 x.val x.2 x.2
    simp only [Fin.eta] at this
    simp [hσ, this]

lemma exists_out_nbr (T : SimpleGraph (Fin n)) (hT : T.IsTree) {k : ℕ} (p : Fin k → Fin n)
    (hk : 0 < k) (hkn : k < n) (hinj : Function.Injective p) :
    ∃ v, v ∉ Finset.univ.image p ∧ ∃ x ∈ Finset.univ.image p, T.Adj x v := by
  classical
  have hcard : (Finset.univ.image p).card = k := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  obtain ⟨y, hy⟩ : ∃ y, y ∉ Finset.univ.image p := by
    by_contra hc
    push_neg at hc
    have : Finset.univ.image p = Finset.univ := Finset.eq_univ_of_forall hc
    rw [this, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨w⟩ := hT.isConnected.preconnected (p ⟨0, hk⟩) y
  obtain ⟨d, -, hd1, hd2⟩ := w.exists_boundary_dart (↑(Finset.univ.image p) : Set (Fin n))
    (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ _))) (by simpa using hy)
  exact ⟨d.snd, by simpa using hd2, d.fst, by simpa using hd1, d.adj⟩

end P1Aux

namespace P1Aux

variable {n : ℕ}

lemma Sm_step (T : SimpleGraph (Fin n)) (hT : T.IsTree) {k : ℕ} (p : Fin k → Fin n)
    (hp : IsGP T p) (hk : 1 ≤ k) (hkn : k < n)
    (ih : ∀ v, v ∉ Finset.univ.image p → (∃ x ∈ Finset.univ.image p, T.Adj x v) →
      Sm T (Fin.snoc (α := fun _ => Fin n) p v) = 1) : Sm T p = 1 := by
  classical
  have hcardN := card_nbr_eq T hT p hp (by omega)
  set X := Finset.univ.image p with hX
  set N := Finset.univ.filter (fun v : Fin n => v ∉ X ∧ ∃ x ∈ X, T.Adj x v) with hN
  have hNpos : 0 < N.card := by
    obtain ⟨v, hv1, hv2⟩ := exists_out_nbr T hT p (by omega) hkn hp.1
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv1, hv2⟩⟩
  have hW : ∀ ω, Ext ω p → Wt T k ω = (1 / (N.card : ℝ)) * Wt T (k + 1) ω := by
    intro ω hω
    unfold Wt
    have hsplit : Finset.univ.filter (fun q : Fin (n - 1) => k ≤ q.val + 1) =
        insert ⟨k - 1, by omega⟩ (Finset.univ.filter (fun q : Fin (n - 1) => k + 1 ≤ q.val + 1)) := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    rw [hsplit, Finset.prod_insert (by simp only [Finset.mem_filter]; omega)]
    congr 1
    have e : k - 1 + 1 = k := by omega
    simp only [e]
    unfold bcount
    rw [prefixSet_ext hkn.le ω p hω, hcardN]
  unfold Sm
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun ω : Equiv.Perm (Fin n) => ω ⟨k, hkn⟩) (t := N)]
  · have hfib : ∀ v ∈ N, ∑ ω ∈ (Finset.univ.filter (fun ω : Equiv.Perm (Fin n) =>
          IsGrowingPath T ω ∧ Ext ω p)).filter (fun ω => ω ⟨k, hkn⟩ = v), Wt T k ω =
          1 / (N.card : ℝ) := by
      intro v hv
      have hv' := (Finset.mem_filter.mp hv).2
      have hset : (Finset.univ.filter (fun ω : Equiv.Perm (Fin n) =>
          IsGrowingPath T ω ∧ Ext ω p)).filter (fun ω => ω ⟨k, hkn⟩ = v) =
          Finset.univ.filter (fun ω : Equiv.Perm (Fin n) =>
            IsGrowingPath T ω ∧ Ext ω (Fin.snoc (α := fun _ => Fin n) p v)) := by
        ext ω
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, ext_snoc_iff hkn]
        tauto
      rw [hset]
      rw [Finset.sum_congr rfl (fun ω hω => hW ω ((ext_snoc_iff hkn ω p v).mp
        (Finset.mem_filter.mp hω).2.2).1)]
      rw [← Finset.mul_sum]
      have := ih v hv'.1 hv'.2
      unfold Sm at this
      rw [this, mul_one]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul]
    have : (N.card : ℝ) ≠ 0 := by exact_mod_cast hNpos.ne'
    field_simp
  · intro ω hω
    rw [Finset.mem_filter] at hω
    obtain ⟨-, hg, he⟩ := hω
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · intro hmem
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hmem
      have h1 := he j.val j.2 (by omega)
      simp only [Fin.eta] at h1
      rw [← h1] at hj
      have := ω.injective hj
      simp [Fin.ext_iff] at this
      omega
    · obtain ⟨k', hk', hadj⟩ := hg.2 ⟨k, hkn⟩ (by simp; omega)
      have hk'k : k'.val < k := by simpa [Fin.lt_def] using hk'
      refine ⟨ω k', ?_, hadj⟩
      have := he k'.val hk'k k'.2
      simp only [Fin.eta] at this
      rw [this]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma Sm_one (T : SimpleGraph (Fin n)) (hT : T.IsTree) (hn : 1 ≤ n) :
    ∀ m k (p : Fin k → Fin n), k + m = n → 1 ≤ k → IsGP T p → Sm T p = 1 := by
  intro m
  induction m with
  | zero =>
    intro k p hkm hk hp
    obtain rfl : k = n := by omega
    exact Sm_base T hn p hp
  | succ m ih =>
    intro k p hkm hk hp
    apply Sm_step T hT p hp hk (by omega)
    intro v hv1 hv2
    exact ih (k + 1) _ (by omega) (by omega) (isGP_snoc T p hp (by omega) v hv1 hv2)

end P1Aux

noncomputable section

open Matrix

open CumulantFermion
open Classical in
theorem solution (n : ℕ) (hn : 1 ≤ n) (T : SimpleGraph (Fin n)) (hT : T.IsTree)
    (ω : Equiv.Perm (Fin n)) (hω : IsGrowingPath T ω) :
    (∫ t in Set.Icc (0 : Fin (n - 1) → ℝ) 1, pTw T ω t) =
        1 / ∏ q : Fin (n - 1), (bcount T ω (q.val + 1) : ℝ) ∧
      ∑ ω' ∈ Finset.univ.filter (fun ω' : Equiv.Perm (Fin n) => IsGrowingPath T ω'),
        (∫ t in Set.Icc (0 : Fin (n - 1) → ℝ) 1, pTw T ω' t) = 1 := by
  have h60 : ∀ ω' : Equiv.Perm (Fin n), IsGrowingPath T ω' →
      (∫ t in Set.Icc (0 : Fin (n - 1) → ℝ) 1, pTw T ω' t) =
        ∏ q : Fin (n - 1), (1 / (bcount T ω' (q.val + 1) : ℝ)) := by
    intro ω' hω'
    unfold pTw
    rw [P1Aux.integral_prod_pow]
    refine Finset.prod_congr rfl fun q _ => ?_
    have hb := P1Aux.bcount_pos T ω' hω' (q.val + 1) (by omega) (by have := q.2; omega)
    rw [Nat.cast_sub hb]
    simp
  refine ⟨?_, ?_⟩
  · rw [h60 ω hω, Finset.prod_div_distrib, Finset.prod_const_one]
  · rw [Finset.sum_congr rfl (fun ω' hω' => h60 ω' (Finset.mem_filter.mp hω').2)]
    have hgp : P1Aux.IsGP T (fun _ : Fin 1 => (⟨0, hn⟩ : Fin n)) := by
      refine ⟨fun a b _ => Subsingleton.elim a b, fun j _ => rfl, fun j hj => ?_⟩
      exact absurd (by have := j.2; omega) hj
    have := P1Aux.Sm_one T hT hn (n - 1) 1 (fun _ => ⟨0, hn⟩) (by omega) le_rfl hgp
    unfold P1Aux.Sm at this
    refine Eq.trans ?_ this
    apply Finset.sum_congr
    · ext ω'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        refine ⟨h, fun j hj hjn => ?_⟩
        have hj0 : j = 0 := by omega
        subst hj0
        exact Fin.ext (h.1 ⟨0, hjn⟩ rfl)
      · intro h
        exact h.1
    · intro ω' _
      unfold P1Aux.Wt
      apply Finset.prod_congr
      · ext q
        simp
      · intro q _
        rfl
