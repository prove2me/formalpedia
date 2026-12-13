-- Prove2me | solution 1 for MindUploadOpen.OrientedCovectors.linear_links_collapsible
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-13T19:05:02.843913+00:00
-- url     : https://prove2.me/submissions/9aeb7d0e-e36b-45de-9f52-8fbaa7d8f2b8

import Definitions.hex_fa.hex_26.Def_MOP_OrientedCovectors

open MindUploadOpen.ConvexCodes
open MindUploadOpen.LocalMinor
open MindUploadOpen.ShellableBalls
open MindUploadOpen.OrientedCovectors
open MindUploadOpen.AlexanderUnion
open MindUploadOpen.SimplicialLift

namespace T02Cov

def costar {n : ℕ} (K : Code n) (v : Fin n) : Code n :=
  {s | s ∈ K ∧ v ∉ s}

def vertexLink {n : ℕ} (K : Code n) (v : Fin n) : Code n :=
  {s | s ∈ K ∧ v ∉ s ∧ insert v s ∈ K}

def J {n : ℕ} (K : Code n) (v : Fin n) (M : Code n) : Code n :=
  {t | t ∈ costar K v ∨ ∃ s ∈ M, t = insert v s}

lemma insert_inj_of_not_mem {n : ℕ} {v : Fin n} {a b : Finset (Fin n)}
    (ha : v ∉ a) (hb : v ∉ b) (h : insert v a = insert v b) : a = b := by
  have h1 := Finset.erase_insert ha
  have h2 := Finset.erase_insert hb
  rw [← h1, ← h2, h]

lemma collapses_subset {n : ℕ} {M M' : Code n} (h : Collapses M M') : M' ⊆ M := by
  induction h with
  | refl => exact le_refl _
  | tail _ hstep ih =>
    obtain ⟨_, s, _, hL⟩ := hstep
    intro t ht
    rw [hL] at ht
    exact ih ht.1

lemma costar_simplicial {n : ℕ} {K : Code n} (v : Fin n) (hK : IsSimplicial K) :
    IsSimplicial (costar K v) := by
  intro s hs t hts
  exact ⟨hK s hs.1 t hts, fun hv => hs.2 (hts hv)⟩

lemma step {n : ℕ} (K : Code n) (v : Fin n) (hK : IsSimplicial K) {M M' : Code n}
    (hMC : M ⊆ costar K v) (h : ElementaryCollapse M M') :
    ElementaryCollapse (J K v M) (J K v M') := by
  obtain ⟨hMs, σ, hfree, hM'⟩ := h
  have hvM : ∀ s ∈ M, v ∉ s := fun s hs => (hMC hs).2
  obtain ⟨hσM, hσnf, F, ⟨hFfac, hσF⟩, hFuniq⟩ := hfree
  have hvσ : v ∉ σ := hvM σ hσM
  have hCs := costar_simplicial v hK
  refine ⟨?_, insert v σ, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- simplicial
    intro s hs t hts
    rcases hs with hs | ⟨s₀, hs₀, rfl⟩
    · exact Or.inl (hCs s hs t hts)
    · by_cases hvt : v ∈ t
      · right
        refine ⟨t.erase v, hMs s₀ hs₀ _ ?_, (Finset.insert_erase hvt).symm⟩
        intro x hx
        have hxv : x ≠ v := Finset.ne_of_mem_erase hx
        have := hts (Finset.mem_of_mem_erase hx)
        rcases Finset.mem_insert.mp this with h | h
        · exact absurd h hxv
        · exact h
      · left
        apply hMC
        apply hMs s₀ hs₀
        intro x hx
        have := hts hx
        rcases Finset.mem_insert.mp this with h | h
        · exact absurd (h ▸ hx) hvt
        · exact h
  · exact Or.inr ⟨σ, hσM, rfl⟩
  · rintro ⟨_, hmax⟩
    apply hσnf
    refine ⟨hσM, fun t ht hσt => ?_⟩
    have := hmax (insert v t) (Or.inr ⟨t, ht, rfl⟩) (Finset.insert_subset_insert v hσt)
    exact insert_inj_of_not_mem (hvM t ht) hvσ this
  · have hvF : v ∉ F := hvM F hFfac.1
    refine ⟨insert v F, ⟨⟨Or.inr ⟨F, hFfac.1, rfl⟩, ?_⟩, Finset.insert_subset_insert v hσF⟩, ?_⟩
    · intro t ht hFt
      rcases ht with ht | ⟨t₀, ht₀, rfl⟩
      · exact absurd (hFt (Finset.mem_insert_self v F)) ht.2
      · have hFt₀ : F ⊆ t₀ := by
          intro x hx
          have := hFt (Finset.mem_insert_of_mem hx)
          rcases Finset.mem_insert.mp this with h | h
          · exact absurd (h ▸ hx) hvF
          · exact h
        rw [hFfac.2 t₀ ht₀ hFt₀]
    · rintro G ⟨⟨hG, hGmax⟩, hσG⟩
      rcases hG with hG | ⟨G₀, hG₀, rfl⟩
      · exact absurd (hσG (Finset.mem_insert_self v σ)) hG.2
      · have hσG₀ : σ ⊆ G₀ := by
          intro x hx
          have := hσG (Finset.mem_insert_of_mem hx)
          rcases Finset.mem_insert.mp this with h | h
          · exact absurd (h ▸ hx) hvσ
          · exact h
        have hG₀fac : Facet M G₀ := by
          refine ⟨hG₀, fun t ht hG₀t => ?_⟩
          have := hGmax (insert v t) (Or.inr ⟨t, ht, rfl⟩)
            (Finset.insert_subset_insert v hG₀t)
          exact insert_inj_of_not_mem (hvM t ht) (hvM G₀ hG₀) this
        rw [hFuniq G₀ ⟨hG₀fac, hσG₀⟩]
  · ext t
    subst hM'
    constructor
    · rintro (ht | ⟨s, ⟨hs, hσs⟩, rfl⟩)
      · exact ⟨Or.inl ht, fun h => ht.2 (h (Finset.mem_insert_self v σ))⟩
      · refine ⟨Or.inr ⟨s, hs, rfl⟩, fun h => hσs ?_⟩
        intro x hx
        have := h (Finset.mem_insert_of_mem hx)
        rcases Finset.mem_insert.mp this with h' | h'
        · exact absurd (h' ▸ hx) hvσ
        · exact h'
    · rintro ⟨ht | ⟨s, hs, rfl⟩, hnot⟩
      · exact Or.inl ht
      · exact Or.inr ⟨s, ⟨hs, fun h => hnot (Finset.insert_subset_insert v h)⟩, rfl⟩

lemma lift {n : ℕ} (K : Code n) (v : Fin n) (hK : IsSimplicial K) {M M' : Code n}
    (hMC : M ⊆ costar K v) (h : Collapses M M') :
    Collapses (J K v M) (J K v M') := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hab hstep ih =>
    exact Relation.ReflTransGen.tail ih
      (step K v hK (fun x hx => hMC (collapses_subset hab hx)) hstep)

lemma J_link {n : ℕ} (K : Code n) (v : Fin n) (hK : IsSimplicial K) :
    J K v (vertexLink K v) = K := by
  ext t
  constructor
  · rintro (ht | ⟨s, hs, rfl⟩)
    · exact ht.1
    · exact hs.2.2
  · intro ht
    by_cases hvt : v ∈ t
    · right
      refine ⟨t.erase v, ⟨hK t ht _ (Finset.erase_subset v t), Finset.notMem_erase v t, ?_⟩,
        (Finset.insert_erase hvt).symm⟩
      rw [Finset.insert_erase hvt]; exact ht
    · exact Or.inl ⟨ht, hvt⟩

lemma J_empty {n : ℕ} (K : Code n) (v : Fin n) :
    J K v ∅ = costar K v := by
  ext t
  constructor
  · rintro (ht | ⟨s, hs, _⟩)
    · exact ht
    · exact absurd hs (Set.notMem_empty s)
  · intro ht; exact Or.inl ht

lemma collapsible_of_link_costar {n : ℕ} (K : Code n) (v : Fin n) (hK : IsSimplicial K)
    (hL : Collapsible (vertexLink K v)) (hC : Collapsible (costar K v)) : Collapsible K := by
  have h1 : Collapses K (costar K v) := by
    have := lift K v hK (fun s hs => ⟨hs.1, hs.2.1⟩) hL
    rwa [J_link K v hK, J_empty] at this
  exact Relation.ReflTransGen.trans h1 hC

lemma simplex_collapsible {n : ℕ} (F : Finset (Fin n)) (hF : F.Nonempty) :
    Collapsible ({t | t ⊆ F} : Code n) := by
  apply Relation.ReflTransGen.single
  have hne : F ≠ ∅ := hF.ne_empty
  have hFfac : Facet ({t | t ⊆ F} : Code n) F :=
    ⟨subset_refl F, fun t ht hFt => Finset.Subset.antisymm ht hFt⟩
  refine ⟨fun s hs t hts => Set.mem_setOf.mpr (hts.trans hs), ∅,
    ⟨Finset.empty_subset _, ?_, F, ⟨hFfac, Finset.empty_subset _⟩, ?_⟩, ?_⟩
  · rintro ⟨_, hmax⟩
    exact hne (hmax F (subset_refl F) (Finset.empty_subset _))
  · rintro G ⟨⟨hG, hGmax⟩, _⟩
    exact (hGmax F hFfac.1 hG).symm
  · ext t
    simp

lemma small_eps {ι : Type*} [DecidableEq ι] (F : Finset ι) (q b : ι → ℝ)
    (hq : ∀ j ∈ F, 0 < q j) (hb : ∀ j ∈ F, 0 ≤ b j) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ j ∈ F, ε * b j < q j := by
  induction F using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun j hj => absurd hj (Finset.notMem_empty j)⟩
  | insert a F ha ih =>
    obtain ⟨ε1, hε1, h1⟩ := ih (fun j hj => hq j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    have hqa := hq a (Finset.mem_insert_self a F)
    have hba := hb a (Finset.mem_insert_self a F)
    refine ⟨min ε1 (q a / (b a + 1)), lt_min hε1 (div_pos hqa (by linarith)), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · have e1 : min ε1 (q j / (b j + 1)) * b j ≤ q j / (b j + 1) * b j :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hba
      have e2 : q j / (b j + 1) * b j < q j := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
      linarith
    · have e1 : min ε1 (q a / (b a + 1)) * b j ≤ ε1 * b j :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (hb j (Finset.mem_insert_of_mem hj))
      linarith [h1 j hj]

lemma zmat {ι : Type*} [DecidableEq ι] (F : Finset ι) : ∀ (M : ι → ι → ℝ),
    (∀ j ∈ F, ∀ u ∈ F, j ≠ u → M j u ≤ 0) →
    (∀ c : ι → ℝ, (∀ u ∈ F, 0 ≤ c u) → (∃ u ∈ F, c u ≠ 0) →
      ∃ j ∈ F, 0 < ∑ u ∈ F, M j u * c u) →
    ∃ c : ι → ℝ, (∀ u ∈ F, 0 ≤ c u) ∧ ∀ j ∈ F, 0 < ∑ u ∈ F, M j u * c u := by
  induction F using Finset.induction_on with
  | empty => intro M _ _; exact ⟨0, fun u hu => absurd hu (Finset.notMem_empty u),
      fun j hj => absurd hj (Finset.notMem_empty j)⟩
  | insert m F hm ih =>
    intro M hoff hP
    have hmem : m ∈ insert m F := Finset.mem_insert_self m F
    have hne : ∀ u ∈ F, u ≠ m := fun u hu h => hm (h ▸ hu)
    -- diagonal entry positive
    have hdiag : 0 < M m m := by
      obtain ⟨j, hj, hpos⟩ := hP (fun u => if u = m then 1 else 0)
        (fun u _ => by split_ifs <;> norm_num) ⟨m, hmem, by simp⟩
      have hs : ∑ u ∈ insert m F, M j u * (if u = m then 1 else 0) = M j m := by
        simp [Finset.sum_ite_eq']
      rw [hs] at hpos
      by_contra hcon
      by_cases hjm : j = m
      · exact hcon (hjm ▸ hpos)
      · exact absurd (hoff j hj m hmem hjm) (not_le.mpr hpos)
    set M' : ι → ι → ℝ := fun j u => M j u - M j m * M m u / M m m with hM'
    have hoff' : ∀ j ∈ F, ∀ u ∈ F, j ≠ u → M' j u ≤ 0 := by
      intro j hj u hu hju
      have h1 := hoff j (Finset.mem_insert_of_mem hj) u (Finset.mem_insert_of_mem hu) hju
      have h2 := hoff j (Finset.mem_insert_of_mem hj) m hmem (hne j hj)
      have h3 := hoff m hmem u (Finset.mem_insert_of_mem hu) (fun h => hne u hu h.symm)
      have h4 : 0 ≤ M j m * M m u / M m m :=
        div_nonneg (mul_nonneg_of_nonpos_of_nonpos h2 h3) hdiag.le
      simp only [hM']; linarith
    -- key identity
    have key : ∀ (c' : ι → ℝ) (t : ℝ) (j : ι),
        ∑ u ∈ insert m F, M j u * (if u = m then (-(∑ u ∈ F, M m u * c' u)) / M m m + t
          else c' u)
        = (∑ u ∈ F, M' j u * c' u) + M j m * t := by
      intro c' t j
      rw [Finset.sum_insert hm]
      have hF : ∑ u ∈ F, M j u * (if u = m then (-(∑ u ∈ F, M m u * c' u)) / M m m + t
          else c' u) = ∑ u ∈ F, M j u * c' u := by
        apply Finset.sum_congr rfl
        intro u hu; rw [if_neg (hne u hu)]
      rw [hF, if_pos rfl]
      simp only [hM', sub_mul, Finset.sum_sub_distrib]
      have : ∑ u ∈ F, M j m * M m u / M m m * c' u
          = M j m / M m m * ∑ u ∈ F, M m u * c' u := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro u _; ring
      rw [this]
      field_simp
      ring
    have hP' : ∀ c : ι → ℝ, (∀ u ∈ F, 0 ≤ c u) → (∃ u ∈ F, c u ≠ 0) →
        ∃ j ∈ F, 0 < ∑ u ∈ F, M' j u * c u := by
      intro c' hc' hnz
      have hsum : ∑ u ∈ F, M m u * c' u ≤ 0 := by
        apply Finset.sum_nonpos
        intro u hu
        exact mul_nonpos_of_nonpos_of_nonneg
          (hoff m hmem u (Finset.mem_insert_of_mem hu) (fun h => hne u hu h.symm)) (hc' u hu)
      obtain ⟨j, hj, hpos⟩ := hP (fun u => if u = m then (-(∑ u ∈ F, M m u * c' u)) / M m m + 0
          else c' u)
        (by
          intro u hu
          split_ifs with h
          · have : 0 ≤ (-(∑ u ∈ F, M m u * c' u)) / M m m := div_nonneg (by linarith) hdiag.le
            linarith
          · exact hc' u ((Finset.mem_insert.mp hu).resolve_left h))
        (by
          obtain ⟨u, hu, hcu⟩ := hnz
          exact ⟨u, Finset.mem_insert_of_mem hu, by rw [if_neg (hne u hu)]; exact hcu⟩)
      rw [key c' 0 j, mul_zero, add_zero] at hpos
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exfalso
        have : ∑ u ∈ F, M' j u * c' u = 0 := by
          simp only [hM']
          have e : ∀ u, (M j u - M j j * M j u / M j j) * c' u = 0 := by
            intro u; field_simp; ring
          simp [e]
        linarith
      · exact ⟨j, hj', hpos⟩
    obtain ⟨c', hc'0, hc'pos⟩ := ih M' hoff' hP'
    obtain ⟨ε, hε, hεj⟩ := small_eps F (fun j => ∑ u ∈ F, M' j u * c' u) (fun j => - M j m)
      hc'pos (fun j hj => by
        have := hoff j (Finset.mem_insert_of_mem hj) m hmem (hne j hj); linarith)
    refine ⟨fun u => if u = m then (-(∑ u ∈ F, M m u * c' u)) / M m m + ε else c' u,
      ?_, ?_⟩
    · intro u hu
      have hsum : ∑ u ∈ F, M m u * c' u ≤ 0 := by
        apply Finset.sum_nonpos
        intro u hu
        exact mul_nonpos_of_nonpos_of_nonneg
          (hoff m hmem u (Finset.mem_insert_of_mem hu) (fun h => hne u hu h.symm)) (hc'0 u hu)
      dsimp only
      split_ifs with h
      · have : 0 ≤ (-(∑ u ∈ F, M m u * c' u)) / M m m := div_nonneg (by linarith) hdiag.le
        linarith
      · exact hc'0 u ((Finset.mem_insert.mp hu).resolve_left h)
    · intro j hj
      rw [key c' ε j]
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · have : ∑ u ∈ F, M' j u * c' u = 0 := by
          simp only [hM']
          have e : ∀ u, (M j u - M j j * M j u / M j j) * c' u = 0 := by
            intro u; field_simp; ring
          simp [e]
        rw [this]; positivity
      · have h' : ε * (-M j m) < ∑ u ∈ F, M' j u * c' u := hεj j hj'
        linarith


section Main
variable {n d : ℕ} (A : Fin n → ((Fin d → ℝ) →ₗ[ℝ] ℝ))

def KK (σ F : Finset (Fin n)) : Code n :=
  {t | t ⊆ F ∧ ∃ x : Fin d → ℝ, ∀ i ∈ t ∪ σ, 0 < A i x}

lemma KK_simplicial (σ F : Finset (Fin n)) : IsSimplicial (KK A σ F) := by
  rintro t ⟨htF, x, hx⟩ s hst
  refine ⟨hst.trans htF, x, fun i hi => hx i ?_⟩
  rcases Finset.mem_union.mp hi with h | h
  · exact Finset.mem_union_left _ (hst h)
  · exact Finset.mem_union_right _ h

lemma KK_costar (σ F : Finset (Fin n)) (v : Fin n) :
    costar (KK A σ F) v = KK A σ (F.erase v) := by
  ext t
  constructor
  · rintro ⟨⟨htF, hx⟩, hv⟩
    exact ⟨fun i hi => Finset.mem_erase.mpr ⟨fun h => hv (h ▸ hi), htF hi⟩, hx⟩
  · rintro ⟨htF, hx⟩
    exact ⟨⟨fun i hi => (Finset.mem_erase.mp (htF hi)).2, hx⟩,
      fun hv => (Finset.mem_erase.mp (htF hv)).1 rfl⟩

lemma KK_link (σ F : Finset (Fin n)) (v : Fin n) (hv : v ∈ F) :
    vertexLink (KK A σ F) v = KK A (insert v σ) (F.erase v) := by
  ext t
  constructor
  · rintro ⟨⟨htF, _⟩, hvt, _, x, hx⟩
    refine ⟨fun i hi => Finset.mem_erase.mpr ⟨fun h => hvt (h ▸ hi), htF hi⟩, x, ?_⟩
    intro i hi
    apply hx
    simp only [Finset.mem_union, Finset.mem_insert] at hi ⊢
    tauto
  · rintro ⟨htF, x, hx⟩
    have htF' : t ⊆ F := fun i hi => (Finset.mem_erase.mp (htF hi)).2
    have hvt : v ∉ t := fun h => (Finset.mem_erase.mp (htF h)).1 rfl
    refine ⟨⟨htF', x, fun i hi => hx i ?_⟩, hvt, ?_, x, fun i hi => hx i ?_⟩
    · simp only [Finset.mem_union, Finset.mem_insert] at hi ⊢; tauto
    · exact Finset.insert_subset hv htF'
    · simp only [Finset.mem_union, Finset.mem_insert] at hi ⊢; tauto

lemma KK_collapsible (F : Finset (Fin n)) : ∀ σ : Finset (Fin n),
    (∃ x : Fin d → ℝ, ∀ i ∈ σ, 0 < A i x) →
    (∀ x : Fin d → ℝ, (∀ i ∈ σ, 0 < A i x) → ∃ j ∈ F, 0 < A j x) →
    Collapsible (KK A σ F) := by
  induction F using Finset.strongInduction with
  | H F ih =>
  intro σ hW hcov
  by_cases hred : ∃ v ∈ F, ∀ x : Fin d → ℝ, (∀ i ∈ σ, 0 < A i x) → 0 < A v x →
      ∃ j ∈ F.erase v, 0 < A j x
  · obtain ⟨v, hvF, hv⟩ := hred
    have hsub : F.erase v ⊂ F := Finset.erase_ssubset hvF
    apply collapsible_of_link_costar (KK A σ F) v (KK_simplicial A σ F)
    · rw [KK_link A σ F v hvF]
      by_cases hW' : ∃ x : Fin d → ℝ, ∀ i ∈ insert v σ, 0 < A i x
      · apply ih _ hsub _ hW'
        intro x hx
        exact hv x (fun i hi => hx i (Finset.mem_insert_of_mem hi))
          (hx v (Finset.mem_insert_self v σ))
      · have : KK A (insert v σ) (F.erase v) = ∅ := by
          ext t
          simp only [Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, x, hx⟩
          exact hW' ⟨x, fun i hi => hx i (Finset.mem_union_right _ hi)⟩
        rw [this]
        exact Relation.ReflTransGen.refl
    · rw [KK_costar A σ F v]
      apply ih _ hsub _ hW
      intro x hx
      obtain ⟨j, hjF, hj⟩ := hcov x hx
      by_cases hjv : j = v
      · subst hjv
        exact hv x hx hj
      · exact ⟨j, Finset.mem_erase.mpr ⟨hjv, hjF⟩, hj⟩
  · push_neg at hred
    have hex : ∀ v, ∃ x : Fin d → ℝ, v ∈ F →
        ((∀ i ∈ σ, 0 < A i x) ∧ 0 < A v x ∧ ∀ j ∈ F.erase v, A j x ≤ 0) := by
      intro v
      by_cases hvF : v ∈ F
      · obtain ⟨x, h1, h2, h3⟩ := hred v hvF
        exact ⟨x, fun _ => ⟨h1, h2, h3⟩⟩
      · exact ⟨0, fun h => absurd h hvF⟩
    choose X hX using hex
    have hsumeq : ∀ (c : Fin n → ℝ) (k : Fin n),
        A k (∑ u ∈ F, c u • X u) = ∑ u ∈ F, A k (X u) * c u := by
      intro c k
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [map_smul, smul_eq_mul, mul_comm]
    have hinW : ∀ c : Fin n → ℝ, (∀ u ∈ F, 0 ≤ c u) → (∃ u ∈ F, c u ≠ 0) →
        ∀ i ∈ σ, 0 < A i (∑ u ∈ F, c u • X u) := by
      intro c hc hnz i hi
      rw [hsumeq]
      obtain ⟨u, huF, hcu⟩ := hnz
      apply Finset.sum_pos'
      · intro w hw
        exact mul_nonneg ((hX w hw).1 i hi).le (hc w hw)
      · exact ⟨u, huF, mul_pos ((hX u huF).1 i hi) (lt_of_le_of_ne (hc u huF) (Ne.symm hcu))⟩
    obtain ⟨c, hc0, hcpos⟩ := zmat F (fun j u => A j (X u))
      (fun j hj u hu hju => (hX u hu).2.2 j (Finset.mem_erase.mpr ⟨hju, hj⟩))
      (fun c hc hnz => by
        obtain ⟨j, hjF, hj⟩ := hcov _ (hinW c hc hnz)
        exact ⟨j, hjF, by rw [hsumeq] at hj; exact hj⟩)
    obtain ⟨x0, hx0⟩ := hW
    obtain ⟨j0, hj0F, _⟩ := hcov x0 hx0
    have hnz : ∃ u ∈ F, c u ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      have := hcpos j0 hj0F
      rw [Finset.sum_eq_zero (fun u hu => by rw [hcon u hu, mul_zero])] at this
      exact lt_irrefl 0 this
    set y := ∑ u ∈ F, c u • X u with hy
    have hyW := hinW c hc0 hnz
    have hyF : ∀ j ∈ F, 0 < A j y := by
      intro j hj
      rw [hy, hsumeq]
      exact hcpos j hj
    have hK : KK A σ F = {t | t ⊆ F} := by
      ext t
      constructor
      · rintro ⟨htF, _⟩; exact htF
      · intro htF
        refine ⟨htF, y, fun i hi => ?_⟩
        rcases Finset.mem_union.mp hi with h | h
        · exact hyF i (htF h)
        · exact hyW i h
    rw [hK]
    exact simplex_collapsible F ⟨j0, hj0F⟩

end Main

lemma realSign_eq_pos (r : ℝ) : realSign r = SignType.pos ↔ 0 < r := by
  unfold realSign
  split_ifs with h1 h2
  · simp only [reduceCtorEq, false_iff]; linarith
  · simp [h2]
  · simp only [reduceCtorEq, false_iff]; exact h2

lemma realSign_eq_one (r : ℝ) : realSign r = (1 : SignType) ↔ 0 < r := realSign_eq_pos r

end T02Cov

theorem solution
    (n d : ℕ) (A : Fin n → ((Fin d → ℝ) →ₗ[ℝ] ℝ)) :
    LocallyGreat (positiveCode (linearCovectors A)) := by
  classical
  have memC : ∀ c : Finset (Fin n), c ∈ positiveCode (linearCovectors A) ↔
      ∃ x : Fin d → ℝ, c = Finset.univ.filter (fun i => 0 < A i x) := by
    intro c
    constructor
    · rintro ⟨X, ⟨x, hX⟩, rfl⟩
      refine ⟨x, ?_⟩
      ext i
      simp [hX i, T02Cov.realSign_eq_one]
    · rintro ⟨x, rfl⟩
      refine ⟨fun i => realSign (A i x), ⟨x, fun i => rfl⟩, ?_⟩
      ext i
      simp [T02Cov.realSign_eq_one]
  have memD : ∀ s : Finset (Fin n), s ∈ simplicialClosure (positiveCode (linearCovectors A)) ↔
      ∃ x : Fin d → ℝ, ∀ i ∈ s, 0 < A i x := by
    intro s
    constructor
    · rintro ⟨c, hc, hsc⟩
      obtain ⟨x, rfl⟩ := (memC c).1 hc
      exact ⟨x, fun i hi => by simpa using hsc hi⟩
    · rintro ⟨x, hx⟩
      exact ⟨_, (memC _).2 ⟨x, rfl⟩, fun i hi => by simpa using hx i hi⟩
  intro s hs hsC
  have hlink : faceLink (simplicialClosure (positiveCode (linearCovectors A))) s
      = T02Cov.KK A s (Finset.univ \ s) := by
    ext t
    simp only [faceLink, T02Cov.KK, Set.mem_setOf_eq, memD]
    constructor
    · rintro ⟨_, hdis, x, hx⟩
      refine ⟨fun i hi => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun his => Finset.disjoint_left.mp hdis hi his⟩, x, hx⟩
    · rintro ⟨hts, x, hx⟩
      refine ⟨⟨x, fun i hi => hx i (Finset.mem_union_left _ hi)⟩, ?_, x, hx⟩
      exact Finset.disjoint_left.mpr fun i hi his => (Finset.mem_sdiff.mp (hts hi)).2 his
  rw [hlink]
  apply T02Cov.KK_collapsible A _ s ((memD s).1 hs)
  intro x hx
  by_contra hcon
  push_neg at hcon
  apply hsC
  rw [memC]
  refine ⟨x, ?_⟩
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · exact hx i
  · intro hi
    by_contra his
    exact absurd hi (not_lt.mpr (hcon i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, his⟩)))
