-- Prove2me | solution 1 for GroupLabeledMatroid.Proximity.Supplement.filtered_rank_drop
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T04:30:57.82553+00:00
-- url     : https://prove2.me/submissions/b24216de-0e9d-4808-a373-867f35422f5c

import Definitions.hex_7e.hex_85.Def_GroupLabeledMatroid_Proximity_ContractionFiltration

open GroupLabeledMatroid.Proximity

set_option linter.unusedSectionVars false

namespace P2M_SUPP

variable {E G : Type*} [Fintype E] [DecidableEq E] [AddCommGroup G] [DecidableEq G]

lemma coe_ground (M : Matroid E) : ((ground M : Finset E) : Set E) = M.E := by
  unfold ground; simp

lemma colorClass_sub (M : Matroid E) (ℓ : E → G) (h : G) :
    ((colorClass M ℓ h : Finset E) : Set E) ⊆ M.E := by
  intro x hx
  rw [← coe_ground M]
  unfold colorClass at hx
  simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hx
  exact_mod_cast hx.1

lemma basePrefix_succ {r : ℕ} (b : Fin r → E) (i : Fin r) :
    basePrefix b (i.val + 1) = insert (b i) (basePrefix b i.val) := by
  ext x
  simp only [basePrefix, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
    · exact Or.inr ⟨j, h, rfl⟩
    · left; congr 1; exact Fin.ext h
  · rintro (rfl | ⟨j, hj, rfl⟩)
    · exact ⟨i, Nat.lt_succ_self _, rfl⟩
    · exact ⟨j, Nat.lt_succ_of_lt hj, rfl⟩

lemma stageMinor_succ {r : ℕ} (M : Matroid E) (b : Fin r → E) (i : Fin r) :
    stageMinor M b (i.val + 1) = (stageMinor M b i.val).contract {b i} := by
  unfold stageMinor
  rw [Matroid.contract_contract, basePrefix_succ, Finset.coe_insert, Set.insert_eq,
    Set.union_comm]

lemma prefix_subset {r : ℕ} {c : E → ℝ} {B : Finset E} {b : Fin r → E}
    (horder : IsCostOrder c B b) (k : ℕ) : basePrefix b k ⊆ B := by
  intro x hx
  simp only [basePrefix, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨j, -, rfl⟩ := hx
  rw [← horder.2.1]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

lemma b_notMem_prefix {r : ℕ} {c : E → ℝ} {B : Finset E} {b : Fin r → E}
    (horder : IsCostOrder c B b) (i : Fin r) : b i ∉ basePrefix b i.val := by
  intro hx
  simp only [basePrefix, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  obtain ⟨j, hj, hji⟩ := hx
  have := horder.1 hji
  subst this
  exact lt_irrefl _ hj

lemma indep_b {r : ℕ} (M : Matroid E) {c : E → ℝ} {B : Finset E} {b : Fin r → E}
    (hB : M.IsBase (B : Set E)) (horder : IsCostOrder c B b) (i : Fin r) :
    (stageMinor M b i.val).Indep {b i} := by
  unfold stageMinor
  have hp : M.Indep (basePrefix b i.val : Set E) :=
    hB.indep.subset (by exact_mod_cast prefix_subset horder i.val)
  rw [hp.contract_indep_iff]
  refine ⟨Set.disjoint_singleton_left.2 (by exact_mod_cast b_notMem_prefix horder i), ?_⟩
  apply hB.indep.subset
  intro x hx
  rcases hx with hx | hx
  · rw [Set.mem_singleton_iff.1 hx, ← horder.2.1]
    simp
  · exact_mod_cast prefix_subset horder i.val hx

/-- rank in a single-element contraction. -/
lemma eRk_contract_single (N : Matroid E) (e : E) (he : N.Indep {e}) (X : Set E)
    (hX : X ⊆ (N.contract {e}).E) :
    (N.contract {e}).eRk X + 1 = N.eRk (X ∪ {e}) := by
  obtain ⟨J, hJ⟩ := (N.contract {e}).exists_isBasis X hX
  have hJ' := he.union_isBasis_union_of_contract_isBasis hJ
  have hdisj : Disjoint J {e} := by
    have := hJ.indep.subset_ground
    rw [Matroid.contract_ground] at this
    exact Set.disjoint_of_subset_left this Set.disjoint_sdiff_left
  rw [← hJ.encard_eq_eRk, ← hJ'.encard_eq_eRk, Set.encard_union_eq hdisj, Set.encard_singleton]

lemma eRk_ne_top (N : Matroid E) (X : Finset E) : N.eRk (X : Set E) ≠ ⊤ := by
  have := N.eRk_le_encard (X : Set E)
  have h2 : (X : Set E).encard ≠ ⊤ := (Set.toFinite _).encard_lt_top.ne
  exact ne_top_of_le_ne_top h2 this

lemma stageR_sub {r : ℕ} (M : Matroid E) (ℓ : E → G) (c : E → ℝ) (b : Fin r → E) (k : ℕ)
    (h : G) : stageR M ℓ c b k h ⊆ stageColor M ℓ b k h := by
  unfold stageR
  split_ifs
  · exact Finset.filter_subset _ _
  · exact le_rfl

lemma stageR_ground {r : ℕ} (M : Matroid E) (ℓ : E → G) (c : E → ℝ) (b : Fin r → E) (k : ℕ)
    (h : G) : ((stageR M ℓ c b k h : Finset E) : Set E) ⊆ (stageMinor M b k).E := by
  intro x hx
  have hx' := stageR_sub M ℓ c b k h hx
  unfold stageColor at hx'
  rw [Finset.mem_sdiff] at hx'
  unfold stageMinor
  rw [Matroid.contract_ground]
  exact ⟨colorClass_sub M ℓ h hx'.1, by exact_mod_cast hx'.2⟩

lemma mem_stageH {r : ℕ} (M : Matroid E) (ℓ : E → G) (c : E → ℝ) (b : Fin r → E) (i : Fin r)
    (h : G) : h ∈ stageH M ℓ c b i ↔ h ∈ (ground M).image ℓ ∧
      b i ∈ (stageMinor M b i.val).closure (stageR M ℓ c b i.val h : Set E) := by
  classical
  unfold stageH; simp only [Finset.mem_filter]

end P2M_SUPP

open P2M_SUPP in
theorem solution {E G : Type*} [Fintype E] [DecidableEq E] [AddCommGroup G] [DecidableEq G]
    (M : Matroid E) (ℓ : E → G) (c : E → ℝ) (B : Finset E)
    (hB : IsUniqueLabelMinimum M ℓ c B) {r : ℕ} (hr : 0 < r)
    (b : Fin r → E) (horder : IsCostOrder c B b) (i : Fin r) (h : G) :
    rankOn (stageMinor M b i.val) (stageR M ℓ c b i.val h) ≤
      rankOn (stageMinor M b (i.val + 1)) (stageR M ℓ c b (i.val + 1) h) +
        (if h ∈ stageH M ℓ c b i then 1 else 0) := by
  set N := stageMinor M b i.val with hN
  set R := stageR M ℓ c b i.val h with hR
  set R' := stageR M ℓ c b (i.val + 1) h with hR'
  have he : N.Indep {b i} := indep_b M hB.1 horder i
  have hsucc : stageMinor M b (i.val + 1) = N.contract {b i} := stageMinor_succ M b i
  -- R ⊆ R' ∪ {b i}
  have hsub : (R : Set E) ⊆ (R' : Set E) ∪ {b i} := by
    intro x hx
    by_cases hxb : x = b i
    · right; exact hxb
    left
    have hx' : x ∈ R := hx
    rw [hR] at hx'
    unfold stageR at hx'
    rw [dif_pos i.isLt, Finset.mem_filter] at hx'
    obtain ⟨hxc, hxcost⟩ := hx'
    have hxc' : x ∈ stageColor M ℓ b (i.val + 1) h := by
      unfold stageColor at hxc ⊢
      rw [Finset.mem_sdiff] at hxc ⊢
      refine ⟨hxc.1, ?_⟩
      rw [basePrefix_succ, Finset.mem_insert]
      push Not
      exact ⟨hxb, hxc.2⟩
    show x ∈ R'
    rw [hR']
    unfold stageR
    split_ifs with hk
    · rw [Finset.mem_filter]
      refine ⟨hxc', le_trans hxcost ?_⟩
      have : (⟨i.val, i.isLt⟩ : Fin r) ≤ ⟨i.val + 1, hk⟩ := Fin.mk_le_mk.2 (Nat.le_succ _)
      have := horder.2.2 this
      simpa using this
    · exact hxc'
  have hR'g : (R' : Set E) ⊆ (N.contract {b i}).E := by
    rw [← hsucc]; exact stageR_ground M ℓ c b _ h
  have hrank := eRk_contract_single N (b i) he (R' : Set E) hR'g
  rw [← hsucc] at hrank
  -- key ENat inequality
  have key : N.eRk (R : Set E) ≤ (stageMinor M b (i.val + 1)).eRk (R' : Set E) +
      (if h ∈ stageH M ℓ c b i then 1 else 0) := by
    split_ifs with hH
    · calc N.eRk (R : Set E) ≤ N.eRk ((R' : Set E) ∪ {b i}) := N.eRk_mono hsub
        _ = _ := hrank.symm
    · have hncl : b i ∉ N.closure (R : Set E) := by
        intro hcl
        apply hH
        rw [mem_stageH]
        refine ⟨?_, hcl⟩
        by_cases hne : R.Nonempty
        · obtain ⟨x, hx⟩ := hne
          have hx2 := stageR_sub M ℓ c b i.val h hx
          unfold stageColor colorClass at hx2
          simp only [Finset.mem_sdiff, Finset.mem_filter] at hx2
          exact Finset.mem_image.2 ⟨x, hx2.1.1, hx2.1.2⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          rw [hne, Finset.coe_empty] at hcl
          exact absurd (by simpa using hcl) (he.notMem_closure_sdiff_of_mem (Set.mem_singleton _))
      have hins := N.eRk_insert_eq_add_one (X := (R : Set E))
        ⟨he.subset_ground (Set.mem_singleton _), hncl⟩
      have h2 : N.eRk (insert (b i) (R : Set E)) ≤ N.eRk ((R' : Set E) ∪ {b i}) := by
        apply N.eRk_mono
        intro x hx
        rcases hx with rfl | hx
        · right; rfl
        · exact hsub hx
      rw [hins, ← hrank] at h2
      have hfin : N.eRk (R : Set E) ≠ ⊤ := eRk_ne_top N R
      have hfin' : (stageMinor M b (i.val + 1)).eRk (R' : Set E) ≠ ⊤ := eRk_ne_top _ R'
      rw [← ENat.natCast_toNat hfin, ← ENat.natCast_toNat hfin'] at h2 ⊢
      norm_cast at h2 ⊢
      omega
  unfold rankOn
  have hfin : N.eRk (R : Set E) ≠ ⊤ := eRk_ne_top N R
  have hfin' : (stageMinor M b (i.val + 1)).eRk (R' : Set E) ≠ ⊤ := eRk_ne_top _ R'
  rw [← ENat.natCast_toNat hfin, ← ENat.natCast_toNat hfin'] at key
  split_ifs at key ⊢ <;> norm_cast at key
