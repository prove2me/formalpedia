-- Prove2me | solution 1 for LocalDecodersFT.corollary_3_12
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:04:30.753015+00:00
-- url     : https://prove2.me/submissions/b375bf65-09f1-4b28-9e8a-71bf53630b09

import Mathlib
import Definitions.hex_72.hex_64.Def_LocalDecodersFT_CADecoder

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open LocalDecodersFT

namespace LocalDecodersFT
namespace C312

variable {D ne nm q L : ℕ}

lemma tdist_comm (x y : Site D L) : tdist x y = tdist y x := by
  unfold tdist
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← neg_sub, ZMod.natAbs_valMinAbs_neg]

lemma qdist_comm (u v : Qb D L ne) : qdist u v = qdist v u := tdist_comm _ _

lemma le_diam {α : Type*} [DecidableEq α] (d : α → α → ℕ) {C : Finset α} {u v : α}
    (hu : u ∈ C) (hv : v ∈ C) : d u v ≤ diam d C := by
  unfold diam
  exact (Finset.le_sup (f := fun v => d u v) hv).trans
    (Finset.le_sup (f := fun u => C.sup fun v => d u v) hu)

lemma netCorr_zero (A : CARule D ne nm q) (mu : ℝ) (hdec : A.ClusterDecouplingWith L mu) :
    A.netCorr L 0 = 0 := by
  have h := hdec 1 le_rfl 0 0 (fun qb h => absurd rfl h)
  have hr : ∀ B : Set (Site D L), CARule.restrict (0 : Qb D L ne → ZMod 2) B = 0 := by
    intro B
    funext qb
    simp [CARule.restrict]
  rw [hr, hr] at h
  have h2 : A.netCorr L 0 + A.netCorr L 0 = A.netCorr L 0 + 0 := by
    rw [add_zero]
    exact h.symm
  exact add_left_cancel h2

/-- one application of cluster decoupling: a `(W, B)`-cluster `C` of `M` with `B ≥ (1+μ) W`
splits off. -/
lemma decouple_step (A : CARule D ne nm q) (mu : ℝ) (hmu : 1 ≤ mu)
    (hdec : A.ClusterDecouplingWith L mu) (M C : Finset (Qb D L ne)) (W B : ℝ)
    (hC : IsCluster qdist M C W B) (hW : 1 ≤ W) (hWB : (1 + mu) * W ≤ B) :
    A.netCorr L (indicator M) = A.netCorr L (indicator C) + A.netCorr L (indicator (M \ C)) := by
  classical
  obtain ⟨⟨v0, hv0⟩, hCM, hdiam, hsep⟩ := hC
  set x := v0.1
  have hin : ∀ u ∈ C, (tdist x u.1 : ℝ) ≤ W := by
    intro u hu
    have h1 : qdist v0 u ≤ diam qdist C := le_diam qdist hv0 hu
    have h2 : (qdist v0 u : ℝ) ≤ diam qdist C := by exact_mod_cast h1
    exact h2.trans hdiam
  have hout : ∀ u ∈ M \ C, mu * W < (tdist x u.1 : ℝ) := by
    intro u hu
    have h1 := hsep u hu v0 hv0
    have h2 : (tdist x u.1 : ℝ) = (qdist u v0 : ℝ) := by
      rw [qdist_comm]
      rfl
    rw [h2]
    have h3 : mu * W < B := by nlinarith
    linarith
  have hball_in : ∀ u ∈ C, u.1 ∈ ball x W := fun u hu => hin u hu
  have hball_in' : ∀ u ∈ C, u.1 ∈ ball x (mu * W) := by
    intro u hu
    have := hin u hu
    show (tdist x u.1 : ℝ) ≤ mu * W
    nlinarith
  have hball_out : ∀ u ∈ M \ C, u.1 ∉ ball x (mu * W) := by
    intro u hu h
    have := hout u hu
    have h' : (tdist x u.1 : ℝ) ≤ mu * W := h
    linarith
  have hball_out' : ∀ u ∈ M \ C, u.1 ∉ ball x W := by
    intro u hu h
    have := hout u hu
    have h' : (tdist x u.1 : ℝ) ≤ W := h
    nlinarith
  have hann : ∀ qb, indicator M qb ≠ 0 → qb.1 ∉ ball x (mu * W) \ ball x W := by
    intro qb hqb hmem
    have hqM : qb ∈ M := by
      by_contra h
      apply hqb
      simp [indicator, h]
    by_cases hqC : qb ∈ C
    · exact hmem.2 (hball_in qb hqC)
    · exact hball_out qb (Finset.mem_sdiff.mpr ⟨hqM, hqC⟩) hmem.1
  have h := hdec W hW x (indicator M) hann
  have e1 : CARule.restrict (indicator M) (ball x W) = indicator C := by
    funext qb
    simp only [CARule.restrict, indicator]
    by_cases hqC : qb ∈ C
    · rw [if_pos (hball_in qb hqC), if_pos (hCM hqC), if_pos hqC]
    · rw [if_neg hqC]
      by_cases hqM : qb ∈ M
      · rw [if_neg (hball_out' qb (Finset.mem_sdiff.mpr ⟨hqM, hqC⟩))]
      · split_ifs <;> rfl
  have e2 : CARule.restrict (indicator M) (ball x (mu * W))ᶜ = indicator (M \ C) := by
    funext qb
    simp only [CARule.restrict, indicator]
    by_cases hqC : qb ∈ C
    · have : qb ∉ M \ C := fun h => (Finset.mem_sdiff.mp h).2 hqC
      rw [if_neg this, if_neg (fun h => h (hball_in' qb hqC))]
    · by_cases hqM : qb ∈ M
      · have hd : qb ∈ M \ C := Finset.mem_sdiff.mpr ⟨hqM, hqC⟩
        rw [if_pos hd, if_pos (Set.mem_compl (hball_out qb hd)), if_pos hqM]
      · have : qb ∉ M \ C := fun h => hqM (Finset.mem_sdiff.mp h).1
        rw [if_neg this, if_neg hqM]
        split_ifs <;> rfl
  rw [h, e1, e2]

lemma cluster_eq_or_disj {α : Type*} [DecidableEq α] (d : α → α → ℕ) (M C1 C2 : Finset α)
    (W B : ℝ) (hWB : W < B) (h1 : IsCluster d M C1 W B) (h2 : IsCluster d M C2 W B)
    (hne : C1 ≠ C2) : Disjoint C1 C2 := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  apply hne
  obtain ⟨_, hC1M, hd1, hs1⟩ := h1
  obtain ⟨_, hC2M, hd2, hs2⟩ := h2
  apply Finset.Subset.antisymm
  · intro u hu
    by_contra hu2
    have hsep := hs2 u (Finset.mem_sdiff.mpr ⟨hC1M hu, hu2⟩) v hv2
    have hdu : (d u v : ℝ) ≤ diam d C1 := by exact_mod_cast le_diam d hu hv1
    linarith
  · intro u hu
    by_contra hu1
    have hsep := hs1 u (Finset.mem_sdiff.mpr ⟨hC2M hu, hu1⟩) v hv1
    have hdu : (d u v : ℝ) ≤ diam d C2 := by exact_mod_cast le_diam d hu hv2
    linarith

/-- splitting off all the clusters of one level -/
lemma level_step (A : CARule D ne nm q) (mu : ℝ) (hmu : 1 ≤ mu)
    (hdec : A.ClusterDecouplingWith L mu) (β γ : ℝ) (n : ℕ) (N : Finset (Qb D L ne)) (k : ℕ)
    (hW : 1 ≤ wScale β n k) (hWB : (1 + mu) * wScale β n k ≤ bScale β γ n k) :
    A.netCorr L (indicator (levelSet qdist β γ n N k)) =
      ∑ C ∈ kClusters qdist β γ n N k, A.netCorr L (indicator C) +
        A.netCorr L (indicator (levelSet qdist β γ n N (k + 1))) := by
  classical
  set M := levelSet qdist β γ n N k with hM
  set W := wScale β n k
  set B := bScale β γ n k
  have hWB' : W < B := by nlinarith
  have hclus : ∀ C ∈ kClusters qdist β γ n N k, IsCluster qdist M C W B := by
    intro C hC
    unfold kClusters at hC
    exact (Finset.mem_filter.mp hC).2
  have key : ∀ cs : Finset (Finset (Qb D L ne)), cs ⊆ kClusters qdist β γ n N k →
      A.netCorr L (indicator M) =
        (∑ C ∈ cs, A.netCorr L (indicator C)) + A.netCorr L (indicator (M \ cs.biUnion id)) := by
    intro cs
    refine Finset.induction_on cs ?_ ?_
    · intro _
      simp
    · intro C cs hC ih hsub
      have hCk : C ∈ kClusters qdist β γ n N k := hsub (Finset.mem_insert_self _ _)
      have ih' := ih (fun x hx => hsub (Finset.mem_insert_of_mem hx))
      have hCcl := hclus C hCk
      have hdisj : ∀ C' ∈ cs, Disjoint C C' := by
        intro C' hC'
        have hC'k : C' ∈ kClusters qdist β γ n N k := hsub (Finset.mem_insert_of_mem hC')
        exact cluster_eq_or_disj qdist M C C' W B hWB' hCcl (hclus C' hC'k)
          (fun h => hC (h ▸ hC'))
      have hCcl' : IsCluster qdist (M \ cs.biUnion id) C W B := by
        obtain ⟨hne, hCM, hd, hs⟩ := hCcl
        refine ⟨hne, ?_, hd, ?_⟩
        · intro u hu
          rw [Finset.mem_sdiff]
          refine ⟨hCM hu, ?_⟩
          rw [Finset.mem_biUnion]
          rintro ⟨C', hC', huC'⟩
          exact Finset.disjoint_left.mp (hdisj C' hC') hu huC'
        · intro u hu v hv
          rw [Finset.mem_sdiff, Finset.mem_sdiff] at hu
          exact hs u (Finset.mem_sdiff.mpr ⟨hu.1.1, hu.2⟩) v hv
      have hstep := decouple_step A mu hmu hdec (M \ cs.biUnion id) C W B hCcl' hW hWB
      have hset : (M \ cs.biUnion id) \ C = M \ (insert C cs).biUnion id := by
        ext u
        simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert, id]
        constructor
        · rintro ⟨⟨huM, hu1⟩, hu2⟩
          refine ⟨huM, ?_⟩
          rintro ⟨C', hC' | hC', huC'⟩
          · exact hu2 (hC' ▸ huC')
          · exact hu1 ⟨C', hC', huC'⟩
        · rintro ⟨huM, hu⟩
          exact ⟨⟨huM, fun ⟨C', hC', huC'⟩ => hu ⟨C', Or.inr hC', huC'⟩⟩,
            fun huC => hu ⟨C, Or.inl rfl, huC⟩⟩
      rw [Finset.sum_insert hC, ih', hstep, hset]
      abel
  have hlast : M \ (kClusters qdist β γ n N k).biUnion id = levelSet qdist β γ n N (k + 1) := by
    ext u
    rw [levelSet, ← hM, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_biUnion]
    simp only [id]
    constructor
    · rintro ⟨huM, hu⟩
      refine ⟨huM, ?_⟩
      rintro ⟨C, hC, huC⟩
      apply hu
      refine ⟨C, ?_, huC⟩
      unfold kClusters
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hC.2.1, hC⟩
    · rintro ⟨huM, hu⟩
      refine ⟨huM, ?_⟩
      rintro ⟨C, hC, huC⟩
      exact hu ⟨C, hclus C hC, huC⟩
  rw [key _ (Finset.Subset.refl _), hlast]

theorem main (A : CARule D ne nm q) [NeZero L] (mu : ℝ) (hmu : 1 ≤ mu)
    (hdec : A.ClusterDecouplingWith L mu) (β γ : ℝ) (n : ℕ) (hpar : SparsityParams β γ n)
    (hbw : ∀ k, (1 + mu) * wScale β n k ≤ bScale β γ n k) (hw0 : 1 ≤ wScale β n 0)
    (N : Finset (Qb D L ne)) (K : ℕ) (hK : levelSet qdist β γ n N K = ∅) :
    A.netCorr L (indicator N) =
      ∑ k ∈ Finset.range K, ∑ C ∈ kClusters qdist β γ n N k, A.netCorr L (indicator C) := by
  classical
  have hn : (1 : ℝ) ≤ n := by
    have := hpar.2.2.1
    exact_mod_cast this
  have hβ : 0 < β := hpar.1
  have hW : ∀ k, 1 ≤ wScale β n k := by
    intro k
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ k := one_le_pow₀ hn
    unfold wScale at hw0 ⊢
    simp only [pow_zero, mul_one] at hw0
    nlinarith
  have key : ∀ K' : ℕ, A.netCorr L (indicator N) =
      ∑ k ∈ Finset.range K', ∑ C ∈ kClusters qdist β γ n N k, A.netCorr L (indicator C) +
        A.netCorr L (indicator (levelSet qdist β γ n N K')) := by
    intro K'
    induction K' with
    | zero => simp [levelSet]
    | succ K' ih =>
      rw [ih, level_step A mu hmu hdec β γ n N K' (hW K') (hbw K'), Finset.sum_range_succ]
      abel
  rw [key K, hK]
  have h0 : indicator (∅ : Finset (Qb D L ne)) = 0 := by
    funext qb
    simp [indicator]
  rw [h0, netCorr_zero A mu hdec, add_zero]

end C312
end LocalDecodersFT

namespace LocalDecodersFT
namespace C312

variable {D ne nm q L : ℕ}

lemma tdist_triangle (x y z : Site D L) : tdist x z ≤ tdist x y + tdist y z := by
  unfold tdist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun i _ => ?_)
  have h : x i - z i = (x i - y i) + (y i - z i) := by ring
  rw [h]
  exact (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)

lemma tdist_le [NeZero L] (x y : Site D L) : tdist x y ≤ D * L := by
  unfold tdist
  calc ∑ i, ((x i - y i).valMinAbs).natAbs ≤ ∑ _i : Fin D, L :=
        Finset.sum_le_sum (fun i _ => (ZMod.natAbs_valMinAbs_le _).trans (Nat.div_le_self _ _))
    _ = D * L := by simp

/-- on the finite torus every level set eventually vanishes -/
lemma levels_vanish [NeZero L] (β γ : ℝ) (n : ℕ) (hpar : SparsityParams β γ n)
    (hw0 : 1 ≤ wScale β n 0) (N : Finset (Qb D L ne)) :
    levelSet qdist β γ n N (D * L + 1) = ∅ := by
  classical
  set k := D * L
  have hn2 : (2 : ℝ) ≤ n := by
    obtain ⟨hβ, hγ, hn0, h1, h2⟩ := hpar
    by_contra hlt
    push Not at hlt
    have hn1 : n = 1 := by
      have : n < 2 := by exact_mod_cast hlt
      omega
    subst hn1
    simp at h1
    linarith
  have hwk : ((D * L : ℕ) : ℝ) ≤ wScale β n k := by
    unfold wScale at hw0 ⊢
    simp only [pow_zero, mul_one] at hw0
    have h1 : (2 : ℝ) ^ k ≤ (n : ℝ) ^ k := pow_le_pow_left₀ (by norm_num) hn2 k
    have h2 : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self
    have h3 : (0 : ℝ) ≤ (n : ℝ) ^ k := by positivity
    nlinarith
  rw [levelSet]
  apply Finset.filter_false_of_mem
  intro x hx hncl
  apply hncl
  refine ⟨levelSet qdist β γ n N k, ⟨⟨x, hx⟩, Finset.Subset.refl _, ?_, ?_⟩, hx⟩
  · have : diam qdist (levelSet qdist β γ n N k) ≤ D * L := by
      unfold diam
      apply Finset.sup_le
      intro u _
      apply Finset.sup_le
      intro v _
      exact tdist_le u.1 v.1
    have h' : (diam qdist (levelSet qdist β γ n N k) : ℝ) ≤ ((D * L : ℕ) : ℝ) := by
      exact_mod_cast this
    linarith
  · intro u hu
    simp at hu

/-- indicator additivity over the clusters of one level -/
lemma ind_level_step (mu : ℝ) (hmu : 1 ≤ mu) (β γ : ℝ) (n : ℕ) (N : Finset (Qb D L ne))
    (k : ℕ) (hW : 1 ≤ wScale β n k) (hWB : (1 + mu) * wScale β n k ≤ bScale β γ n k) :
    indicator (levelSet qdist β γ n N k) =
      ∑ C ∈ kClusters qdist β γ n N k, indicator C +
        indicator (levelSet qdist β γ n N (k + 1)) := by
  classical
  set M := levelSet qdist β γ n N k with hM
  set W := wScale β n k
  set B := bScale β γ n k
  have hWB' : W < B := by nlinarith
  have hclus : ∀ C ∈ kClusters qdist β γ n N k, IsCluster qdist M C W B := by
    intro C hC
    unfold kClusters at hC
    exact (Finset.mem_filter.mp hC).2
  have hsplit : ∀ M' C : Finset (Qb D L ne), C ⊆ M' →
      indicator M' = indicator C + indicator (M' \ C) := by
    intro M' C hCM
    funext qb
    simp only [indicator, Pi.add_apply, Finset.mem_sdiff]
    by_cases h1 : qb ∈ C
    · rw [if_pos (hCM h1), if_pos h1, if_neg (fun h => h.2 h1), add_zero]
    · rw [if_neg h1, zero_add]
      by_cases h2 : qb ∈ M'
      · rw [if_pos h2, if_pos ⟨h2, h1⟩]
      · rw [if_neg h2, if_neg (fun h => h2 h.1)]
  have key : ∀ cs : Finset (Finset (Qb D L ne)), cs ⊆ kClusters qdist β γ n N k →
      indicator M = (∑ C ∈ cs, indicator C) + indicator (M \ cs.biUnion id) := by
    intro cs
    refine Finset.induction_on cs ?_ ?_
    · intro _
      simp
    · intro C cs hC ih hsub
      have hCk : C ∈ kClusters qdist β γ n N k := hsub (Finset.mem_insert_self _ _)
      have ih' := ih (fun x hx => hsub (Finset.mem_insert_of_mem hx))
      have hCcl := hclus C hCk
      have hdisj : ∀ C' ∈ cs, Disjoint C C' := by
        intro C' hC'
        have hC'k : C' ∈ kClusters qdist β γ n N k := hsub (Finset.mem_insert_of_mem hC')
        exact cluster_eq_or_disj qdist M C C' W B hWB' hCcl (hclus C' hC'k)
          (fun h => hC (h ▸ hC'))
      have hsub' : C ⊆ M \ cs.biUnion id := by
        intro u hu
        rw [Finset.mem_sdiff]
        refine ⟨hCcl.2.1 hu, ?_⟩
        rw [Finset.mem_biUnion]
        rintro ⟨C', hC', huC'⟩
        exact Finset.disjoint_left.mp (hdisj C' hC') hu huC'
      have hstep := hsplit (M \ cs.biUnion id) C hsub'
      have hset : (M \ cs.biUnion id) \ C = M \ (insert C cs).biUnion id := by
        ext u
        simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_insert, id]
        constructor
        · rintro ⟨⟨huM, hu1⟩, hu2⟩
          refine ⟨huM, ?_⟩
          rintro ⟨C', hC' | hC', huC'⟩
          · exact hu2 (hC' ▸ huC')
          · exact hu1 ⟨C', hC', huC'⟩
        · rintro ⟨huM, hu⟩
          exact ⟨⟨huM, fun ⟨C', hC', huC'⟩ => hu ⟨C', Or.inr hC', huC'⟩⟩,
            fun huC => hu ⟨C, Or.inl rfl, huC⟩⟩
      rw [Finset.sum_insert hC, ih', hstep, hset]
      abel
  have hlast : M \ (kClusters qdist β γ n N k).biUnion id = levelSet qdist β γ n N (k + 1) := by
    ext u
    rw [levelSet, ← hM, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_biUnion]
    simp only [id]
    constructor
    · rintro ⟨huM, hu⟩
      refine ⟨huM, ?_⟩
      rintro ⟨C, hC, huC⟩
      apply hu
      refine ⟨C, ?_, huC⟩
      unfold kClusters
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨hC.2.1, hC⟩
    · rintro ⟨huM, hu⟩
      refine ⟨huM, ?_⟩
      rintro ⟨C, hC, huC⟩
      exact hu ⟨C, hclus C hC, huC⟩
  rw [key _ (Finset.Subset.refl _), hlast]

lemma cluster_stab [NeZero L] (A : CARule D ne nm q) (hA : IsCADecoder A L) (lam : ℝ)
    (hlam : 1 ≤ lam) (hcl : A.ClusterErosionWith L lam) (C : Finset (Qb D L ne)) (W : ℝ)
    (hW : 1 ≤ W) (hne : C.Nonempty) (hdiam : (diam qdist C : ℝ) ≤ W)
    (hcut : RealLtENat (2 * lam * W) (A.code.dX (L := L))) :
    A.netCorr L (indicator C) + indicator C ∈ A.code.xStab := by
  classical
  obtain ⟨v0, hv0⟩ := hne
  set x := v0.1
  set E := indicator C with hE
  have hsupp : CARule.SuppIn E (ball x W) := by
    intro qb hqb
    have hqC : qb ∈ C := by
      by_contra h
      apply hqb
      simp [hE, indicator, h]
    have h1 : qdist v0 qb ≤ diam qdist C := le_diam qdist hv0 hqC
    have h2 : (qdist v0 qb : ℝ) ≤ diam qdist C := by exact_mod_cast h1
    show (tdist x qb.1 : ℝ) ≤ W
    exact h2.trans hdiam
  obtain ⟨h1, h2, h3⟩ := hcl W hW x E hsupp
  set t0 := ⌈lam * W⌉₊ with ht0def
  have ht0 : lam * W ≤ t0 := Nat.le_ceil _
  have hnet : A.netCorr L E = A.corr E t0 := by
    unfold CARule.netCorr
    have hex : ∃ t0', ∀ t, t0' ≤ t → A.corr E t = A.corr E t0' :=
      ⟨t0, fun t ht => h3 t0 t ht0 ht⟩
    rw [dif_pos hex]
    have hc := hex.choose_spec
    calc A.corr E hex.choose = A.corr E (max hex.choose t0) := (hc _ (le_max_left _ _)).symm
      _ = A.corr E t0 := h3 t0 _ ht0 (le_max_right _ _)
  have hsyn : A.code.synd (A.corr E t0 + E) = 0 := by
    funext y
    have hT : A.corr E (t0 + 1) = A.corr E t0 := h3 t0 (t0 + 1) ht0 (Nat.le_succ _)
    have hc := hA.syndrome_consistent E (t0 + 1) y
    rw [hT, add_comm E] at hc
    rw [Pi.zero_apply, ← hc]
    by_contra hs
    have := (h1 (t0 + 1) y (Or.inl hs)).2
    push_cast at this
    linarith
  rw [hnet]
  by_contra hnot
  set u := A.corr E t0 + E with hu
  have hlog : A.code.IsNontrivialXLogical u := ⟨hsyn, hnot⟩
  have hdX : A.code.dX (L := L) ≤
      (diam (fun a b : Qb D L ne => tdist a.1 b.1) (Finset.univ.filter fun q => u q ≠ 0) : ℕ∞) :=
    iInf₂_le u hlog
  have hball : ∀ qb, u qb ≠ 0 → (tdist x qb.1 : ℝ) ≤ lam * W := by
    intro qb hqb
    by_cases hc : A.corr E t0 qb = 0
    · have hEq : E qb ≠ 0 := by
        intro h
        apply hqb
        simp only [hu, Pi.add_apply, hc, h, add_zero]
      have := hsupp qb hEq
      have h' : (tdist x qb.1 : ℝ) ≤ W := this
      nlinarith
    · exact h2 t0 qb hc
  have hdiam2 : diam (fun a b : Qb D L ne => tdist a.1 b.1)
      (Finset.univ.filter fun q => u q ≠ 0) ≤ ⌊2 * lam * W⌋₊ := by
    unfold diam
    apply Finset.sup_le
    intro a ha
    apply Finset.sup_le
    intro b hb
    rw [Finset.mem_filter] at ha hb
    apply Nat.le_floor
    have e1 := hball a ha.2
    have e2 := hball b hb.2
    have e3 : tdist a.1 b.1 ≤ tdist a.1 x + tdist x b.1 := tdist_triangle _ _ _
    have e4 : tdist a.1 x = tdist x a.1 := tdist_comm _ _
    have e5 : (tdist a.1 b.1 : ℝ) ≤ tdist x a.1 + tdist x b.1 := by
      rw [← e4]
      exact_mod_cast e3
    linarith
  rcases hcut with htop | hlt
  · rw [htop, top_le_iff] at hdX
    exact ENat.natCast_ne_top _ hdX
  · have hne' : A.code.dX (L := L) ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hdX
    have h4 : (A.code.dX (L := L)).toNat ≤
        diam (fun a b : Qb D L ne => tdist a.1 b.1) (Finset.univ.filter fun q => u q ≠ 0) := by
      have := ENat.toNat_le_toNat hdX (ENat.natCast_ne_top _)
      simpa using this
    have h5 : ((A.code.dX (L := L)).toNat : ℝ) ≤ (⌊2 * lam * W⌋₊ : ℝ) := by
      exact_mod_cast h4.trans hdiam2
    have h6 : (⌊2 * lam * W⌋₊ : ℝ) ≤ 2 * lam * W := Nat.floor_le (by positivity)
    linarith

theorem cor [NeZero L] (A : CARule D ne nm q) (hA : IsCADecoder A L) (lam mu : ℝ)
    (hlam : 1 ≤ lam) (hmu : 1 ≤ mu) (hcl : A.ClusterErosionWith L lam)
    (hdec : A.ClusterDecouplingWith L mu) (β γ : ℝ) (n : ℕ) (hpar : SparsityParams β γ n)
    (hbw : ∀ k, (1 + mu) * wScale β n k ≤ bScale β γ n k) (hw0 : 1 ≤ wScale β n 0)
    (N : Finset (Qb D L ne))
    (hN : ∀ k : ℕ, cutoffLevel lam β n (A.code.dX (L := L)) ≤ (k : ℕ∞) →
      levelSet qdist β γ n N k = ∅) :
    A.netCorr L (indicator N) + indicator N ∈ A.code.xStab := by
  classical
  have hn : (1 : ℝ) ≤ n := by
    have := hpar.2.2.1
    exact_mod_cast this
  have hW : ∀ k, 1 ≤ wScale β n k := by
    intro k
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ k := one_le_pow₀ hn
    unfold wScale at hw0 ⊢
    simp only [pow_zero, mul_one] at hw0
    nlinarith
  set K := D * L + 1
  have hK := levels_vanish (ne := ne) β γ n hpar hw0 N
  have h310 := main A mu hmu hdec β γ n hpar hbw hw0 N K hK
  have hind : indicator N =
      ∑ k ∈ Finset.range K, ∑ C ∈ kClusters qdist β γ n N k, indicator C := by
    have key : ∀ K' : ℕ, indicator N =
        ∑ k ∈ Finset.range K', ∑ C ∈ kClusters qdist β γ n N k, indicator C +
          indicator (levelSet qdist β γ n N K') := by
      intro K'
      induction K' with
      | zero => simp [levelSet]
      | succ K' ih =>
        rw [ih, ind_level_step mu hmu β γ n N K' (hW K') (hbw K'), Finset.sum_range_succ]
        abel
    rw [key K, hK]
    have h0 : indicator (∅ : Finset (Qb D L ne)) = 0 := by
      funext qb
      simp [indicator]
    rw [h0, add_zero]
  rw [h310, hind, ← Finset.sum_add_distrib]
  apply Submodule.sum_mem
  intro k _
  rw [← Finset.sum_add_distrib]
  apply Submodule.sum_mem
  intro C hC
  have hCcl : IsCluster qdist (levelSet qdist β γ n N k) C (wScale β n k) (bScale β γ n k) := by
    unfold kClusters at hC
    exact (Finset.mem_filter.mp hC).2
  obtain ⟨hne, hCM, hdiam, _⟩ := hCcl
  have hcut : RealLtENat (2 * lam * wScale β n k) (A.code.dX (L := L)) := by
    have hNk : levelSet qdist β γ n N k ≠ ∅ := by
      intro h
      obtain ⟨v, hv⟩ := hne
      have := hCM hv
      rw [h] at this
      simp at this
    have hlt : (k : ℕ∞) < cutoffLevel lam β n (A.code.dX (L := L)) :=
      lt_of_not_ge (fun h => hNk (hN k h))
    unfold cutoffLevel at hlt
    rw [lt_sSup_iff] at hlt
    obtain ⟨_, ⟨k', hk', rfl⟩, hkk'⟩ := hlt
    have hkk'' : (k : ℕ∞) < (k' : ℕ∞) := hkk'
    exact hk' k (by exact_mod_cast hkk'')
  exact cluster_stab A hA lam hlam hcl C (wScale β n k) (hW k) hne hdiam hcut

end C312
end LocalDecodersFT

theorem solution {D ne nm q L : ℕ} [NeZero L] (A : CARule D ne nm q)
    (hA : IsCADecoder A L) (a b lam mu : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hlam : 1 ≤ lam)
    (hmu : 1 ≤ mu) (hdef : A.DefectErosionWith L a) (hmsg : A.MessageErosionWith L b)
    (hcl : A.ClusterErosionWith L lam) (hdec : A.ClusterDecouplingWith L mu)
    (β γ : ℝ) (n : ℕ) (hpar : SparsityParams β γ n)
    (hbw : ∀ k, (1 + mu) * wScale β n k ≤ bScale β γ n k) (hw0 : 1 ≤ wScale β n 0)
    (N : Finset (Qb D L ne))
    (hN : ∀ k : ℕ, cutoffLevel lam β n (A.code.dX (L := L)) ≤ (k : ℕ∞) →
      levelSet qdist β γ n N k = ∅) :
    A.netCorr L (indicator N) + indicator N ∈ A.code.xStab :=
  LocalDecodersFT.C312.cor A hA lam mu hlam hmu hcl hdec β γ n hpar hbw hw0 N hN
