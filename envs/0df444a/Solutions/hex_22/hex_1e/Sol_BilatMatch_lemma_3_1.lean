-- Prove2me | solution 1 for BilatMatch.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @plainreed
-- created : 2026-11-29T14:06:12.386169+00:00
-- url     : https://prove2.me/submissions/bef4686d-991d-40c6-a0c1-88fbc77161d5

import Definitions.hex_d8.hex_1b.Def_BilatMatch_canonicalMax
open MeasureTheory
namespace BilatMatch
variable {B S : Type*} [Fintype B] [Fintype S]

private theorem canonical_spec (J : Market B S) (hJ : J.IsValid) (rank : Set (B × S) → ℕ)
    (w : Set (B × S) → ℝ) : IsCanonicalMax J rank w (canonicalMax J rank w) := by
  classical
  let F := J.family.toFinset
  have hF : F.Nonempty := by simpa [F] using hJ.family_nonempty
  obtain ⟨P,hP,hw⟩ := F.exists_max_image w hF
  let T := F.filter (fun M => w M = w P)
  have hT : T.Nonempty := ⟨P,Finset.mem_filter.mpr ⟨hP,rfl⟩⟩
  obtain ⟨Q,hQ,hc⟩ := T.exists_min_image Set.ncard hT
  let V := T.filter (fun M => M.ncard = Q.ncard)
  have hV : V.Nonempty := ⟨Q,Finset.mem_filter.mpr ⟨hQ,rfl⟩⟩
  obtain ⟨R,hR,hr⟩ := V.exists_min_image rank hV
  have hRT := (Finset.mem_filter.mp hR).1
  have hRF := (Finset.mem_filter.mp hRT).1
  have hwR := (Finset.mem_filter.mp hRT).2
  have hcR := (Finset.mem_filter.mp hR).2
  apply Classical.epsilon_spec (p := IsCanonicalMax J rank w)
  refine ⟨R,by simpa [F] using hRF, ?_, ?_, ?_⟩
  · intro M hM
    simpa [hwR] using hw M (by simpa [F] using hM)
  · intro M hM hwt
    rw [hcR]
    exact hc M (Finset.mem_filter.mpr ⟨by simpa [F] using hM,hwt.trans hwR⟩)
  · intro M hM hwt hct
    exact hr M (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨by simpa [F] using hM,hwt.trans hwR⟩,hct.trans hcR⟩)

/-- If the old winner gets the largest possible weight increment, it still wins, even on ties. -/
private theorem stable_winner (I : Market B S) (hI : I.IsValid) (rank : Set (B×S) → ℕ)
    (hi : IsTieOrder I rank) (f g : Set (B×S) → ℝ) (δ : ℝ)
    (hall : ∀ N ∈ I.family, g N ≤ f N + δ)
    (hwin : g (canonicalMax I rank f) = f (canonicalMax I rank f) + δ) :
    canonicalMax I rank f = canonicalMax I rank g := by
  let M := canonicalMax I rank f
  let N := canonicalMax I rank g
  have hm := canonical_spec I hI rank f
  have hn := canonical_spec I hI rank g
  have hf : f N = f M := by
    have h₁ : g M ≤ g N := hn.2.1 M hm.1
    have h₂ := hall N hn.1
    have h₃ : f N ≤ f M := hm.2.1 N hn.1
    change g M = f M + δ at hwin
    linarith
  have hg : g M = g N := by
    apply le_antisymm (hn.2.1 M hm.1)
    change g M = f M + δ at hwin
    linarith only [hf,hwin,hall N hn.1]
  have hc : M.ncard = N.ncard := le_antisymm (hm.2.2.1 N hn.1 hf) (hn.2.2.1 M hm.1 hg)
  exact hi hm.1 hn.1 (le_antisymm (hm.2.2.2 N hn.1 hf hc.symm) (hn.2.2.2 M hm.1 hg hc))

open Classical in
private theorem increment_formula {K : Type*} (M : Set (B×S)) (k : B×S → K) (i : K)
    (hunique : ∀ e ∈ M, ∀ e' ∈ M, k e = k e' → e = e')
    (θ θ' : Profile B S) (δ : ℝ)
    (hdiff : ∀ e : B×S, θ'.1 e.1 - θ'.2 e.2 =
      (θ.1 e.1 - θ.2 e.2) + (if k e = i then δ else 0)) :
    matchingGFT M θ' = matchingGFT M θ + if ∃ e ∈ M, k e = i then δ else 0 := by
  classical
  simp only [matchingGFT,finsum_mem_eq_toFinset_sum]
  simp_rw [hdiff]
  rw [Finset.sum_add_distrib]
  congr 1
  split_ifs with he
  · obtain ⟨a,ha,hka⟩ := he
    rw [Finset.sum_eq_single a,if_pos hka]
    · intro b hb hba
      exact if_neg fun h => hba (hunique b (by simpa using hb) a ha (h.trans hka.symm))
    · intro hn
      exact (hn (by simpa using ha)).elim
  · apply Finset.sum_eq_zero
    intro a ha
    exact if_neg fun h => he ⟨a,by simpa using ha,h⟩

open Classical in
private theorem keep_edge (I : Market B S) (hI : I.IsValid) (rank : Set (B×S) → ℕ) (hi : IsTieOrder I rank)
    (e : B×S) (θ θ' : Profile B S) {K : Type*} (k : B×S → K) (δ : ℝ) (hδ : 0 ≤ δ)
    (hunique : ∀ M ∈ I.family, ∀ a ∈ M, ∀ b ∈ M, k a = k b → a = b)
    (hdiff : ∀ a : B×S, θ'.1 a.1 - θ'.2 a.2 =
      (θ.1 a.1 - θ.2 a.2) + (if k a = k e then δ else 0))
    (he : e ∈ firstBestMatching I rank θ) : e ∈ firstBestMatching I rank θ' := by
  let f := fun M => matchingGFT M θ
  let g := fun M => matchingGFT M θ'
  change e ∈ canonicalMax I rank f at he
  change e ∈ canonicalMax I rank g
  rw [← stable_winner I hI rank hi f g δ]
  · exact he
  · intro M hM
    change matchingGFT M θ' ≤ matchingGFT M θ + _
    rw [increment_formula M k (k e) (hunique M hM) θ θ' δ hdiff]
    split_ifs <;> linarith
  · let M := canonicalMax I rank f
    have hM := (canonical_spec I hI rank f).1
    change matchingGFT M θ' = matchingGFT M θ + _
    rw [increment_formula M k (k e) (hunique M hM) θ θ' δ hdiff, if_pos ⟨e, he, rfl⟩]

end BilatMatch
open BilatMatch

theorem solution {B S : Type*} [Fintype B] [Fintype S] (I : Market B S) (hI : I.IsValid)
    (rank : Set (B × S) → ℕ) (hrank : IsTieOrder I rank) (e : B × S) (ω : Profile B S) :
    (∀ v : ℝ, IsLowerSet (firstBestCap I rank e ω v)) ∧
    (∀ v v' : ℝ, v ≤ v' → firstBestCap I rank e ω v ⊆ firstBestCap I rank e ω v') := by
  classical
  constructor
  · intro v c c' hcc' he
    apply keep_edge I hI rank hrank e _ _ Prod.snd (c - c') (sub_nonneg.mpr hcc')
      (fun M hM a ha b hb hab => (hI.family_matching M hM).2 a ha b hb (Or.inr hab)) _ he
    intro a
    by_cases h : a.2 = e.2
    · simp [updateBuyer,updateSeller,Function.update,h]
    · simp [updateBuyer,updateSeller,Function.update,h]
  · intro v v' hv c he
    apply keep_edge I hI rank hrank e _ _ Prod.fst (v' - v) (sub_nonneg.mpr hv)
      (fun M hM a ha b hb hab => (hI.family_matching M hM).2 a ha b hb (Or.inl hab)) _ he
    intro a
    by_cases h : a.1 = e.1
    · simp [updateBuyer,updateSeller,Function.update,h]
    · simp [updateBuyer,updateSeller,Function.update,h]
