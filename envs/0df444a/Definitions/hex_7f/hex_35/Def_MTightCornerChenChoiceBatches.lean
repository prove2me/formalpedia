-- Prove2me | Definitions.hex_7f.hex_35.Def_MTightCornerChenChoiceBatches
-- name    : MTightCornerChenChoiceBatches
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:30:36.342891+00:00
-- url     : https://prove2.me/theorems/7f35a88a-839c-536b-ad35-e6d2a622f50c
-- title:
--   Matroid prophet module Submission.TightCorner.ChenChoiceBatches
-- statement:
--   Module `Submission.TightCorner.ChenChoiceBatches` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenChoiceBatches.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_c4.hex_2f.Def_MTightCornerChenBatches
import Definitions.hex_9d.hex_d7.Def_MTightCornerChenChronStreams
import Definitions.hex_9f.hex_26.Def_MTightCornerDensityChoiceFamily

/-!
# Global choice batches in the first Chen stream

Lane D2.  For *every* choice `S` in the pi-family `𝒮` of
`densityPath_choice_batches` (at `N = pathHorizon h`, `D := D h`,
`P j = F (a + j)`), the batches `K j := ↑(S j)` are birth batches of the
nominal path: the analogous `hgen` induction of `chen_nominal_birth_batches`
uses `M.closure (B j ∪ ↑(S j)) = densityExpansion … (P j)` from D1, the
one-stage gap `K 1 = ∅` is the `nominalPath_baseline_gap` argument, the density
budget is the telescoped per-choice cost inequalities, and first-stream
retention is `chen_first_stream_retained` exactly as in
`chen_nominal_first_stream`.

The chosen set `G_S` is characterised canonically as
`{e | ∃ j : Fin (N+1), e ∈ S j}`, the batch `↑(S j)` is recovered as
`{g ∈ G_S | τ_S g = j}`, and `S` is recovered from `G_S` alone by the slices
`G_S ∩ densityExpansion (P 0)` (for `j = 0`) and
`G_S ∩ (densityExpansion (P j) \ densityExpansion (P (j-1)))` (for `j ≥ 1`):
later batches are disjoint from every earlier expansion because they avoid
the closure of their prior flat, which contains that expansion.  Hence
`slices` give `S ↦ G_S` injective: distinct choices give distinct `G_S`.
-/

namespace TightCorner
open Set OAI.MatroidProphet OAI.MatroidProphet.Pivots

private def chenChoiceBatchPrefix {α : Type*} (K : ℕ → Set α) (j : ℕ) : Set α :=
  {e | ∃ i ≤ j, e ∈ K i}

private theorem chenChoiceBatchPrefix_zero {α : Type*} (K : ℕ → Set α) :
    chenChoiceBatchPrefix K 0 = K 0 := by
  ext e
  constructor
  · rintro ⟨i, hi, he⟩
    rwa [Nat.eq_zero_of_le_zero hi] at he
  · exact fun he => ⟨0, le_rfl, he⟩

private theorem chenChoiceBatchPrefix_succ {α : Type*} (K : ℕ → Set α) (j : ℕ) :
    chenChoiceBatchPrefix K (j + 1) = chenChoiceBatchPrefix K j ∪ K (j + 1) := by
  ext e
  constructor
  · rintro ⟨i, hi, he⟩
    by_cases hij : i ≤ j
    · exact Or.inl ⟨i, hij, he⟩
    · exact Or.inr ((show i = j + 1 by omega) ▸ he)
  · rintro (⟨i, hi, he⟩ | he)
    · exact ⟨i, hi.trans (Nat.le_succ j), he⟩
    · exact ⟨j + 1, le_rfl, he⟩

/-- For every global density choice `S ∈ 𝒮`, its batches are birth batches of
the nominal path with the exact density budget, the one-stage activation gap,
first-stream retention of every generator, and slice recovery of `S` from
`G_S` (hence `S ↦ G_S` is injective). -/
theorem chen_nominal_choice_first_stream {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = univ)
    (κ : ℕ) (hκ : 0 < κ) (D C : ℕ → Set (Fin n)) (h : ℕ) :
    let a := activation h
    let F := guardedPath M hE κ D C h
    let X := nominalPath M hE κ D C h
    let P := fun j : ℕ => F (a + j)
    let N := pathHorizon h
    ∃ B : ℕ → Set (Fin n), ∃ 𝒮 : Finset (∀ j : Fin (N + 1), Finset (Fin n)),
      𝒮 = Fintype.piFinset (fun j : Fin (N + 1) =>
        spanFinset M (densityPathPriorFlat M hE κ (D h) P j.val)
          (densityExpansion M hE κ (D h) (P j.val)) (D h)
          (natRank M (densityExpansion M hE κ (D h) (P j.val)) -
            natRank M (densityPathPriorFlat M hE κ (D h) P j.val))) ∧
      (∀ j, M.IsBasis (B j) (densityPathPriorFlat M hE κ (D h) P j)) ∧
      κ ^ (∑ j : Fin (N + 1),
          (natRank M (densityExpansion M hE κ (D h) (P j.val)) -
            natRank M (densityPathPriorFlat M hE κ (D h) P j.val))) ≤ 𝒮.card ∧
      ∀ S ∈ 𝒮, ∃ (G : Set (Fin n)) (τ : Fin n → ℕ),
        G = {e | ∃ j : Fin (N + 1), e ∈ S j} ∧
        (∀ j (hj : j ≤ N), ↑(S ⟨j, Nat.lt_succ_of_le hj⟩) = {g | g ∈ G ∧ τ g = j}) ∧
        G ⊆ D h ∧ κ * G.ncard ≤ (D h).ncard ∧
        G.ncard = ∑ j : Fin (N + 1),
          (natRank M (densityExpansion M hE κ (D h) (P j.val)) -
            natRank M (densityPathPriorFlat M hE κ (D h) P j.val)) ∧
        (∀ g ∈ G, τ g ≤ N) ∧
        ↑(S ⟨0, Nat.zero_lt_succ _⟩) = G ∩ densityExpansion M hE κ (D h) (P 0) ∧
        (∀ j (hj1 : 1 ≤ j) (hj : j ≤ N),
          ↑(S ⟨j, Nat.lt_succ_of_le hj⟩) =
            G ∩ (densityExpansion M hE κ (D h) (P j) \
              densityExpansion M hE κ (D h) (P (j - 1)))) ∧
        letI : Fintype G := Fintype.ofFinite G
        let g : G → Fin n := Subtype.val
        let ν : G → ℤ := fun i => a + τ i.val
        (∀ i : G, a ≤ ν i ∧ ν i ≤ 0) ∧
        (∀ i : G, τ i.val ≠ 1) ∧
        (∀ k, X k = generatedPath M F g ν k) ∧
        M.Indep (g '' {i : G | τ i.val = 0}) ∧
        ∀ i : G, Sum.inr i ∈ keptOccurrences M
          (blockLabel (fun k : IntWindow a => F k.val) g)
          (chenFirstTime (a := a) (F := F) g ν) := by
  classical
  dsimp only
  let a := activation h
  let F := guardedPath M hE κ D C h
  let X := nominalPath M hE κ D C h
  let P := fun j : ℕ => F (a + j)
  let N := pathHorizon h
  let R := densityPathPriorFlat M hE κ (D h) P
  have hP : Monotone P := by
    intro i j hij
    have hij' : (i : ℤ) ≤ j := by exact_mod_cast hij
    exact guardedPath_mono M hE κ D C h (by omega)
  have hnom (i : ℕ) : X (a + i) = densityExpansion M hE κ (D h) (P i) := by
    have ha : activation h ≤ a + (i : ℤ) := by dsimp [a]; omega
    change nominalPath M hE κ D C h (a + i) = _
    rw [nominalPath, densityEnabled, if_pos ha] <;> rfl
  obtain ⟨B, 𝒮, h𝒮eq, hB, hSprop, hcount⟩ :=
    densityPath_choice_batches M hE κ hκ (D h) P hP N
  refine ⟨B, 𝒮, h𝒮eq, hB, hcount, ?_⟩
  intro S hS
  -- The ℕ-indexed batch family attached to the choice `S`.
  let K : ℕ → Set (Fin n) := fun j =>
    if hj : j ≤ N then ↑(S ⟨j, Nat.lt_succ_of_le hj⟩) else ∅
  have hKdef : ∀ j (hj : j ≤ N), K j = ↑(S ⟨j, Nat.lt_succ_of_le hj⟩) :=
    fun j hj => dif_pos hj
  have hSmem : ∀ j : Fin (N + 1),
      S j ∈ spanFinset M (R j.val) (densityExpansion M hE κ (D h) (P j.val)) (D h)
        (natRank M (densityExpansion M hE κ (D h) (P j.val)) - natRank M (R j.val)) := by
    intro j
    rw [h𝒮eq, Fintype.mem_piFinset] at hS
    exact hS j
  -- Per-stage facts for `K j`, `j ≤ N`, from D1 and `mem_spanFinset`.
  have hfact : ∀ j (hj : j ≤ N),
      M.Indep (B j ∪ K j) ∧
      M.closure (B j ∪ K j) = densityExpansion M hE κ (D h) (P j) ∧
      K j ⊆ ((D h) ∩ densityExpansion M hE κ (D h) (P j)) \ M.closure (R j) ∧
      κ * (K j).ncard + ((D h) ∩ R j).ncard ≤
        ((D h) ∩ densityExpansion M hE κ (D h) (P j)).ncard ∧
      (K j).ncard = natRank M (densityExpansion M hE κ (D h) (P j)) - natRank M (R j) := by
    intro j hj
    obtain ⟨hI, hspan, hslice, hcost⟩ :=
      hSprop S hS ⟨j, Nat.lt_succ_of_le hj⟩
    have hcard := (mem_spanFinset.mp (hSmem ⟨j, Nat.lt_succ_of_le hj⟩)).2.1
    rw [hKdef j hj]
    exact ⟨hI, hspan, hslice, by simpa [Set.ncard_coe_finset] using hcost,
      by simpa [Set.ncard_coe_finset] using hcard⟩
  -- The prior flat at `j ≥ 1` contains the previous density expansion.
  have hRexp : ∀ j (hj : 1 ≤ j),
      densityExpansion M hE κ (D h) (P (j - 1)) ⊆ R j := by
    intro j hj e he
    simp only [R, densityPathPriorFlat, if_neg (show j ≠ 0 by omega)]
    exact M.subset_closure _ (by simp [hE]) (Or.inr he)
  -- Pairwise disjointness of the batches.
  have hdisj : Pairwise (fun i j => Disjoint (K i) (K j)) := by
    have hlt (i j : ℕ) (hij : i < j) (hj : j ≤ N) : Disjoint (K i) (K j) := by
      have hi : i ≤ N := by omega
      apply Set.disjoint_left.mpr
      intro e hei hej
      have hpre := densityExpansion_mono M hE κ (D h) (hP (show i ≤ j - 1 by omega))
        ((hfact i hi).2.2.1 hei).1.2
      have heR : e ∈ R j := hRexp j (by omega) hpre
      exact ((hfact j hj).2.2.1 hej).2 (M.subset_closure _ (by simp [hE]) heR)
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt' | hgt'
    · by_cases hj : j ≤ N
      · exact hlt i j hlt' hj
      · have hKj : K j = ∅ := dif_neg hj
        rw [hKj]
        exact Set.disjoint_empty _
    · by_cases hi : i ≤ N
      · exact (hlt j i hgt' hi).symm
      · have hKi : K i = ∅ := dif_neg hi
        rw [hKi]
        exact (Set.disjoint_empty _).symm
  let G := chenChoiceBatchPrefix K N
  let τ : Fin n → ℕ := fun g => if hg : g ∈ G then Nat.find hg else 0
  have hb (g : Fin n) (hg : g ∈ G) : τ g ≤ N ∧ g ∈ K (τ g) := by
    simpa only [τ, dif_pos hg] using Nat.find_spec hg
  have hbirth (j : ℕ) (hj : j ≤ N) : K j = {g | g ∈ G ∧ τ g = j} := by
    ext g
    constructor
    · intro he
      have hg : g ∈ G := ⟨j, hj, he⟩
      refine ⟨hg, ?_⟩
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) (hb g hg).2 he
    · rintro ⟨hg, rfl⟩
      exact (hb g hg).2
  -- The one-stage gap.
  have hgap : K 1 = ∅ := by
    by_cases h1 : 1 ≤ N
    · apply Set.eq_empty_iff_forall_notMem.mpr
      intro g hg
      have heX : g ∈ X (a + 1) := by
        change g ∈ X (a + ((1 : ℕ) : ℤ))
        rw [hnom 1]
        exact ((hfact 1 h1).2.2.1 hg).1.2
      have heQ : g ∈ densityExpansion M hE κ (D h) (P 0) := by
        rw [← hnom]
        simpa only [Nat.cast_zero, add_zero] using
          (show g ∈ X a by simpa [X, a, nominalPath_baseline_gap] using heX)
      have heR : g ∈ R 1 := hRexp 1 le_rfl heQ
      exact ((hfact 1 h1).2.2.1 hg).2 (M.subset_closure _ (by simp [hE]) heR)
    · simp [K, h1]
  -- The generating identity, by induction up to the horizon.
  have hBc (j : ℕ) : M.closure (B j) = R j := by
    rw [(hB j).closure_eq_closure]
    cases j <;> simp [R, densityPathPriorFlat]
  have hgen : ∀ j ≤ N, M.closure (P j ∪ chenChoiceBatchPrefix K j) = X (a + j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [chenChoiceBatchPrefix_zero, hnom, ← (hfact 0 (Nat.zero_le _)).2.1,
        ← M.closure_union_closure_left_eq (B 0) (K 0),
        hBc, show R 0 = M.closure (P 0) by simp [R, densityPathPriorFlat],
        M.closure_union_closure_left_eq]
    | succ j ih =>
      intro hj
      have ih := ih (by omega)
      have hR : R (j + 1) = M.closure (P (j + 1) ∪ X (a + j)) := by
        simp [R, densityPathPriorFlat, hnom]
      have hbase : M.closure (P (j + 1) ∪ chenChoiceBatchPrefix K j) = R (j + 1) := by
        rw [hR]
        apply Subset.antisymm
        · apply M.closure_subset_closure
          apply union_subset subset_union_left
          rw [← ih]
          exact subset_union_right.trans
            ((M.subset_closure _ (by simp [hE])).trans subset_union_right)
        · apply Matroid.closure_subset_closure_of_subset_closure
          apply union_subset
          · exact subset_union_left.trans (M.subset_closure _ (by simp [hE]))
          · rw [← ih]
            exact M.closure_subset_closure
              (union_subset_union (hP (Nat.le_succ j)) Subset.rfl)
      calc M.closure (P (j + 1) ∪ chenChoiceBatchPrefix K (j + 1))
          = M.closure ((P (j + 1) ∪ chenChoiceBatchPrefix K j) ∪ K (j + 1)) := by
            rw [chenChoiceBatchPrefix_succ, union_assoc]
        _ = M.closure (R (j + 1) ∪ K (j + 1)) := by
            rw [← hbase, M.closure_union_closure_left_eq]
        _ = X (a + ((j + 1 : ℕ) : ℤ)) := by
            rw [← hBc, M.closure_union_closure_left_eq, (hfact (j + 1) hj).2.1, ← hnom]
  -- `G ⊆ D h`.
  have hGsub : G ⊆ D h := by
    rintro g ⟨i, hi, he⟩
    exact ((hfact i hi).2.2.1 he).1.1
  -- Telescoped density budget.
  have hbudget_prefix : ∀ m ≤ N,
      κ * (chenChoiceBatchPrefix K m).ncard + ((D h) ∩ R 0).ncard ≤
        ((D h) ∩ densityExpansion M hE κ (D h) (P m)).ncard := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [chenChoiceBatchPrefix_zero]
      exact (hfact 0 (Nat.zero_le _)).2.2.2.1
    | succ m ih =>
      intro hm
      have ih' := ih (by omega)
      have hdisj' : Disjoint (chenChoiceBatchPrefix K m) (K (m + 1)) := by
        apply Set.disjoint_left.mpr
        rintro e ⟨i, hi, hei⟩ he
        exact Set.disjoint_left.mp (hdisj (show i ≠ m + 1 by omega)) hei he
      have hmono : ((D h) ∩ densityExpansion M hE κ (D h) (P m)).ncard ≤
          ((D h) ∩ R (m + 1)).ncard :=
        Set.ncard_le_ncard
          (fun e he => ⟨he.1, hRexp (m + 1) (by omega) he.2⟩) (Set.toFinite _)
      have hcost := (hfact (m + 1) hm).2.2.2.1
      rw [chenChoiceBatchPrefix_succ, Set.ncard_union_eq hdisj', Nat.mul_add]
      omega
  have hcardG : κ * G.ncard ≤ (D h).ncard := by
    have h1 : κ * (chenChoiceBatchPrefix K N).ncard + ((D h) ∩ R 0).ncard ≤
        ((D h) ∩ densityExpansion M hE κ (D h) (P N)).ncard :=
      hbudget_prefix N le_rfl
    have h2 : ((D h) ∩ densityExpansion M hE κ (D h) (P N)).ncard ≤ (D h).ncard :=
      Set.ncard_mono inter_subset_left
    show κ * (chenChoiceBatchPrefix K N).ncard ≤ (D h).ncard
    omega
  -- Cardinality of `G` as the sum of the `d_j`.
  have hGeq : G = ↑(Finset.univ.biUnion S) := by
    ext e
    constructor
    · rintro ⟨i, hi, he⟩
      rw [hKdef i hi] at he
      exact Finset.mem_biUnion.mpr ⟨⟨i, Nat.lt_succ_of_le hi⟩, Finset.mem_univ _,
        Finset.mem_coe.mp he⟩
    · intro he
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (Finset.mem_coe.mp he)
      refine ⟨j.val, by omega, ?_⟩
      rw [hKdef j.val (by omega)]
      exact Finset.mem_coe.mpr hj
  have hcardSum : G.ncard = ∑ j : Fin (N + 1),
      (natRank M (densityExpansion M hE κ (D h) (P j.val)) -
        natRank M (densityPathPriorFlat M hE κ (D h) P j.val)) := by
    have hdisjFin : ∀ i ∈ (Finset.univ : Finset (Fin (N + 1))),
        ∀ j ∈ (Finset.univ : Finset (Fin (N + 1))), i ≠ j → Disjoint (S i) (S j) := by
      intro i _ j _ hij
      rw [Finset.disjoint_left]
      intro e hei hej
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      have heiK : e ∈ K i.val := by
        rw [hKdef i.val (by omega)]; exact Finset.mem_coe.mpr hei
      have hejK : e ∈ K j.val := by
        rw [hKdef j.val (by omega)]; exact Finset.mem_coe.mpr hej
      exact Set.disjoint_left.mp (hdisj hne) heiK hejK
    rw [hGeq, Set.ncard_coe_finset, Finset.card_biUnion hdisjFin]
    apply Finset.sum_congr rfl
    intro j _
    have hcard := (mem_spanFinset.mp (hSmem j)).2.1
    exact hcard
  refine ⟨G, τ, ?_, ?_, hGsub, hcardG, hcardSum, fun g hg => (hb g hg).1, ?_, ?_, ?_⟩
  · ext e
    constructor
    · rintro ⟨i, hi, he⟩
      rw [hKdef i hi] at he
      exact ⟨⟨i, Nat.lt_succ_of_le hi⟩, Finset.mem_coe.mp he⟩
    · rintro ⟨j, hj⟩
      refine ⟨j.val, by omega, ?_⟩
      rw [hKdef j.val (by omega)]
      exact Finset.mem_coe.mpr hj
  · intro j hj
    rw [← hKdef j hj]
    exact hbirth j hj
  · -- Recovery at `j = 0`.
    ext e
    constructor
    · intro he
      have heK : e ∈ K 0 := by
        rw [hKdef 0 (Nat.zero_le _)]; exact he
      exact ⟨⟨0, Nat.zero_le _, heK⟩, ((hfact 0 (Nat.zero_le _)).2.2.1 heK).1.2⟩
    · rintro ⟨he, hexp⟩
      obtain ⟨i, hi, hei⟩ := he
      by_cases hi0 : i = 0
      · subst hi0
        rw [hKdef 0 (Nat.zero_le _)] at hei
        exact hei
      · have hi1 : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
        have hpre : e ∈ densityExpansion M hE κ (D h) (P (i - 1)) :=
          densityExpansion_mono M hE κ (D h) (hP (Nat.zero_le _)) hexp
        exact absurd (M.subset_closure _ (by simp [hE]) (hRexp i hi1 hpre))
          ((hfact i hi).2.2.1 hei).2
  · -- Recovery at `j ≥ 1`.
    intro j hj1 hj
    ext e
    constructor
    · intro he
      have hmem : e ∈ K j := by
        rw [hKdef j hj]; exact he
      refine ⟨⟨j, hj, hmem⟩, ((hfact j hj).2.2.1 hmem).1.2, ?_⟩
      intro hpre
      exact ((hfact j hj).2.2.1 hmem).2
        (M.subset_closure _ (by simp [hE]) (hRexp j hj1 hpre))
    · rintro ⟨⟨i, hi, hei⟩, hexpj, hnotprev⟩
      by_cases hij : i = j
      · subst hij
        rw [hKdef i hi] at hei
        exact hei
      · by_cases hlt : i < j
        · have hpre : e ∈ densityExpansion M hE κ (D h) (P (j - 1)) :=
            densityExpansion_mono M hE κ (D h) (hP (by omega))
              ((hfact i hi).2.2.1 hei).1.2
          exact absurd hpre hnotprev
        · have hgt : j < i := by omega
          have hpre : e ∈ densityExpansion M hE κ (D h) (P (i - 1)) :=
            densityExpansion_mono M hE κ (D h) (hP (by omega)) hexpj
          exact absurd (M.subset_closure _ (by simp [hE]) (hRexp i (by omega) hpre))
            ((hfact i hi).2.2.1 hei).2
  · -- The remaining conjuncts, after the `letI`/`let g`/`let ν` binders.
    letI : Fintype G := Fintype.ofFinite G
    let g : G → Fin n := Subtype.val
    let ν : G → ℤ := fun i => a + τ i.val
    have hn (i : G) : a ≤ ν i ∧ ν i ≤ 0 := by
      have hh := (hb i.val i.property).1
      have hhor : a + (N : ℤ) = 0 := activation_add_horizon h
      dsimp only [ν]
      omega
    have hnot (i : G) : τ i.val ≠ 1 := by
      intro hτ
      have hKi : i.val ∈ K (τ i.val) := (hb i.val i.property).2
      rw [hτ, hgap] at hKi
      exact False.elim hKi
    have htime : ∀ k : ℤ, X k = M.closure (F k ∪ timedGeneratorSet G τ a k) := by
      intro k
      by_cases hka : k < a
      · have hearly : k < -3 * (h : ℤ) - 1 := by dsimp [a, activation] at hka; omega
        have hempty : timedGeneratorSet G τ a k = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro g hg
          have ht : a + (τ g : ℤ) ≤ k := hg.2
          omega
        change nominalPath M hE κ D C h k =
          M.closure (guardedPath M hE κ D C h k ∪ timedGeneratorSet G τ a k)
        rw [nominalPath_early M hE κ D C h hka, guardedPath_early M hE κ D C h hearly,
          hempty, union_empty, M.closure_closure]
      · by_cases hk0 : 0 ≤ k
        · change nominalPath M hE κ D C h k =
            M.closure (guardedPath M hE κ D C h k ∪ timedGeneratorSet G τ a k)
          rw [nominalPath_nonnegative M hE κ D C h hk0,
            guardedPath_nonnegative M hE κ D C h hk0]
          simp [M.closure_univ, hE]
        · let j := (k - a).toNat
          have hjcast : (j : ℤ) = k - a := Int.toNat_of_nonneg (by omega)
          have hhor : a + (N : ℤ) = 0 := activation_add_horizon h
          have hj : j ≤ N := by omega
          have hkj : a + (j : ℤ) = k := by omega
          have hsets : chenChoiceBatchPrefix K j = timedGeneratorSet G τ a k := by
            ext g
            constructor
            · rintro ⟨i, hi, he⟩
              have hh : g ∈ G ∧ τ g = i :=
                (Set.ext_iff.mp (hbirth i (hi.trans hj)) g).mp he
              refine ⟨hh.1, ?_⟩
              omega
            · rintro ⟨hg, ht⟩
              exact ⟨τ g, by omega, (hb g hg).2⟩
          simpa only [P, hkj, hsets] using (hgen j hj).symm
    have hX (k : ℤ) : X k = generatedPath M F g ν k := by
      have hset : timedGeneratorSet G τ a k = g '' {i | ν i ≤ k} := by
        ext e
        constructor
        · rintro ⟨he, hv⟩
          exact ⟨⟨e, he⟩, hv, rfl⟩
        · rintro ⟨i, hv, rfl⟩
          exact ⟨i.property, hv⟩
      change X k = M.closure (F k ∪ _)
      rw [← hset]
      exact htime k
    have hzero : (0 : ℕ) ≤ N := Nat.zero_le _
    have hA : M.Indep (g '' {i : G | τ i.val = 0}) := by
      apply ((hfact 0 hzero).1).subset
      rintro _ ⟨i, hi, rfl⟩
      exact Or.inr ((Set.ext_iff.mp (hbirth 0 hzero) (g i)).mpr ⟨i.property, hi⟩)
    refine ⟨hn, hnot, hX, hA, ?_⟩
    intro i
    let j := τ i.val
    have hj := (hb i.val i.property).1
    have hi : i.val ∈ K j := by
      rw [hbirth j hj]
      exact ⟨i.property, rfl⟩
    have hprior (hj0 : 0 < j) : R j = M.closure (F (a + j) ∪ X (a + j - 1)) := by
      have ht' : activation h ≤ a + (j : ℤ) - 1 := by dsimp only [a]; omega
      have hs : a + ((j - 1 : ℕ) : ℤ) = a + (j : ℤ) - 1 := by omega
      simp [R, densityPathPriorFlat, show j ≠ 0 by omega, P, hs, X, nominalPath,
        densityEnabled, ht', F]
    apply chen_first_stream_retained M hE F X (guardedPath_mono M hE κ D C h) g
      Subtype.val_injective (fun p => τ p.val) hX B R K i j rfl (hB j) (hfact j hj).1
      ⟨hi, ((hfact j hj).2.2.1 hi).2⟩
    · by_cases hj0 : j = 0
      · simp only [hj0, R, P, densityPathPriorFlat, if_true, M.closure_closure]
        exact M.subset_closure _ (by simp [hE])
      · rw [hprior (Nat.pos_of_ne_zero hj0), M.closure_closure]
        exact subset_union_left.trans (M.subset_closure _ (by simp [hE]))
    · intro hj0
      rw [hprior hj0, M.closure_closure]
      exact subset_union_right.trans (M.subset_closure _ (by simp [hE]))
    · intro p hp
      rw [hbirth j hj]
      exact ⟨p.property, hp⟩

end TightCorner


