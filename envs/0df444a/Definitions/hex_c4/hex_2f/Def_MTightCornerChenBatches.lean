-- Prove2me | Definitions.hex_c4.hex_2f.Def_MTightCornerChenBatches
-- name    : MTightCornerChenBatches
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:23:21.205518+00:00
-- url     : https://prove2.me/theorems/c42f7372-08c2-52fd-b072-b5923946484e
-- title:
--   Matroid prophet module Submission.TightCorner.ChenBatches
-- statement:
--   Module `Submission.TightCorner.ChenBatches` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenBatches.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_ff.hex_4f.Def_MTightCornerDensityPathIndependent
import Definitions.hex_a9.hex_73.Def_MTightCornerGeneratorRetention
import Definitions.hex_fd.hex_db.Def_MOAIProbabilityMatroidProphetResidualGenerators

/-! The batches used for the two Chen streams are the *birth* batches of the very
same generating path. An arbitrary timed spanning set does not give this property. -/

namespace TightCorner
open Set OAI.MatroidProphet OAI.MatroidProphet.Pivots

private def batchPrefix {α : Type*} (K : ℕ → Set α) (j : ℕ) : Set α :=
  {e | ∃ i ≤ j, e ∈ K i}

private theorem batchPrefix_zero {α : Type*} (K : ℕ → Set α) :
    batchPrefix K 0 = K 0 := by
  ext e
  constructor
  · rintro ⟨i, hi, he⟩
    rwa [Nat.eq_zero_of_le_zero hi] at he
  · exact fun he => ⟨0, le_rfl, he⟩

private theorem batchPrefix_succ {α : Type*} (K : ℕ → Set α) (j : ℕ) :
    batchPrefix K (j + 1) = batchPrefix K j ∪ K (j + 1) := by
  ext e
  constructor
  · rintro ⟨i, hi, he⟩
    by_cases hij : i ≤ j
    · exact Or.inl ⟨i, hij, he⟩
    · exact Or.inr ((show i = j + 1 by omega) ▸ he)
  · rintro (⟨i, hi, he⟩ | he)
    · exact ⟨i, hi.trans (Nat.le_succ j), he⟩
    · exact ⟨j + 1, le_rfl, he⟩

/-- Choose independent nominal-path extensions and time each label at its own
extension, with the exact one-stage activation gap and no loss in density budget. -/
theorem chen_nominal_birth_batches {α : Type*} [Fintype α]
    (M : Matroid α) (hE : M.E = univ) (κ : ℕ) (hκ : 0 < κ) (D C : ℕ → Set α) (h : ℕ) :
    let a := activation h
    let F := guardedPath M hE κ D C h
    let X := nominalPath M hE κ D C h
    let P := fun j : ℕ => F (a + j)
    ∃ (B K : ℕ → Set α) (G : Set α) (τ : α → ℕ),
      G ⊆ D h ∧ κ * G.ncard ≤ (D h).ncard ∧
      (∀ g ∈ G, τ g ≤ pathHorizon h) ∧
      (∀ j ≤ pathHorizon h, K j = {g | g ∈ G ∧ τ g = j}) ∧
      K 1 = ∅ ∧
      (∀ j ≤ pathHorizon h,
        M.IsBasis (B j) (densityPathPriorFlat M hE κ (D h) P j)) ∧
      (∀ j ≤ pathHorizon h, M.Indep (B j ∪ K j)) ∧
      (∀ j ≤ pathHorizon h, K j ⊆ X (a + j) \
        M.closure (densityPathPriorFlat M hE κ (D h) P j)) ∧
      (∀ k : ℤ, X k = M.closure (F k ∪ timedGeneratorSet G τ a k)) := by
  classical
  dsimp only
  let a := activation h
  let F := guardedPath M hE κ D C h
  let X := nominalPath M hE κ D C h
  let P := fun j : ℕ => F (a + j)
  let N := pathHorizon h
  let R := densityPathPriorFlat M hE κ (D h) P
  change ∃ (B K : ℕ → Set α) (G : Set α) (τ : α → ℕ),
    G ⊆ D h ∧ κ * G.ncard ≤ (D h).ncard ∧
    (∀ g ∈ G, τ g ≤ N) ∧ (∀ j ≤ N, K j = {g | g ∈ G ∧ τ g = j}) ∧ K 1 = ∅ ∧
    (∀ j ≤ N, M.IsBasis (B j) (R j)) ∧ (∀ j ≤ N, M.Indep (B j ∪ K j)) ∧
    (∀ j ≤ N, K j ⊆ X (a + j) \ M.closure (R j)) ∧
    (∀ k : ℤ, X k = M.closure (F k ∪ timedGeneratorSet G τ a k))
  have hP : Monotone P := by
    intro i j hij
    have hij' : (i : ℤ) ≤ j := by exact_mod_cast hij
    exact guardedPath_mono M hE κ D C h (by omega)
  have hnom (i : ℕ) : X (a + i) = densityExpansion M hE κ (D h) (P i) := by
    have ha : activation h ≤ a + (i : ℤ) := by dsimp [a]; omega
    change nominalPath M hE κ D C h (a + i) = _
    rw [nominalPath, densityEnabled, if_pos ha] <;> rfl
  obtain ⟨B, K, J, hB, hK, hInd, hSpan, _, hJmono, hKJ, hJD, _, _, hbudget⟩ :=
    densityPath_cumulative_generators M hE κ hκ (D h) P hP N
  let G := batchPrefix K N
  have hGJ : G ⊆ J N := fun _ ⟨i, hi, he⟩ => hJmono hi (hKJ i he)
  have hG := hGJ.trans (hJD N le_rfl)
  have hcard : κ * G.ncard ≤ (D h).ncard :=
    (Nat.mul_le_mul_left κ (Set.ncard_mono hGJ)).trans
      (hbudget.trans (Set.ncard_mono inter_subset_left))
  have hdisj : Pairwise (fun i j => Disjoint (K i) (K j)) := by
    have hlt (i j : ℕ) (hij : i < j) : Disjoint (K i) (K j) := by
      apply Set.disjoint_left.mpr
      intro e hei hej
      have hj0 : j ≠ 0 := by omega
      have hpre := densityExpansion_mono M hE κ (D h) (hP (show i ≤ j - 1 by omega))
        (hK i hei).1.2
      have heR : e ∈ R j := by
        simp only [R, densityPathPriorFlat, if_neg hj0]
        exact M.subset_closure _ (by simp [hE]) (Or.inr hpre)
      exact (hK j hej).2 (M.subset_closure _ (by simp [hE]) heR)
    intro i j hij
    rcases lt_or_gt_of_ne hij with hlt' | hgt'
    · exact hlt i j hlt'
    · exact (hlt j i hgt').symm
  let τ : α → ℕ := fun g => if hg : g ∈ G then Nat.find hg else 0
  have hb (g : α) (hg : g ∈ G) : τ g ≤ N ∧ g ∈ K (τ g) := by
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
  have hgap : K 1 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro g hg
    have heX : g ∈ X (a + 1) := by
      change g ∈ X (a + ((1 : ℕ) : ℤ))
      rw [hnom 1]
      exact (hK 1 hg).1.2
    have heQ : g ∈ densityExpansion M hE κ (D h) (P 0) := by
      rw [← hnom]
      simpa only [Nat.cast_zero, add_zero] using
        (show g ∈ X a by simpa [X, a, nominalPath_baseline_gap] using heX)
    have heR : g ∈ R 1 := by
      simp only [R, densityPathPriorFlat, one_ne_zero, if_false, Nat.sub_self]
      exact M.subset_closure _ (by simp [hE]) (Or.inr heQ)
    exact (hK 1 hg).2 (M.subset_closure _ (by simp [hE]) heR)
  have hgen (j : ℕ) : M.closure (P j ∪ batchPrefix K j) = X (a + j) := by
    have hBc (j : ℕ) : M.closure (B j) = R j := by
      rw [(hB j).closure_eq_closure]
      cases j <;> simp [R, densityPathPriorFlat]
    induction j with
    | zero =>
      rw [batchPrefix_zero, hnom, ← hSpan 0, ← M.closure_union_closure_left_eq (B 0) (K 0),
        hBc, show R 0 = M.closure (P 0) by simp [R, densityPathPriorFlat],
        M.closure_union_closure_left_eq]
    | succ j ih =>
      have hR : R (j + 1) = M.closure (P (j + 1) ∪ X (a + j)) := by
        simp [R, densityPathPriorFlat, hnom]
      have hbase : M.closure (P (j + 1) ∪ batchPrefix K j) = R (j + 1) := by
        rw [hR]
        apply Subset.antisymm
        · apply M.closure_subset_closure
          apply union_subset subset_union_left
          rw [← ih]
          exact subset_union_right.trans ((M.subset_closure _ (by simp [hE])).trans subset_union_right)
        · apply Matroid.closure_subset_closure_of_subset_closure
          apply union_subset
          · exact subset_union_left.trans (M.subset_closure _ (by simp [hE]))
          · rw [← ih]
            exact M.closure_subset_closure (union_subset_union (hP (Nat.le_succ j)) Subset.rfl)
      calc
        _ = M.closure ((P (j + 1) ∪ batchPrefix K j) ∪ K (j + 1)) := by
          rw [batchPrefix_succ, union_assoc]
        _ = M.closure (R (j + 1) ∪ K (j + 1)) := by
          rw [← hbase, M.closure_union_closure_left_eq]
        _ = X (a + (j + 1 : ℕ)) := by
          rw [← hBc, M.closure_union_closure_left_eq, hnom, hSpan]
  refine ⟨B, K, G, τ, hG, hcard, fun g hg => (hb g hg).1, hbirth, hgap,
    fun j _ => hB j, fun j _ => hInd j, ?_, ?_⟩
  · intro j _ g hg
    exact ⟨(hnom j).symm ▸ (hK j hg).1.2, (hK j hg).2⟩
  · intro k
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
        rw [nominalPath_nonnegative M hE κ D C h hk0, guardedPath_nonnegative M hE κ D C h hk0]
        simp [M.closure_univ, hE]
      · let j := (k - a).toNat
        have hjcast : (j : ℤ) = k - a := Int.toNat_of_nonneg (by omega)
        have hhor : a + (N : ℤ) = 0 := activation_add_horizon h
        have hj : j ≤ N := by omega
        have hkj : a + (j : ℤ) = k := by omega
        have hsets : batchPrefix K j = timedGeneratorSet G τ a k := by
          ext g
          constructor
          · rintro ⟨i, hi, he⟩
            have hh : g ∈ G ∧ τ g = i := (Set.ext_iff.mp (hbirth i (hi.trans hj)) g).mp he
            refine ⟨hh.1, ?_⟩
            omega
          · rintro ⟨hg, ht⟩
            exact ⟨τ g, by omega, (hb g hg).2⟩
        simpa only [P, hkj, hsets] using (hgen j).symm

/-- For either stream, the independent extension forces retention even
when earlier same-band occurrences include other members of the batch. The base
can be represented by span rather than by occurrences. -/
theorem chen_retained_of_earlier_in_base_or_batch {α O : Type*} [Fintype O] [DecidableEq O]
    (M : Matroid α) (label : O → α) (time : O → ℕ) (o : O)
    (R B K : Set α) (hB : M.IsBasis B R) (hI : M.Indep (B ∪ K))
    (ho : label o ∈ K \ M.closure R)
    (hprior : ∀ p, time p < time o → label p ∈ M.closure R ∨ label p ∈ K \ {label o}) :
    o ∈ keptOccurrences M label time := by
  have hoB : label o ∉ B :=
    fun he => ho.2 (M.mem_closure_of_mem' (hB.subset he) (hB.indep.subset_ground he))
  apply retained_of_independent_generator_over_span M label time o B K hI ho.1 hoB
  intro p hp
  rcases hprior p hp with he | he
  · rw [← hB.closure_eq_closure] at he
    exact M.closure_subset_closure subset_union_left he
  · exact M.mem_closure_of_mem' (Or.inr he) (hI.subset_ground (Or.inr he.1))

end TightCorner


