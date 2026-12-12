-- Prove2me | Definitions.hex_ff.hex_4f.Def_MTightCornerDensityPathIndependent
-- name    : MTightCornerDensityPathIndependent
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:22:33.789516+00:00
-- url     : https://prove2.me/theorems/ff4f0a81-eeb4-5ba0-8134-432814ee70ac
-- title:
--   Matroid prophet module Submission.TightCorner.DensityPathIndependent
-- statement:
--   Module `Submission.TightCorner.DensityPathIndependent` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/DensityPathIndependent.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_4a.hex_89.Def_MTightCornerDensityIndependent
import Definitions.hex_4a.hex_88.Def_MOAIProbabilityMatroidProphetDensityBirth
import Definitions.hex_46.hex_fa.Def_MOAIProbabilityMatroidProphetLayerGreedy

/-!
Stepwise independent generators for a monotone density path. These are the independent batches
added as the guarded path advances one index, with the previous density flat as the control.
-/

namespace TightCorner

open Set OAI.MatroidProphet

/-- An entire earlier same-layer stream prefix is spanned by the layer base and the accepted
same-layer occurrences. This follows from the source greedy spanning lemma, which also accounts
for rejected arrivals by recursively spanning them through earlier retained arrivals. -/
theorem layerGreedy_earlier_prefix_in_closure
    {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matroid α) (E : Finset α) (base : ℤ → Set α)
    (layer : α → ℤ) (time : α → ℕ) (hE : M.E = Set.univ)
    (t : ℕ) (F : Set α)
    (hbase : ∀ b, base b ⊆ F)
    (hkept : ∀ e ∈ layerGreedy M E base layer time,
      time e < t → e ∈ F) :
    ∀ e ∈ E, time e < t → e ∈ M.closure F := by
  intro e he het
  have hspan := layerGreedy_spans_prefix M E base layer time hE e he
  have hsub : base (layer e) ∪
      {f | f ∈ layerGreedy M E base layer time ∧
        layer f = layer e ∧ time f ≤ time e} ⊆ F := by
    intro x hx
    rcases hx with hx | hx
    · exact hbase (layer e) hx
    · exact hkept x hx.1 (lt_of_le_of_lt hx.2.2 het)
  exact M.closure_subset_closure hsub hspan

/-- Turn a source `layerGreedy` spanning argument into the actual prefix-span hypothesis for the
pivot greedy scan. It applies when the source layer bases and every earlier source-kept label lie
in one control flat; an outside candidate is then retained by the generic pivot criterion. -/
theorem retained_of_layerGreedy_control_flat
    {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : Matroid α) (E : Finset α) (base : ℤ → Set α)
    (layer : α → ℤ) (elementTime : α → ℕ) (hE : M.E = Set.univ)
    (label : β → α) (streamTime : β → ℕ) (o : β) (F : Set α)
    (hground : ∀ p, label p ∈ E)
    (hcoord : ∀ p, elementTime (label p) = streamTime p)
    (hbase : ∀ b, base b ⊆ F)
    (hselected : ∀ e ∈ layerGreedy M E base layer elementTime,
      elementTime e < streamTime o → e ∈ F)
    (houtside : label o ∉ M.closure F) :
    o ∈ OAI.MatroidProphet.Pivots.keptOccurrences M label streamTime := by
  have hprior : ∀ p, streamTime p < streamTime o →
      label p ∈ M.closure F := by
    intro p hp
    have hpTime : elementTime (label p) < streamTime o := by
      rw [hcoord p]
      exact hp
    exact layerGreedy_earlier_prefix_in_closure M E base layer elementTime hE
      (streamTime o) F hbase hselected (label p) (hground p) hpTime
  exact retained_of_outside_set_closure M label streamTime o F hprior houtside

noncomputable def densityPathPriorFlat
    {α : Type*} [Fintype α] (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (D : Set α) (P : ℕ → Set α) (j : ℕ) : Set α :=
  if j = 0 then M.closure (P 0)
  else M.closure (P j ∪ densityExpansion M hE κ D (P (j - 1)))

/-- Every step of a monotone density path has a basis-controlled independent generator batch.
The batch extends the closure of the current base together with the preceding density flat, and
its resource charge is exactly the source density inequality. -/
theorem densityPath_independent_generator_step
    {α : Type*} [Fintype α] (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (hκ : 0 < κ) (D : Set α) (P : ℕ → Set α)
    (hP : Monotone P) (j : ℕ) :
    ∃ B K : Set α,
      M.IsBasis B (densityPathPriorFlat M hE κ D P j) ∧
      K ⊆ (D ∩ densityExpansion M hE κ D (P j)) \
        M.closure (densityPathPriorFlat M hE κ D P j) ∧
      M.Indep (B ∪ K) ∧
      M.closure (B ∪ K) = densityExpansion M hE κ D (P j) ∧
      κ * K.ncard + (D ∩ densityPathPriorFlat M hE κ D P j).ncard ≤
        (D ∩ densityExpansion M hE κ D (P j)).ncard := by
  classical
  by_cases hj : j = 0
  · subst j
    let R := M.closure (P 0)
    have hR : M.IsFlat R := Matroid.isFlat_closure (M := M) _
    have hPR : P 0 ⊆ R := M.subset_closure (P 0) (by simp [hE])
    have hRQ : R ⊆ densityExpansion M hE κ D (P 0) := by
      exact (M.closure_subset_closure
        (densityExpansion_extensive M hE κ D (P 0))).trans_eq
        (densityExpansion_flat M hE κ D (P 0)).closure
    obtain ⟨B, K, hB, hK, hInd, hSpan, hCost⟩ :=
      densityExpansion_independent_generator_step M hE κ hκ D (P 0) R hR hPR hRQ
    refine ⟨B, K, ?_, ?_, hInd, hSpan, ?_⟩
    · simpa [densityPathPriorFlat, R]
    · simpa [densityPathPriorFlat, R] using hK
    · simpa [densityPathPriorFlat, R] using hCost
  · have hjpos : 0 < j := Nat.pos_of_ne_zero hj
    let R := M.closure
      (P j ∪ densityExpansion M hE κ D (P (j - 1)))
    have hR : M.IsFlat R := Matroid.isFlat_closure (M := M) _
    have hPR : P j ⊆ R :=
      subset_union_left.trans (M.subset_closure _ (by simp [hE]))
    have hprev : j - 1 + 1 = j := by omega
    have hQQ : densityExpansion M hE κ D (P (j - 1)) ⊆
        densityExpansion M hE κ D (P j) := by
      apply densityExpansion_mono
      rw [← hprev]
      exact hP (Nat.le_succ _)
    have hRQ : R ⊆ densityExpansion M hE κ D (P j) := by
      apply (M.closure_subset_closure (union_subset
        (densityExpansion_extensive M hE κ D (P j)) hQQ)).trans_eq
      exact (densityExpansion_flat M hE κ D (P j)).closure
    obtain ⟨B, K, hB, hK, hInd, hSpan, hCost⟩ :=
      densityExpansion_independent_generator_step M hE κ hκ D (P j) R hR hPR hRQ
    refine ⟨B, K, ?_, ?_, hInd, hSpan, ?_⟩
    · simpa [densityPathPriorFlat, hj, R]
    · simpa [densityPathPriorFlat, hj, R] using hK
    · simpa [densityPathPriorFlat, hj, R] using hCost

/-- Independent step batches can be chosen simultaneously: they are pairwise disjoint along the
monotone path, because each later batch lies outside the closure of every earlier density flat. -/
theorem densityPath_pairwise_disjoint_batches
    {α : Type*} [Fintype α] (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (hκ : 0 < κ) (D : Set α) (P : ℕ → Set α)
    (hP : Monotone P) :
    ∃ B K : ℕ → Set α,
      (∀ j, M.IsBasis (B j) (densityPathPriorFlat M hE κ D P j)) ∧
      (∀ j, K j ⊆ (D ∩ densityExpansion M hE κ D (P j)) \
        M.closure (densityPathPriorFlat M hE κ D P j)) ∧
      (∀ j, M.Indep (B j ∪ K j)) ∧
      (∀ j, M.closure (B j ∪ K j) = densityExpansion M hE κ D (P j)) ∧
      (∀ j, κ * (K j).ncard +
        (D ∩ densityPathPriorFlat M hE κ D P j).ncard ≤
          (D ∩ densityExpansion M hE κ D (P j)).ncard) ∧
      (∀ i j, i < j → Disjoint (K i) (K j)) := by
  classical
  have hstep j := densityPath_independent_generator_step M hE κ hκ D P hP j
  choose B K hB hK hInd hSpan hCost using hstep
  refine ⟨B, K, hB, hK, hInd, hSpan, hCost, ?_⟩
  intro i j hij
  rw [Set.disjoint_left]
  intro e hei hej
  have hiQ : e ∈ densityExpansion M hE κ D (P i) := (hK i hei).1.2
  have hprev : i ≤ j - 1 := by omega
  have hQQ : densityExpansion M hE κ D (P i) ⊆
      densityExpansion M hE κ D (P (j - 1)) := by
    apply densityExpansion_mono
    have hstepj : j - 1 + 1 = j := by omega
    rw [← hstepj]
    exact hP hprev
  have heprev : e ∈ densityExpansion M hE κ D (P (j - 1)) := hQQ hiQ
  have heflat : e ∈ densityPathPriorFlat M hE κ D P j := by
    have hj : j ≠ 0 := by omega
    simp only [densityPathPriorFlat, if_neg hj]
    exact M.subset_closure _ (by simp [hE])
      (Set.mem_union_right (P j) heprev)
  exact (hK j hej).2
    (M.subset_closure (densityPathPriorFlat M hE κ D P j) (by simp [hE]) heflat)

/-- Collect the pairwise-disjoint independent batches into a monotone generator path. At every
stage the cumulative generators together with the current base span the density expansion, and
their total resource charge stays within the density budget. -/
theorem densityPath_cumulative_generators
    {α : Type*} [Fintype α] (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (hκ : 0 < κ) (D : Set α) (P : ℕ → Set α)
    (hP : Monotone P) (N : ℕ) :
    ∃ B K J : ℕ → Set α,
      (∀ j, M.IsBasis (B j) (densityPathPriorFlat M hE κ D P j)) ∧
      (∀ j, K j ⊆ (D ∩ densityExpansion M hE κ D (P j)) \
        M.closure (densityPathPriorFlat M hE κ D P j)) ∧
      (∀ j, M.Indep (B j ∪ K j)) ∧
      (∀ j, M.closure (B j ∪ K j) = densityExpansion M hE κ D (P j)) ∧
      (∀ j, κ * (K j).ncard +
        (D ∩ densityPathPriorFlat M hE κ D P j).ncard ≤
          (D ∩ densityExpansion M hE κ D (P j)).ncard) ∧
      Monotone J ∧
      (∀ j, K j ⊆ J j) ∧
      (∀ j ≤ N, J j ⊆ D) ∧
      (∀ j ≤ N, J j ⊆ densityExpansion M hE κ D (P j)) ∧
      (∀ j ≤ N, M.closure (P j ∪ J j) = densityExpansion M hE κ D (P j)) ∧
      κ * (J N).ncard ≤ (D ∩ densityExpansion M hE κ D (P N)).ncard := by
  classical
  obtain ⟨B, K, hB, hK, hInd, hSpan, hCost, hdisj⟩ :=
    densityPath_pairwise_disjoint_batches M hE κ hκ D P hP
  let J : ℕ → Set α := fun j =>
    Nat.rec (K 0) (fun i Ji => Ji ∪ K (i + 1)) j
  have hJmono : Monotone J := by
    intro i j hij
    induction j with
    | zero =>
        have : i = 0 := by omega
        subst i
        exact Subset.rfl
    | succ j ih =>
        by_cases hle : i ≤ j
        · exact (ih hle).trans subset_union_left
        · have : i = j + 1 := by omega
          subst i
          exact Subset.rfl
  have hKcum : ∀ j, K j ⊆ J j := by
    intro j
    induction j with
    | zero => simp [J]
    | succ j ih =>
        intro e he
        simp only [J]
        exact Or.inr he
  have hBclosure (j : ℕ) :
      M.closure (B j) = densityPathPriorFlat M hE κ D P j := by
    rw [(hB j).closure_eq_closure]
    cases j <;> simp [densityPathPriorFlat]
  have hgen : ∀ j,
      M.closure (P j ∪ J j) = densityExpansion M hE κ D (P j) := by
    intro j
    induction j with
    | zero =>
        have hspan := hSpan 0
        change M.closure (B 0 ∪ K 0) = _ at hspan
        calc
          M.closure (P 0 ∪ J 0) =
              M.closure (M.closure (P 0) ∪ K 0) := by
                simp only [J]
                exact (M.closure_union_closure_left_eq _ _).symm
          _ = M.closure (B 0 ∪ K 0) := by
                have hb0 : M.closure (B 0) = M.closure (P 0) := by
                  simpa [densityPathPriorFlat] using hBclosure 0
                rw [← hb0]
                exact M.closure_union_closure_left_eq _ _
          _ = densityExpansion M hE κ D (P 0) := hspan
    | succ j ih =>
        have hgenprev := ih
        have hqprev : J j ⊆ densityExpansion M hE κ D (P j) := by
          intro e he
          rw [← hgenprev]
          exact M.subset_closure _ (by simp [hE]) (Set.mem_union_right (P j) he)
        have hqmono : densityExpansion M hE κ D (P j) ⊆
            densityExpansion M hE κ D (P (j + 1)) := by
          apply densityExpansion_mono
          exact hP (Nat.le_succ j)
        have hR : densityPathPriorFlat M hE κ D P (j + 1) =
            M.closure (P (j + 1) ∪ densityExpansion M hE κ D (P j)) := by
          simp [densityPathPriorFlat]
        have hbase : M.closure (P (j + 1) ∪ J j) =
            densityPathPriorFlat M hE κ D P (j + 1) := by
          rw [hR]
          apply Subset.antisymm
          · apply M.closure_subset_closure
            exact union_subset subset_union_left (hqprev.trans subset_union_right)
          · apply Matroid.closure_subset_closure_of_subset_closure
            apply union_subset
            · exact subset_union_left.trans (M.subset_closure _ (by simp [hE]))
            · rw [← hgenprev]
              apply M.closure_subset_closure
              exact union_subset_union (hP (Nat.le_succ j)) Subset.rfl
        have hspan := hSpan (j + 1)
        have hnew : M.closure (P (j + 1) ∪ (J j ∪ K (j + 1))) =
            densityExpansion M hE κ D (P (j + 1)) := by
          calc
            _ = M.closure ((P (j + 1) ∪ J j) ∪ K (j + 1)) := by rw [union_assoc]
            _ = M.closure (M.closure (P (j + 1) ∪ J j) ∪ K (j + 1)) :=
              (M.closure_union_closure_left_eq _ _).symm
            _ = M.closure (densityPathPriorFlat M hE κ D P (j + 1) ∪ K (j + 1)) := by
              rw [hbase]
            _ = M.closure (B (j + 1) ∪ K (j + 1)) := by
              rw [← hBclosure (j + 1)]
              exact M.closure_union_closure_left_eq _ _
            _ = densityExpansion M hE κ D (P (j + 1)) := hspan
        simpa only [J, Nat.rec] using hnew
  have hJQ : ∀ j, J j ⊆ densityExpansion M hE κ D (P j) := by
    intro j e he
    rw [← hgen j]
    exact M.subset_closure _ (by simp [hE]) (Set.mem_union_right (P j) he)
  have hJD : ∀ j, J j ⊆ D := by
    intro j
    induction j with
    | zero =>
        intro e he
        exact (hK 0 he).1.1
    | succ j ih =>
        intro e he
        have he' : e ∈ J j ∪ K (j + 1) := by simpa only [J, Nat.rec] using he
        rcases he' with heJ | heK
        · exact ih heJ
        · exact (hK (j + 1) heK).1.1
  have hcard : κ * (J N).ncard ≤
      (D ∩ densityExpansion M hE κ D (P N)).ncard := by
    induction N with
    | zero =>
        have hc := hCost 0
        have hn : 0 ≤ (D ∩ densityPathPriorFlat M hE κ D P 0).ncard := Nat.zero_le _
        change κ * (K 0).ncard +
          (D ∩ densityPathPriorFlat M hE κ D P 0).ncard ≤ _ at hc
        change κ * (K 0).ncard ≤ _
        omega
    | succ j ih =>
        have hJprev : J j ⊆ densityExpansion M hE κ D (P j) := hJQ j
        have hQmono : densityExpansion M hE κ D (P j) ⊆
            densityExpansion M hE κ D (P (j + 1)) :=
          densityExpansion_mono M hE κ D (hP (Nat.le_succ j))
        have hR : densityExpansion M hE κ D (P j) ⊆
            densityPathPriorFlat M hE κ D P (j + 1) := by
          rw [show densityPathPriorFlat M hE κ D P (j + 1) =
            M.closure (P (j + 1) ∪ densityExpansion M hE κ D (P j)) by simp [densityPathPriorFlat]]
          exact subset_union_right.trans (M.subset_closure _ (by simp [hE]))
        have hd : Disjoint (J j) (K (j + 1)) := by
          rw [Set.disjoint_left]
          intro e heJ heK
          exact (hK (j + 1) heK).2
            (M.subset_closure _ (by simp [hE]) (hR (hJprev heJ)))
        have hDprev := hJD j
        have hJcost : κ * (J j).ncard ≤
            (D ∩ densityPathPriorFlat M hE κ D P (j + 1)).ncard := by
          have hsub : D ∩ densityExpansion M hE κ D (P j) ⊆
              D ∩ densityPathPriorFlat M hE κ D P (j + 1) :=
            inter_subset_inter_right D hR
          exact (ih).trans (Set.ncard_mono hsub)
        have hstep := hCost (j + 1)
        rw [show J (j + 1) = J j ∪ K (j + 1) by simp [J]]
        rw [Set.ncard_union_eq hd, Nat.mul_add]
        change κ * (K (j + 1)).ncard +
          (D ∩ densityPathPriorFlat M hE κ D P (j + 1)).ncard ≤ _ at hstep
        omega
  refine ⟨B, K, J, hB, hK, hInd, hSpan, hCost, hJmono, hKcum, ?_, ?_, ?_, hcard⟩
  · exact fun j hj => hJD j
  · exact fun j hj => hJQ j
  · exact fun j hj => hgen j

/-- Apply the cumulative independent-generator construction to the shared source's nominal
activation path. The resulting generators have the same path-span and exact total density budget
as `nominalPath_generators`, now with independent basis extensions at every activation stage. -/
theorem nominalPath_cumulative_independent_generators
    {α : Type*} [Fintype α] (M : Matroid α) (hE : M.E = Set.univ)
    (κ : ℕ) (hκ : 0 < κ) (D C : ℕ → Set α) (h : ℕ) :
    ∃ B K J : ℕ → Set α, ∃ Jtotal : Set α,
      (∀ j ≤ pathHorizon h,
        M.IsBasis (B j) (densityPathPriorFlat M hE κ (D h)
          (fun i => guardedPath M hE κ D C h (activation h + i)) j)) ∧
      (∀ j ≤ pathHorizon h,
        K j ⊆ (D h ∩ nominalPath M hE κ D C h (activation h + j)) \
          M.closure (densityPathPriorFlat M hE κ (D h)
            (fun i => guardedPath M hE κ D C h (activation h + i)) j)) ∧
      (∀ j ≤ pathHorizon h, M.Indep (B j ∪ K j)) ∧
      (∀ j ≤ pathHorizon h,
        M.closure (B j ∪ K j) = nominalPath M hE κ D C h (activation h + j)) ∧
      Jtotal ⊆ D h ∧ κ * Jtotal.ncard ≤ (D h).ncard ∧
      Monotone J ∧
      (∀ j, pathHorizon h ≤ j → J j = Jtotal) ∧
      (∀ j ≤ pathHorizon h, J j ⊆ Jtotal) ∧
      (∀ j ≤ pathHorizon h, K j ⊆ Jtotal) ∧
      (∀ j ≤ pathHorizon h, J j ⊆ D h) ∧
      (∀ j ≤ pathHorizon h,
        M.closure (guardedPath M hE κ D C h (activation h + j) ∪ J j) =
          nominalPath M hE κ D C h (activation h + j)) ∧
      (∀ {β : Type*} [Fintype β] [DecidableEq β] (label : β → α)
          (time : β → ℕ) (j : ℕ), j ≤ pathHorizon h →
        ∀ o, label o ∈ K j →
          (∀ p, time p < time o →
            label p ∈ M.closure (densityPathPriorFlat M hE κ (D h)
              (fun i => guardedPath M hE κ D C h (activation h + i)) j)) →
          o ∈ OAI.MatroidProphet.Pivots.keptOccurrences M label time) := by
  classical
  let P : ℕ → Set α := fun j => guardedPath M hE κ D C h (activation h + j)
  have hP : Monotone P := by
    intro i j hij
    apply guardedPath_mono M hE κ D C h
    have hij' : (i : ℤ) ≤ j := by exact_mod_cast hij
    omega
  obtain ⟨B, K, J, hB, hK, hInd, hSpan, hCost, hJmono, hKcum, hJD, hJQ, hgen, hcard⟩ :=
    densityPath_cumulative_generators M hE κ hκ (D h) P hP (pathHorizon h)
  have hnom (j : ℕ) :
      densityExpansion M hE κ (D h) (P j) =
        nominalPath M hE κ D C h (activation h + j) := by
    have hact : activation h ≤ activation h + (j : ℤ) := by omega
    simp [nominalPath, densityEnabled, P, hact]
  let Js : ℕ → Set α := fun j =>
    if j ≤ pathHorizon h then J j else J (pathHorizon h)
  have hJsmono : Monotone Js := by
    intro i j hij
    by_cases hi : i ≤ pathHorizon h
    · by_cases hj : j ≤ pathHorizon h
      · simpa [Js, hi, hj] using hJmono hij
      · have hbound := hJmono hi
        simpa [Js, hi, hj] using hbound
    · have hj : ¬ j ≤ pathHorizon h := by omega
      simp [Js, hi, hj]
  refine ⟨B, K, Js, J (pathHorizon h), ?_, ?_, ?_, ?_, ?_, ?_, hJsmono, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    exact hB j
  · intro j hj
    simpa only [hnom j] using hK j
  · intro j hj
    exact hInd j
  · intro j hj
    simpa only [hnom j] using hSpan j
  · exact hJD (pathHorizon h) le_rfl
  · calc
      κ * (J (pathHorizon h)).ncard ≤
          (D h ∩ densityExpansion M hE κ (D h) (P (pathHorizon h))).ncard := hcard
      _ ≤ (D h).ncard := Set.ncard_mono inter_subset_left
  · intro j hj
    by_cases hle : j ≤ pathHorizon h
    · have heq : j = pathHorizon h := Nat.le_antisymm hle hj
      subst j
      simp [Js]
    · simp [Js, hle]
  · intro j hj
    simpa [Js, hj] using hJmono hj
  · intro j hj
    exact (hKcum j).trans (hJmono hj)
  · intro j hj
    simpa [Js, hj] using hJD j hj
  · intro j hj
    simpa [Js, hj, P, hnom j] using hgen j hj
  · intro β _ _ label time j hj o ho hprior
    exact retained_of_outside_set_closure M label time o
      (densityPathPriorFlat M hE κ (D h)
        (fun i => guardedPath M hE κ D C h (activation h + i)) j)
      hprior (fun hmem => (hK j ho).2 hmem)

/-- The indexed batches from `densityPath_independent_generator_step` are retained if the actual
prefix is already spanned by the corresponding prior density flat. -/
theorem densityPath_generators_retained
    {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (M : Matroid α) (hE : M.E = Set.univ) (κ : ℕ) (hκ : 0 < κ)
    (D : Set α) (P : ℕ → Set α) (hP : Monotone P) (j : ℕ)
    (label : β → α) (time : β → ℕ) :
    ∃ B K : Set α,
      M.IsBasis B (densityPathPriorFlat M hE κ D P j) ∧
      K ⊆ (D ∩ densityExpansion M hE κ D (P j)) \
        M.closure (densityPathPriorFlat M hE κ D P j) ∧
      M.Indep (B ∪ K) ∧
      M.closure (B ∪ K) = densityExpansion M hE κ D (P j) ∧
      κ * K.ncard + (D ∩ densityPathPriorFlat M hE κ D P j).ncard ≤
        (D ∩ densityExpansion M hE κ D (P j)).ncard ∧
      (∀ o, label o ∈ K →
        (∀ p, time p < time o →
          label p ∈ M.closure (densityPathPriorFlat M hE κ D P j)) →
        o ∈ OAI.MatroidProphet.Pivots.keptOccurrences M label time) := by
  obtain ⟨B, K, hB, hK, hInd, hSpan, hCost⟩ :=
    densityPath_independent_generator_step M hE κ hκ D P hP j
  refine ⟨B, K, hB, hK, hInd, hSpan, hCost, ?_⟩
  intro o ho hprior
  exact retained_of_outside_set_closure M label time o
    (densityPathPriorFlat M hE κ D P j) hprior
    (fun hx => (hK ho).2 hx)

end TightCorner


