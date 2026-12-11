-- Prove2me | Definitions.hex_c7.hex_a0.Def_StableMatchingBounds_LocalCharging_FourPerson_Image
-- name    : StableMatchingBounds_LocalCharging_FourPerson_Image
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:17:06.820526+00:00
-- url     : https://prove2.me/theorems/c7a01982-d9d4-521c-b1e5-cf5ee348e3f3
-- title:
--   Image-class behavior near a four-person fork
-- statement:
--   Provides splitting and appending results for outward sequences and characterizes the permutation of a two-participant move as a swap. A linear extension with the fork prefix and its suffix analysis give image_bound_of_fork_swaps and bound the number of class I participants along the relevant chain.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/LocalCharging/FourPerson/Image.lean
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/LocalCharging/FourPerson/Image.lean#L11-L25, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/LocalCharging/FourPerson/Image.lean#L27-L37, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/LocalCharging/FourPerson/Image.lean#L39-L52, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/LocalCharging/FourPerson/Image.lean#L54-L79
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Order.Minimal
import Mathlib.Order.UpperLower.Principal
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Notation
import Definitions.hex_af.hex_fc.Def_StableMatchingBounds_AdditiveSavings_IntegratedSavings
import Definitions.hex_22.hex_c6.Def_StableMatchingBounds_AdditiveSavings_TailDeficit
import Definitions.hex_91.hex_05.Def_StableMatchingBounds_BasicSavings_Image
import Definitions.hex_d7.hex_dc.Def_StableMatchingBounds_BasicSavings_PartnerPermutation
import Definitions.hex_cf.hex_40.Def_StableMatchingBounds_BasicSavings_Simple
import Definitions.hex_8f.hex_e9.Def_StableMatchingBounds_BasicSavings_ThreePerson
import Definitions.hex_10.hex_3f.Def_StableMatchingBounds_Cone
import Definitions.hex_bd.hex_75.Def_StableMatchingBounds_ConeCandidates_SupportSize
import Definitions.hex_cc.hex_61.Def_StableMatchingBounds_ConeCandidates_UnrevealedDepth
import Definitions.hex_97.hex_f9.Def_StableMatchingBounds_Cone_Execution
import Definitions.hex_e5.hex_69.Def_StableMatchingBounds_Cone_Principal
import Definitions.hex_db.hex_1d.Def_StableMatchingBounds_GeometricBenchmark_Independent
import Definitions.hex_18.hex_57.Def_StableMatchingBounds_LocalCharging_Credit
import Definitions.hex_8b.hex_89.Def_StableMatchingBounds_LocalCharging_FourPerson_Minimal
import Definitions.hex_d5.hex_0c.Def_StableMatchingBounds_LocalCharging_FourPerson_Structure
import Definitions.hex_e7.hex_a7.Def_StableMatchingBounds_Preliminaries_Boundary
import Definitions.hex_ff.hex_27.Def_StableMatchingBounds_Preliminaries_OutwardOrder
import Definitions.hex_80.hex_bc.Def_StableMatchingBounds_Reveal
import Definitions.hex_e2.hex_37.Def_StableMatchingBounds_Reveal_PriorityMeasure
import Definitions.hex_78.hex_ce.Def_StableMatching_Algorithm_GaleShapley_Correctness
import Definitions.hex_a4.hex_df.Def_StableMatching_Algorithm_GaleShapley_Invariants
import Definitions.hex_34.hex_f4.Def_StableMatching_Algorithm_GaleShapley_Iteration
import Definitions.hex_89.hex_35.Def_StableMatching_Algorithm_GaleShapley_MatchingOutput
import Definitions.hex_6b.hex_3a.Def_StableMatching_Algorithm_GaleShapley_StableOutput
import Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
import Definitions.hex_ad.hex_f3.Def_StableMatching_Algorithm_GaleShapley_Step
import Definitions.hex_9a.hex_54.Def_StableMatching_Algorithm_GaleShapley_Termination
import Definitions.hex_ca.hex_08.Def_StableMatching_Basic_DisjointMarket
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_7f.hex_d7.Def_StableMatching_Basic_LabeledRanks
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_eb.hex_d8.Def_StableMatching_Basic_Submarket
import Definitions.hex_2f.hex_e2.Def_StableMatching_Examples_Basic
import Definitions.hex_c5.hex_39.Def_StableMatching_Lattice_Distributive
import Definitions.hex_2c.hex_2e.Def_StableMatching_Lattice_Finite
import Definitions.hex_53.hex_e1.Def_StableMatching_Lattice_Lattice
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order
import Definitions.hex_f4.hex_e6.Def_StableMatching_Lattice_PartnerThreshold
import Definitions.hex_75.hex_2a.Def_StableMatching_Rotation_Birkhoff
import Definitions.hex_fe.hex_69.Def_StableMatching_Rotation_ConstructExpose
import Definitions.hex_45.hex_32.Def_StableMatching_Rotation_DefEquality
import Definitions.hex_80.hex_cd.Def_StableMatching_Rotation_Edge
import Definitions.hex_15.hex_f7.Def_StableMatching_Rotation_Elimination_MatchingElimination
import Definitions.hex_de.hex_22.Def_StableMatching_Rotation_Elimination_PartnerConstruction
import Definitions.hex_f6.hex_fa.Def_StableMatching_Rotation_Equiv
import Definitions.hex_b5.hex_fa.Def_StableMatching_Rotation_Execution
import Definitions.hex_bd.hex_61.Def_StableMatching_Rotation_Exposed
import Definitions.hex_90.hex_2e.Def_StableMatching_Rotation_Order

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

variable {n : ℕ} {smp : SMP n} {D : LowerSet (Rotation smp)} {dir : OutwardDirection}

namespace FourPerson

/-- 合法な外向き実行列は、中間状態を共有していれば連結できる。 -/
private theorem outward_append {M N P : smp.StableMatching} {rs ts : List (Rotation smp)}
    (h : IsOutwardSequence dir M rs N) (hTail : IsOutwardSequence dir N ts P) :
    IsOutwardSequence dir M (rs ++ ts) P := by
  cases dir with
  | forward =>
    revert hTail
    induction h with
    | nil => exact id
    | cons ρ _ ih => intro hTail; exact .cons ρ (ih hTail)
  | backward =>
    revert hTail
    induction h with
    | nil => exact id
    | cons ρ _ ih => intro hTail; exact .cons ρ (ih hTail)

/-- 外向き実行列の先頭の1回を取り出す。 -/
private theorem outward_split_first {M N : smp.StableMatching} {ρ : Rotation smp}
    {rs : List (Rotation smp)} (h : IsOutwardSequence dir M (ρ :: rs) N) :
    ∃ P : smp.StableMatching, IsOutwardSequence dir M [ρ] P ∧ IsOutwardSequence dir P rs N := by
  cases dir with
  | forward =>
    cases h with
    | cons τ hTail => exact ⟨τ.eliminate, .cons τ (.nil _), hTail⟩
  | backward =>
    cases h with
    | cons τ hTail => exact ⟨τ.M, .cons τ (.nil _), hTail⟩

/-- 外向き実行列は、指定した接頭部分の実行後に分割できる。 -/
private theorem outward_split_append {M N : smp.StableMatching} {rs ts : List (Rotation smp)}
    (h : IsOutwardSequence dir M (rs ++ ts) N) :
    ∃ P : smp.StableMatching, IsOutwardSequence dir M rs P ∧ IsOutwardSequence dir P ts N := by
  induction rs generalizing M with
  | nil =>
    refine ⟨M, ?_, h⟩
    cases dir
    · exact Rotation.IsEliminationSequence.nil _
    · exact Rotation.IsUndoSequence.nil _
  | cons ρ rs ih =>
    obtain ⟨A, hFirst, hTail⟩ := outward_split_first h
    obtain ⟨P, hMid, hEnd⟩ := ih hTail
    exact ⟨P, outward_append hFirst hMid, hEnd⟩

/-- 2人だけの回転による相手の置換は、その2人の swap である。 -/
private theorem partnerPermutation_eq_swap_of_participants
    [DecidableEq smp.Man] {ρ : OutwardRotation D dir} {M N : smp.StableMatching}
    (h : IsOutwardSequence dir M [ρ.toRotation] N) {a b : smp.Man}
    (hPair : ρ.participants = {a, b}) :
    partnerPermutation M N = Equiv.swap a b := by
  have hCycle := h.partnerPermutation_isCycleOn
  change (partnerPermutation M N).IsCycleOn ρ.participants at hCycle
  rw [hPair] at hCycle
  have hMoves (m : smp.Man) : m ∈ ({a, b} : Set smp.Man) ↔ partnerPermutation M N m ≠ m := by
    rw [← hPair]
    exact h.containsMan_iff_partnerPermutation_ne m
  ext m
  by_cases hIn : m ∈ ({a, b} : Set smp.Man)
  · have hOut := Set.mem_insert_iff.mp (hCycle.1.1 hIn)
    have hNe := (hMoves m).mp hIn
    rcases Set.mem_insert_iff.mp hIn with rfl | hm
    · rw [Equiv.swap_apply_left]
      exact Set.mem_singleton_iff.mp (hOut.resolve_left hNe)
    · obtain rfl := Set.mem_singleton_iff.mp hm
      rw [Equiv.swap_apply_right]
      exact hOut.resolve_right fun h => hNe (Set.mem_singleton_iff.mp h)
  · have hFixed := not_ne_iff.mp (fun hMove => hIn ((hMoves m).mpr hMove))
    rw [hFixed]
    exact (Equiv.swap_apply_of_ne_of_ne
      (fun hma => hIn (by simp [hma])) (fun hmb => hIn (by simp [hmb]))).symm

/-- 回転列の間ずっと相手が2人に限られるなら、指定の男性を含む回転は高々1つである。 -/
private theorem eq_of_containsMan_of_two_partners {M N : smp.StableMatching}
    {rs : List (Rotation smp)} (h : IsOutwardSequence dir M rs N)
    (m : smp.Man) (w₁ w₂ : smp.Woman)
    (hPartners : ∀ xs ys : List (Rotation smp), rs = xs ++ ys →
      ∀ P : smp.StableMatching, IsOutwardSequence dir M xs P →
        P.matching.partnerOfMan m ∈ ({w₁, w₂} : Set smp.Woman))
    {ρ σ : Rotation smp} (hρ : ρ ∈ rs) (hσ : σ ∈ rs)
    (hmρ : ρ.ContainsMan m) (hmσ : σ.ContainsMan m) : ρ = σ := by
  classical
  induction rs generalizing M with
  | nil => simp at hρ
  | cons τ rs ih =>
    obtain ⟨A, hStep, hTail⟩ := outward_split_first h
    by_cases hτ : τ.ContainsMan m
    · have hAlone (π : Rotation smp) (hπ : π ∈ rs) (hmπ : π.ContainsMan m) : False := by
        obtain ⟨xs, ys, rfl⟩ := List.append_of_mem hπ
        obtain ⟨B, hBefore, hAfter⟩ := outward_split_append (rs := xs) hTail
        obtain ⟨C, hMove, _⟩ := outward_split_first hAfter
        have hLeft : M.matching.partnerOfMan m ≠ A.matching.partnerOfMan m := by
          intro hEq
          apply (hStep.containsMan_iff_partnerPermutation_ne m).mp hτ
          apply M.matching.equiv.injective
          change M.matching.partnerOfMan (partnerPermutation M A m) = _
          rw [partnerOfMan_partnerPermutation]
          exact hEq.symm
        have hB := hStep.partnerOfMan_ne_of_changed hBefore m hLeft
        have hC := hStep.partnerOfMan_ne_of_changed (outward_append hBefore hMove) m hLeft
        have hMSet := hPartners [] _ rfl M (by
          cases dir
          · exact Rotation.IsEliminationSequence.nil _
          · exact Rotation.IsUndoSequence.nil _)
        have hBSet := hPartners (τ :: xs) (π :: ys) rfl B (outward_append hStep hBefore)
        have hCSet := hPartners (τ :: (xs ++ [π])) ys (by simp [List.append_assoc]) C
          (outward_append hStep (outward_append hBefore hMove))
        have hEq : B.matching.partnerOfMan m = C.matching.partnerOfMan m := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hMSet hBSet hCSet
          rcases hMSet with hM | hM
          · exact (hBSet.resolve_left (fun hEq => hB (hM.trans hEq.symm))).trans
              (hCSet.resolve_left (fun hEq => hC (hM.trans hEq.symm))).symm
          · exact (hBSet.resolve_right (fun hEq => hB (hM.trans hEq.symm))).trans
              (hCSet.resolve_right (fun hEq => hC (hM.trans hEq.symm))).symm
        apply (hMove.containsMan_iff_partnerPermutation_ne m).mp hmπ
        apply B.matching.equiv.injective
        change B.matching.partnerOfMan (partnerPermutation B C m) = _
        rw [partnerOfMan_partnerPermutation]
        exact hEq.symm
      have hEq (π : Rotation smp) (hπ : π ∈ τ :: rs) (hmπ : π.ContainsMan m) : π = τ :=
        (List.mem_cons.mp hπ).resolve_right fun hMem => hAlone π hMem hmπ
      exact (hEq ρ hρ hmρ).trans (hEq σ hσ hmσ).symm
    · apply ih hTail ?_
        ((List.mem_cons.mp hρ).resolve_left fun hEq => hτ (hEq ▸ hmρ))
        ((List.mem_cons.mp hσ).resolve_left fun hEq => hτ (hEq ▸ hmσ))
      intro xs ys hEq P hPre
      exact hPartners (τ :: xs) ys (congrArg (τ :: ·) hEq) P (outward_append hStep hPre)

/-- 指定した3つの回転がなす部分コーンを先に実行する線形拡張を選べる。 -/
private theorem exists_linearExtension_with_fork_prefix (K : Cone D dir)
    {ρ τ σ : OutwardRotation D dir} (hρ : ρ ∈ K.minimalRotations)
    (hτ : τ ∈ K) (hσ : σ ∈ K) (hρτ : ρ ≠ τ) (hρσ : ρ ≠ σ) (hτσ : τ ≠ σ)
    (hτCone : (Cone.principal τ : Set (OutwardRotation D dir)) = {ρ, τ})
    (hσCone : (Cone.principal σ : Set (OutwardRotation D dir)) = {ρ, σ}) :
    ∃ rs : List (OutwardRotation D dir),
      (∀ π : OutwardRotation D dir, π ∈ ρ :: τ :: σ :: rs ↔ π ∈ K) ∧
      (ρ :: τ :: σ :: rs).Pairwise (fun a b => ¬ b ≤ a) := by
  classical
  obtain ⟨rs, hMem, hOrder⟩ := K.exists_linearExtension
  let pre := [ρ, τ, σ]
  let remaining := rs.filter (fun π => decide (π ∉ pre))
  have hρK := (show Minimal (· ∈ K) ρ from hρ).prop
  refine ⟨remaining, ?_, ?_⟩
  · intro π
    change π ∈ pre ++ remaining ↔ π ∈ K
    rw [List.mem_append]
    by_cases hPre : π ∈ pre
    · refine ⟨fun _ => ?_, fun _ => Or.inl hPre⟩
      simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hPre
      rcases hPre with rfl | rfl | rfl <;> assumption
    · simp [remaining, hPre, hMem]
  · change (pre ++ remaining).Pairwise _
    apply List.pairwise_append.mpr
    refine ⟨?_, hOrder.filter _, ?_⟩
    · have hNot₁ : ¬ τ ≤ ρ := fun h =>
        hρτ ((isMin_of_mem_minimalRotations hρ h).antisymm h)
      have hNot₂ : ¬ σ ≤ ρ := fun h =>
        hρσ ((isMin_of_mem_minimalRotations hρ h).antisymm h)
      have hNot₃ : ¬ σ ≤ τ := by
        intro h
        change σ ∈ (Cone.principal τ : Set _) at h
        rw [hτCone] at h
        exact (Set.mem_insert_iff.mp h).elim (fun h => hρσ h.symm)
          (fun h => hτσ (Set.mem_singleton_iff.mp h).symm)
      simp [pre, hNot₁, hNot₂, hNot₃]
    · intro a ha b hb hLe
      have hNew : b ∉ pre := by
        simpa [remaining] using (List.mem_filter.mp hb).2
      simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at ha
      apply hNew
      rcases ha with ha | ha | ha <;> subst a
      · have := hLe.antisymm (isMin_of_mem_minimalRotations hρ hLe)
        simp [pre, this]
      · change b ∈ (Cone.principal τ : Set _) at hLe
        rw [hτCone] at hLe
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hLe
        simp only [pre, List.mem_cons, List.not_mem_nil, or_false]
        exact hLe.elim Or.inl (fun h => Or.inr (Or.inl h))
      · change b ∈ (Cone.principal σ : Set _) at hLe
        rw [hσCone] at hLe
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hLe
        simp only [pre, List.mem_cons, List.not_mem_nil, or_false]
        exact hLe.elim Or.inl (fun h => Or.inr (Or.inr h))

/-- 最初の3つの swap の後、image の相手は最小 swap の2人の元の相手に限られる。 -/
private theorem fork_suffix_partners {M₀ M₁ M₂ M₃ N : smp.StableMatching}
    {ρ τ σ : OutwardRotation D dir} {rs : List (Rotation smp)}
    {a b c d : smp.Man}
    (hcd : c ≠ d) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d)
    (hFirst : IsOutwardSequence dir M₀ [ρ.toRotation] M₁)
    (hSecond : IsOutwardSequence dir M₁ [τ.toRotation] M₂)
    (hThird : IsOutwardSequence dir M₂ [σ.toRotation] M₃)
    (hρMen : ρ.participants = {c, d}) (hτMen : τ.participants = {a, c})
    (hσMen : σ.participants = {b, d})
    (hWithin : ∀ r ∈ ρ.toRotation :: τ.toRotation :: σ.toRotation :: rs,
      ∀ m : smp.Man, r.ContainsMan m → m ∈ ({c, d, a, b} : Set smp.Man))
    {xs ys : List (Rotation smp)} (hSplit : rs = xs ++ ys)
    (hPre : IsOutwardSequence dir M₃ xs N) :
    N.matching.partnerOfMan a ∈
      ({M₀.matching.partnerOfMan c, M₀.matching.partnerOfMan d} : Set smp.Woman) := by
  classical
  let w := M₀.matching.partnerOfMan
  have hWinj : Function.Injective w := M₀.matching.equiv.injective
  have hP₁ (m : smp.Man) :
      M₁.matching.partnerOfMan m = w (Equiv.swap c d m) := by
    rw [← partnerOfMan_partnerPermutation M₀ M₁, partnerPermutation_eq_swap_of_participants hFirst hρMen]
  have hP₂ (m : smp.Man) :
      M₂.matching.partnerOfMan m = w (Equiv.swap c d (Equiv.swap a c m)) := by
    rw [← partnerOfMan_partnerPermutation M₁ M₂, partnerPermutation_eq_swap_of_participants hSecond hτMen, hP₁]
  have hP₃ (m : smp.Man) :
      M₃.matching.partnerOfMan m = w (Equiv.swap c d (Equiv.swap a c (Equiv.swap b d m))) := by
    rw [← partnerOfMan_partnerPermutation M₂ M₃, partnerPermutation_eq_swap_of_participants hThird hσMen, hP₂]
  have hP₁c : M₁.matching.partnerOfMan c = w d := by simp [hP₁]
  have hP₁d : M₁.matching.partnerOfMan d = w c := by simp [hP₁]
  have hP₂c : M₂.matching.partnerOfMan c = w a := by
    simp [hP₂, Equiv.swap_apply_of_ne_of_ne hac had]
  have hP₃d : M₃.matching.partnerOfMan d = w b := by
    rw [hP₃, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hab.symm hbc,
      Equiv.swap_apply_of_ne_of_ne hbc hbd]
  have hTail₂ := outward_append hThird hPre
  have hTail₁ := outward_append hSecond hTail₂
  have hcC := hFirst.partnerOfMan_ne_of_changed hTail₁ c
    (show w c ≠ M₁.matching.partnerOfMan c by rw [hP₁c]; exact hWinj.ne hcd)
  have hcD := hSecond.partnerOfMan_ne_of_changed hTail₂ c
    (show M₁.matching.partnerOfMan c ≠ M₂.matching.partnerOfMan c by
      rw [hP₁c, hP₂c]; exact hWinj.ne had.symm)
  have hdD := hFirst.partnerOfMan_ne_of_changed hTail₁ d
    (show w d ≠ M₁.matching.partnerOfMan d by rw [hP₁d]; exact hWinj.ne hcd.symm)
  have hdC := (outward_append hSecond hThird).partnerOfMan_ne_of_changed hPre d
    (show M₁.matching.partnerOfMan d ≠ M₃.matching.partnerOfMan d by
      rw [hP₁d, hP₃d]; exact hWinj.ne hbc.symm)
  rw [hP₁c] at hcD
  rw [hP₁d] at hdC
  let S : Set smp.Man := {c, d, a, b}
  have hHistory := (outward_append hFirst hTail₁).image_partnerOfMan_eq S (by
    intro r hr m hm
    apply hWithin r _ m hm
    rw [hSplit]
    change r ∈ ρ.toRotation :: τ.toRotation :: σ.toRotation :: xs at hr
    simp only [List.mem_cons, List.mem_append] at hr ⊢
    tauto)
  have hPossible (m : smp.Man) (hm : m ∈ S) :
      N.matching.partnerOfMan m = w c ∨ N.matching.partnerOfMan m = w d ∨
        N.matching.partnerOfMan m = w a ∨ N.matching.partnerOfMan m = w b := by
    have hImage : N.matching.partnerOfMan m ∈ M₀.matching.partnerOfMan '' S :=
      hHistory.symm ▸ Set.mem_image_of_mem _ hm
    obtain ⟨u, hu, hEq⟩ := hImage
    simp only [S, Set.mem_insert_iff, Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · exact Or.inl hEq.symm
    · exact Or.inr (Or.inl hEq.symm)
    · exact Or.inr (Or.inr (Or.inl hEq.symm))
    · exact Or.inr (Or.inr (Or.inr hEq.symm))
  have hc : N.matching.partnerOfMan c = w a ∨ N.matching.partnerOfMan c = w b :=
    ((hPossible c (by simp [S])).resolve_left hcC.symm).resolve_left hcD.symm
  have hd : N.matching.partnerOfMan d = w a ∨ N.matching.partnerOfMan d = w b :=
    ((hPossible d (by simp [S])).resolve_left hdC.symm).resolve_left hdD.symm
  have hNowCD : N.matching.partnerOfMan c ≠ N.matching.partnerOfMan d :=
    N.matching.equiv.injective.ne hcd
  have hNowAC : N.matching.partnerOfMan a ≠ N.matching.partnerOfMan c :=
    N.matching.equiv.injective.ne hac
  have hNowAD : N.matching.partnerOfMan a ≠ N.matching.partnerOfMan d :=
    N.matching.equiv.injective.ne had
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases hPossible a (by simp [S]) with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · exfalso
    have hC := hc.resolve_left (fun h' => hNowAC (h.trans h'.symm))
    have hD := hd.resolve_left (fun h' => hNowAD (h.trans h'.symm))
    exact hNowCD (hC.trans hD.symm)
  · exfalso
    have hC := hc.resolve_right (fun h' => hNowAC (h.trans h'.symm))
    have hD := hd.resolve_right (fun h' => hNowAD (h.trans h'.symm))
    exact hNowCD (hC.trans hD.symm)

/-- fork の枝で1回参加した image は、残りの実行中に高々もう1回参加する。 -/
private theorem image_bound_of_fork_swaps (K : Cone D dir) {ρ τ σ : OutwardRotation D dir}
    (hρ : ρ ∈ K.minimalRotations) (hτ : τ ∈ K) (hσ : σ ∈ K)
    {a b c d : smp.Man}
    (hcd : c ≠ d) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hρMen : ρ.participants = {c, d}) (hτMen : τ.participants = {a, c})
    (hσMen : σ.participants = {b, d}) (hSupport : K.support = {c, d, a, b})
    (hτCone : (Cone.principal τ : Set (OutwardRotation D dir)) = {ρ, τ})
    (hσCone : (Cone.principal σ : Set (OutwardRotation D dir)) = {ρ, σ}) :
    ({r : OutwardRotation.ManChain D dir a | r.val ∈ K} : Set _).ncard ≤ 2 := by
  classical
  have haτ : a ∈ τ.participants := by rw [hτMen]; simp
  have hbσ : b ∈ σ.participants := by rw [hσMen]; simp
  have haρ : a ∉ ρ.participants := by rw [hρMen]; simp [hac, had]
  have hbρ : b ∉ ρ.participants := by rw [hρMen]; simp [hbc, hbd]
  have haσ : a ∉ σ.participants := by rw [hσMen]; simp [hab, had]
  have hρτ : ρ ≠ τ := fun h => haρ (h.symm ▸ haτ)
  have hρσ : ρ ≠ σ := fun h => hbρ (h.symm ▸ hbσ)
  have hτσ : τ ≠ σ := fun h => haσ (h ▸ haτ)
  obtain ⟨rs, hMem, hOrder⟩ := exists_linearExtension_with_fork_prefix K
    hρ hτ hσ hρτ hρσ hτσ hτCone hσCone
  have hSeq := K.isOutwardSequence_of_linearExtension (ρ :: τ :: σ :: rs) hMem hOrder
  obtain ⟨M₁, hFirst, hTail₁⟩ := outward_split_first hSeq
  obtain ⟨M₂, hSecond, hTail₂⟩ := outward_split_first hTail₁
  obtain ⟨M₃, hThird, hTail₃⟩ := outward_split_first hTail₂
  have hWithin (r : Rotation smp)
      (hr : r ∈ ρ.toRotation :: τ.toRotation :: σ.toRotation :: rs.map OutwardRotation.toRotation)
      (m : smp.Man) (hm : r.ContainsMan m) : m ∈ ({c, d, a, b} : Set smp.Man) := by
    have hMap : r ∈ (ρ :: τ :: σ :: rs).map OutwardRotation.toRotation := hr
    obtain ⟨ν, hν, rfl⟩ := List.mem_map.mp hMap
    rw [← hSupport]
    exact ⟨ν, (hMem ν).mp hν, hm⟩
  let S := {r : OutwardRotation.ManChain D dir a | r.val.toRotation ∈ rs.map OutwardRotation.toRotation}
  have hOne : S.ncard ≤ 1 := (Set.ncard_le_one_iff (Set.toFinite S)).mpr (by
    intro r t hr ht
    have hEq := eq_of_containsMan_of_two_partners hTail₃ a
      ((StableMatching.ofRotationLowerSet D).matching.partnerOfMan c)
      ((StableMatching.ofRotationLowerSet D).matching.partnerOfMan d)
      (fun _ _ hSplit _ hPre =>
        fork_suffix_partners hcd hab hac had hbc hbd hFirst hSecond hThird
          hρMen hτMen hσMen hWithin hSplit hPre)
      hr ht r.property t.property
    apply Subtype.ext
    apply le_antisymm <;> rw [OutwardRotation.le_iff] <;> cases dir <;> simp [hEq])
  let τa : OutwardRotation.ManChain D dir a := ⟨τ, haτ⟩
  have hSub : {r : OutwardRotation.ManChain D dir a | r.val ∈ K} ⊆ insert τa S := by
    intro r hr
    have hIn := (hMem r.val).mpr hr
    simp only [List.mem_cons] at hIn
    rcases hIn with h | h | h | h
    · exact (haρ (h ▸ r.property)).elim
    · exact Set.mem_insert_iff.mpr (Or.inl (Subtype.ext h))
    · exact (haσ (h ▸ r.property)).elim
    · exact Set.mem_insert_of_mem _ (show r ∈ S from List.mem_map.mpr ⟨r.val, h, rfl⟩)
  exact (Set.ncard_le_ncard hSub).trans ((Set.ncard_insert_le τa S).trans (Nat.succ_le_succ hOne))

end FourPerson

open FourPerson

/-- clean な4人コーン内で、image の男性が参加する回転は高々2つである。 -/
theorem Cone.ncard_manChain_le_two_of_mem_classI
    (K : Cone D dir) (v : smp.Man) (hK : K.IsCleanFourPerson)
    (hvI : v ∈ classI D dir) (hvK : v ∈ K.support) :
    ({ρ : OutwardRotation.ManChain D dir v | ρ.val ∈ K} : Set _).ncard ≤ 2 := by
  obtain hFork | hPair := (K.minimalRotations_structure hK).1
  · obtain ⟨ρ, hρSingleton⟩ := Set.ncard_eq_one.mp hFork.2
    have hρ : ρ ∈ K.minimalRotations := by rw [hρSingleton]; simp
    obtain ⟨⟨c, d, hcd, hρMen, hSupport, τ, σ, hτ, hσ, hτMen, hσMen, hτCone, hσCone⟩, _⟩ :=
      fork_type_structure_with_swaps K ρ hFork hρ
    have hcdVal : c.val ≠ d.val := fun h => hcd (Subtype.ext h)
    have hImages : imageOfC D dir c ≠ imageOfC D dir d :=
      (imageOfC_injective D dir).ne hcd
    have hNotSimple (x y : classC D dir) : imageOfC D dir x ≠ y.val := by
      intro h
      exact Set.disjoint_left.mp (disjoint_classI_simple D dir) ⟨x, rfl⟩ (h.symm ▸ y.property.1)
    rw [hSupport] at hvK
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hvK
    rcases hvK with h | h | h | h
    · subst v
      exact (Set.disjoint_left.mp (disjoint_classI_simple D dir) hvI c.property.1).elim
    · subst v
      exact (Set.disjoint_left.mp (disjoint_classI_simple D dir) hvI d.property.1).elim
    · subst v
      exact image_bound_of_fork_swaps K hρ hτ hσ hcdVal hImages
        (hNotSimple c c) (hNotSimple c d) (hNotSimple d c) (hNotSimple d d)
        hρMen hτMen hσMen hSupport hτCone hσCone
    · subst v
      apply image_bound_of_fork_swaps K hρ hσ hτ hcdVal.symm hImages.symm
        (hNotSimple d d) (hNotSimple d c) (hNotSimple c d) (hNotSimple c c)
        (hρMen.trans (Set.pair_comm _ _)) hσMen hτMen _ hσCone hτCone
      rw [hSupport]
      ext x
      simp [or_comm, or_left_comm]
  · have hSimple := (isSimple_iff_mem_classB_or_classC D dir v).mpr
      ((K.pair_type_structure hPair).1 hvK)
    exact (Set.disjoint_left.mp (disjoint_classI_simple D dir) hvI hSimple).elim

end StableMatchingBounds


