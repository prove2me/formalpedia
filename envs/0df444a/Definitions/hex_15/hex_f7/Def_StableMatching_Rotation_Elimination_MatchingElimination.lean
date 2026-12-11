-- Prove2me | Definitions.hex_15.hex_f7.Def_StableMatching_Rotation_Elimination_MatchingElimination
-- name    : StableMatching_Rotation_Elimination_MatchingElimination
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T07:56:26.782991+00:00
-- url     : https://prove2.me/theorems/15f72b1f-fede-50ce-bfc1-b20eebf05791
-- title:
--   Elimination of an exposed rotation
-- statement:
--   Constructs the stable matching obtained by eliminating an exposed cycle. Participating men change to the next partner of the cycle and nonparticipants retain theirs. The induced relative permutation is a cycle on its participant set. covBy_eliminate proves that the result covers the original matching.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Elimination.lean
--   Lean source: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Elimination.lean#L338-L344, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Elimination.lean#L346-L353, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Elimination.lean#L355-L388, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Elimination.lean#L325-L329
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.
--   Paper: Ken-ichi Kawarabayashi, Hikaru Wada, and Masataka Yoneda, A Sub-3ⁿ Upper Bound on the Number of Stable Matchings, arXiv:2611.06604v1. Theorem 2.11 (corresponding result or component), PDF page 11, https://arxiv.org/pdf/2611.06604v1#page=11

import Mathlib
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order
import Definitions.hex_de.hex_22.Def_StableMatching_Rotation_Elimination_PartnerConstruction
import Definitions.hex_bd.hex_61.Def_StableMatching_Rotation_Exposed

variable {n : ℕ} {smp : StableMatching.SMP n}



namespace StableMatching

namespace SMP

namespace Rotation

namespace ExposedRotation

variable {smp : SMP n} {M : StableMatching smp}

/-- 安定マッチングから回転を除去したものを得る -/
noncomputable def eliminate
    (ρ : ExposedRotation smp) : StableMatching smp where
  matching := ρ.eliminatedMatching
  isStable := ρ.eliminatedMatching_isStable

/-- 除去後の男性の相手-/
@[simp]
theorem eliminate_partnerOfMan
    (ρ : ExposedRotation smp) (m : smp.Man) :
    ρ.eliminate.matching.partnerOfMan m = ρ.eliminatedPartner m := by
  exact ρ.eliminatedMatching_partnerOfMan m

/-- man iの相手がwoman i+1になる -/
@[simp]
theorem eliminate_partnerOfMan_man
    (ρ : ExposedRotation smp) (i : Fin ρ.k) :
    ρ.eliminate.matching.partnerOfMan (ρ.man i) =
      ρ.woman (cycleNext ρ.hk i) := by
  rw [ρ.eliminate_partnerOfMan, ρ.eliminatedPartner_man]

/-- 回転に含まれない相手は除去後も変わらない-/
theorem eliminate_partnerOfMan_of_not_contains
    (ρ : ExposedRotation smp) (m : smp.Man)
    (hm : ¬ ρ.ContainsMan m) :
    ρ.eliminate.matching.partnerOfMan m =
      ρ.M.matching.partnerOfMan m := by
  rw [ρ.eliminate_partnerOfMan,
    ρ.eliminatedPartner_of_not_contains m hm]

/-- ρ.M < ρ.eliminateを示す-/
theorem lt_eliminate
    (ρ : ExposedRotation smp) : ρ.M < ρ.eliminate := by
  apply lt_of_le_of_ne
  ·
    -- 男性にとって回転の除去は改善しないことを示す
    intro m
    by_cases hm : ρ.ContainsMan m
    ·
      obtain ⟨i, him⟩ := hm
      rw [← him]
      rw [ρ.matched, ρ.eliminate_partnerOfMan_man]
      apply Nat.le_of_lt
      exact ρ.movesDown i
    · rw [ρ.eliminate_partnerOfMan_of_not_contains m hm]
      simp
  ·
    -- man 0について相手が変わることを示す
    intro h
    let i0 : Fin ρ.k := ⟨0, by
      have hk := ρ.hk
      omega⟩
    let i1 : Fin ρ.k := ⟨1, ρ.hk⟩
    have hequal : ρ.M.matching.partnerOfMan (ρ.man i0) = ρ.eliminate.matching.partnerOfMan (ρ.man i0) := by simp [h]
    have h0 : ρ.M.matching.partnerOfMan (ρ.man i0) = ρ.woman i0 := by rw [ρ.matched]
    have h1 : ρ.eliminate.matching.partnerOfMan (ρ.man i0) = ρ.woman i1 := by
      simp [ρ.eliminate_partnerOfMan]
      congr
      simp [cycleNext, i0 ,i1]
      have hk := ρ.hk
      exact Nat.mod_eq_of_lt hk
    simp [h0, h1] at hequal
    apply ρ.woman_injective at hequal
    simp [i0, i1] at hequal

/-- 回転に含まれない男性についてはMとNでペアは同じ -/
theorem intermediate_partnerOfMan_of_not_contains
    (ρ : ExposedRotation smp)
    (N : StableMatching smp)
    (hMN : ρ.M ≤ N)
    (hNE : N ≤ ρ.eliminate)
    (m : smp.Man)
    (hm : ¬ ρ.ContainsMan m) :
    N.matching.partnerOfMan m = ρ.M.matching.partnerOfMan m := by
  have h₁ := hMN m
  have h₂ := hNE m
  rw [ρ.eliminate_partnerOfMan_of_not_contains m hm] at h₂
  exact Man.prefersOrEqual_antisymm m h₂ h₁

/-- Mとρ.eliminateの間のNはMまたはρ.eliminateのどちらかのパートナーと組むことになる。 -/
theorem intermediate_changed_eq_next
    (ρ : ExposedRotation smp)
    (N : StableMatching smp)
    (hMN : ρ.M ≤ N)
    (hNE : N ≤ ρ.eliminate)
    (i : Fin ρ.k)
    (hchange : N.matching.partnerOfMan (ρ.man i) ≠ ρ.M.matching.partnerOfMan (ρ.man i)) :
    N.matching.partnerOfMan (ρ.man i) = ρ.woman (cycleNext ρ.hk i) := by
  set w := N.matching.partnerOfMan (ρ.man i) with hw
  -- w は現在の woman i とは異なる
  have hw_ne : ρ.woman i ≠ w := by
    rw [ρ.matched] at hchange
    exact hchange.symm
  -- ρ.M ≤ N なので、wはwoman iよりも望ましい
  have hcur_lt : ρ.woman i ≺[ρ.man i] w := by
    apply (Man.prefers_iff_prefersOrEqual_and_ne (ρ.man i) (ρ.woman i) w).mpr
    constructor
    .
      rw [← ρ.matched, hw]
      exact hMN (ρ.man i)
    .
      exact hw_ne
  -- 女性側では N の方を好む
  have hwoman_lt : ρ.man i ≺[w] ρ.M.matching.partnerOfWoman w := by
    have hwoman_le : ρ.man i ≼[w] ρ.M.matching.partnerOfWoman w:= by
      have := (Lattice.le_iff_women_reverse ρ.M N).mp hMN w
      simp [hw] at this
      rw [hw]
      exact this
    have hwoman_ne : ρ.man i ≠ ρ.M.matching.partnerOfWoman w := by
      intro h
      rw [← matching_partnerOfWoman_woman ρ i] at h
      -- ρ.M.mathingの単射性を使う
      have := ρ.M.matching.partnerOfWoman_injective (ρ.woman i) w h
      contradiction
    exact (Woman.prefers_iff_prefersOrEqual_and_ne w (ρ.man i) (ρ.M.matching.partnerOfWoman w)).mpr ⟨hwoman_le, hwoman_ne⟩
  -- exposed rotation の nextIsBest
  have hbest := ρ.nextIsBest i w hcur_lt hwoman_lt

  -- 一方 N ≤ eliminate なので w ≼ next
  have hw_le_next : w ≼[ρ.man i] ρ.woman (cycleNext ρ.hk i) := by
    have h := hNE (ρ.man i)
    simp at h
    rw [hw]
    exact h

  exact Man.prefersOrEqual_antisymm (ρ.man i) hw_le_next hbest

/-- 中間変化は回転中の次の変化に伝播する -/
theorem intermediate_change_propagates
    (ρ : ExposedRotation smp)
    (N : StableMatching smp)
    (hMN : ρ.M ≤ N)
    (hNE : N ≤ ρ.eliminate)
    (i : Fin ρ.k)
    (hchange : N.matching.partnerOfMan (ρ.man i) ≠ ρ.M.matching.partnerOfMan (ρ.man i)) :
    N.matching.partnerOfMan (ρ.man (cycleNext ρ.hk i)) ≠ ρ.M.matching.partnerOfMan (ρ.man (cycleNext ρ.hk i)) := by
  have hi := ρ.intermediate_changed_eq_next N hMN hNE i hchange
  intro hnext
  set j := cycleNext ρ.hk i with hj
  rw [ρ.matched] at hnext
  rw [← hnext] at hi
  have hm_eq := N.matching.partnerOfMan_injective (ρ.man i) (ρ.man j) hi
  -- man i = man j となることが示された
  have ij_eq := ρ.man_injective hm_eq
  rw [hj] at ij_eq
  have hmoves := ρ.movesDown i
  rw [← ij_eq] at hmoves
  exact Man.prefers_irrefl (ρ.man i) (ρ.woman i) hmoves

/-- 中間変化は回転中の次の変化に伝播する -/
theorem intermediate_go_next_propagates
    (ρ : ExposedRotation smp)
    (N : StableMatching smp)
    (hMN : ρ.M ≤ N)
    (hNE : N ≤ ρ.eliminate)
    (i : Fin ρ.k)
    (hchange : N.matching.partnerOfMan (ρ.man i) = ρ.woman (cycleNext ρ.hk i)) :
    N.matching.partnerOfMan (ρ.man (cycleNext ρ.hk i)) = ρ.woman (cycleNext ρ.hk (cycleNext ρ.hk i)) := by
  have hneq : N.matching.partnerOfMan (ρ.man i) ≠ ρ.M.matching.partnerOfMan (ρ.man i) := by
    rw [ρ.matched]
    intro h
    rw [h] at hchange
    have hnext := ρ.movesDown i
    rw [hchange] at hnext
    exact Man.prefers_irrefl (ρ.man i) (ρ.woman (cycleNext ρ.hk i)) hnext
  have hnext := ρ.intermediate_change_propagates N hMN hNE i hneq
  have hnext_eq := ρ.intermediate_changed_eq_next N hMN hNE (cycleNext ρ.hk i) hnext
  exact hnext_eq

/-- cycleNextの反復値 -/
theorem cycleNext_iterate_val
    (ρ : ExposedRotation smp)
    (i : Fin ρ.k)
    (t : Nat) :
    (((cycleNext ρ.hk)^[t]) i).val =
      (i.val + t) % ρ.k := by
  induction t with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ t ih =>
    -- t+1回目の適用は、t回目の適用の結果にcycleNextを適用することと同じ
    -- rw [Function.iterate_succ_apply' (cycleNext i ρ.hk) t i]
    rw [Function.iterate_succ_apply' (cycleNext ρ.hk) t i]
    have hmod : (i.val + (t + 1)) % ρ.k = ((i.val + t) % ρ.k + 1) % ρ.k := by rw [← Nat.add_assoc, Nat.mod_add_mod]
    -- t回目の適用の結果をihで書き換える
    rw [hmod, ← ih]
    simp [cycleNext]

/-- 有限回の適用で到達可能 -/
theorem cycleNext_reachable
    (ρ : ExposedRotation smp)
    (i j : Fin ρ.k) :
    ∃ t : Nat, ((cycleNext ρ.hk)^[t]) i = j := by
  -- iからjまでの距離を計算する
  set t := (j.val + ρ.k - i.val) % ρ.k with ht
  exists t
  apply Fin.ext
  rw [ρ.cycleNext_iterate_val i t, ht]
  simp
  have h : ↑i + (↑j + ρ.k - ↑i) = ↑j + ρ.k := by omega
  simp [h, Nat.mod_eq_of_lt j.isLt]

theorem cycleNext_closed
    (ρ : ExposedRotation smp)
    (P : Fin ρ.k → Prop)
    (hstep : ∀ i, P i → P (cycleNext ρ.hk i))
    (i : Fin ρ.k)
    (hi : P i) :
    ∀ j, P j := by
  intro j
  obtain ⟨t, ht⟩ := ρ.cycleNext_reachable i j
  rw [← ht]
  have : ∀ t, P ((cycleNext ρ.hk)^[t] i) := by
    intro t
    induction t with
    | zero => exact hi
    | succ t ih =>
      rw [Function.iterate_succ_apply' (cycleNext ρ.hk) t i]
      exact hstep ((cycleNext ρ.hk)^[t] i) ih
  exact this t

/-- 回転の除去による相手の置換は、参加する男性全体の上で単一のサイクルをなす。 -/
theorem eliminate_partnerPermutation_isCycleOn
    (ρ : ExposedRotation smp) :
    Equiv.Perm.IsCycleOn
      (ρ.eliminate.matching.equiv.trans ρ.M.matching.equiv.symm)
      {m | ρ.ContainsMan m} := by
  let p : Equiv.Perm smp.Man :=
    ρ.eliminate.matching.equiv.trans ρ.M.matching.equiv.symm
  change p.IsCycleOn _
  have hNext (i : Fin ρ.k) : p (ρ.man i) = ρ.man (cycleNext ρ.hk i) := by
    apply ρ.M.matching.partnerOfMan_injective
    calc
      ρ.M.matching.partnerOfMan (p (ρ.man i)) =
          ρ.eliminate.matching.partnerOfMan (ρ.man i) :=
        ρ.M.matching.equiv.apply_symm_apply _
      _ = ρ.woman (cycleNext ρ.hk i) := ρ.eliminate_partnerOfMan_man i
      _ = ρ.M.matching.partnerOfMan (ρ.man (cycleNext ρ.hk i)) :=
        (ρ.matched _).symm
  refine ⟨⟨?_, p.injective.injOn, ?_⟩, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨cycleNext ρ.hk i, (hNext i).symm⟩
  · rintro _ ⟨j, rfl⟩
    refine ⟨ρ.man (cyclePrev ρ.hk j), ⟨_, rfl⟩, ?_⟩
    rw [hNext, ρ.cycleNext_cyclePrev]
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    obtain ⟨t, ht⟩ := ρ.cycleNext_reachable i j
    have hSemiconj : Function.Semiconj ρ.man (cycleNext ρ.hk) p :=
      fun i => (hNext i).symm
    refine ⟨(t : ℤ), ?_⟩
    rw [zpow_natCast, Equiv.Perm.coe_pow, ← hSemiconj.iterate_right t i, ht]

/-- 回転の除去前後の間に別の安定マッチングは存在しない。 -/
theorem covBy_eliminate
    (ρ : ExposedRotation smp) :
    CovBy ρ.M ρ.eliminate := by
  apply covBy_of_eq_or_eq ρ.lt_eliminate
  intro N hMN hNE
  by_cases hNM : N = ρ.M
  · exact Or.inl hNM
  .
    right
    -- このときNとMでペアが変わる男性が存在することを示す
    have hexists : ∃ i, N.matching.partnerOfMan (ρ.man i) ≠ ρ.M.matching.partnerOfMan (ρ.man i) := by
      -- 対偶を示す
      by_contra h
      push_neg at h
      apply hNM
      ext m
      by_cases hm : ρ.ContainsMan m
      · obtain ⟨i, rfl⟩ := hm
        exact h i
      · exact ρ.intermediate_partnerOfMan_of_not_contains N hMN hNE m hm
    obtain ⟨i, hi⟩ := hexists
    have hfirst := ρ.intermediate_changed_eq_next N hMN hNE i hi
    have hpropagate := ρ.intermediate_go_next_propagates N hMN hNE
    have := ρ.cycleNext_closed (fun i => N.matching.partnerOfMan (ρ.man i) = ρ.woman (cycleNext ρ.hk i)) hpropagate i hfirst

    ext m
    by_cases hm : ρ.ContainsMan m
    ·
      obtain ⟨i, rfl⟩ := hm
      have h := this i
      simp [h]
    .
      rw [ρ.eliminate_partnerOfMan_of_not_contains m hm]
      exact ρ.intermediate_partnerOfMan_of_not_contains N hMN hNE m hm

end ExposedRotation

end Rotation

end SMP

end StableMatching


