-- Prove2me | Definitions.hex_a4.hex_df.Def_StableMatching_Algorithm_GaleShapley_Invariants
-- name    : StableMatching_Algorithm_GaleShapley_Invariants
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T07:45:02.869342+00:00
-- url     : https://prove2.me/theorems/a4dfd70b-4d51-5347-b8b0-36cd80c42494
-- title:
--   Gale–Shapley proposal invariants
-- statement:
--   Defines valid engagements, totalProposals, the invariant that engaged women hold their best proposal, and the relation of engagement ranks to the next rank. The initial state satisfies the invariants and each proposal preserves them. These facts support correctness and termination of the iteration.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Algorithm/GaleShapley/Invariants.lean
--   Lean source: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Algorithm/GaleShapley/Invariants.lean#L7-L14, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Algorithm/GaleShapley/Invariants.lean#L17-L69, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Algorithm/GaleShapley/Invariants.lean#L71-L74, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Algorithm/GaleShapley/Invariants.lean#L76-L80
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
import Definitions.hex_ad.hex_f3.Def_StableMatching_Algorithm_GaleShapley_Step
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability

variable {n : ℕ} {smp : StableMatching.SMP n}



namespace StableMatching

namespace SMP

namespace GSState

/-- 有効なエンゲージメントを表す述語。-/
def ValidEngagement
    {smp : SMP n}
    (s : GSState smp) : Prop :=
  ∀ w₁ w₂ m,
    s.engaged w₁ = some m →
    s.engaged w₂ = some m →
    w₁ = w₂

/-- 提案ステップは有効なエンゲージメントを保持する -/
theorem proposeStep_preserves_validEngagement
    {smp : SMP n}
    (s : GSState smp)
    (m : smp.Man)
    (hm : ¬ s.isEngaged m)
    (hnext : s.nextRank m < n)
    (hvalid : s.ValidEngagement) :
    (proposeStep s m hnext).ValidEngagement := by
  simp [proposeStep, GSState.ValidEngagement]

  set w := s.proposedWoman m hnext with hw
  set changed_engaged := fun w' => if w' = w then some m else s.engaged w' with hchanged
  have changed_is_valid: ∀ w₁ w₂ m',
      changed_engaged w₁ = some m' →
      changed_engaged w₂ = some m' →
      w₁ = w₂ := by
    intro w₁ w₂ m' h₁ h₂
    by_cases hw₁ : w₁ = w
    ·
      simp [hw₁, hchanged] at h₁
      by_cases hw₂ : w₂ = w
      · simp_all
      .
        simp [hw₂, hchanged] at h₂
        exfalso
        apply hm
        simp [GSState.isEngaged, h₁]
        exists w₂
    .
      simp [hw₁, hchanged] at h₁
      by_cases hw₂ : w₂ = w
      · simp [hw₂, hchanged] at h₂
        exfalso
        apply hm
        simp [GSState.isEngaged, h₂]
        exists w₁
      .
        simp [hw₂, hchanged] at h₂
        exact hvalid w₁ w₂ m' h₁ h₂
  match s.engaged w with
  | none =>
    simp [receivesProposal]
    exact changed_is_valid
  | some cur_m =>
    simp [receivesProposal]
    by_cases hpref : m ≺[w] cur_m
    ·
      simp [hpref] at *
      exact changed_is_valid
    .
      simp [hpref] at *
      exact hvalid

/-- 初期状態において有効なエンゲージメントが成立することを示す -/
theorem initial_validEngagement
    {smp : SMP n} :
    (GSState.initial smp).ValidEngagement := by simp [initial, ValidEngagement]

/-- 提案の回数を計算する。Σ_m  (s.nextRank m).val) -/
def totalProposals
    {smp : SMP n}
    (s : GSState smp) : Nat :=
  ∑ m : smp.Man, (s.nextRank m).val

/-- (m, w)が今回の提案ペアでないなら、wに提案したことがある男性集合は変わらない -/
theorem proposeStep_hasProposed_of_ne
    {smp : SMP n}
    (s : GSState smp)
    (m : smp.Man)
    (hnext : s.nextRank m < n)
    (w : smp.Woman)
    (hne : w ≠ s.proposedWoman m hnext)
    : ∀ m': smp.Man, (proposeStep s m hnext).hasProposed m' w ↔ s.hasProposed m' w := by
  intro m'
  unfold proposeStep hasProposed
  if hm : m' = m then
    simp [hm]
    have woman_to_rank_inj := manRank_injective m
    -- manRank m w ≠ manRank m (s.proposedWoman m hnext) であることを示す必要がある
    set next_rank_m : Fin n := ⟨s.nextRank m, hnext⟩ with hnext_rank
    have h_proposed_rank : smp.manRank m (s.proposedWoman m hnext) = next_rank_m := by simp [proposedWoman, hnext_rank]
    have h_ne : smp.manRank m w ≠ next_rank_m := by
      intro h_eq
      rw [← h_proposed_rank] at h_eq
      have h_eq' : w = s.proposedWoman m hnext := woman_to_rank_inj h_eq
      contradiction
    have h_ne_val: (smp.manRank m w).val ≠ next_rank_m.val := by
      intro h_eq
      have h_eq' : smp.manRank m w = next_rank_m := Fin.val_inj.mp h_eq
      contradiction
    set next_rank_m_val := (next_rank_m).val
    set man_rank_m_w_val := (smp.manRank m w).val
    omega
  else
    simp [hm]

/-- 女性が過去に提案してきた男性の中で最良の人と仮の婚約をしている -/
def allWomenEngagedToBestProposal
    {smp : SMP n}
    (s : GSState smp)
    : Prop :=
  -- 各ペア(m, w)について、男性mが女性wに提案したことがある場合、女性wは男性mと仮の婚約をしているか、または女性wは男性mよりも好ましい男性と仮の婚約をしていることを保証する。
  ∀ m: smp.Man, ∀ w: smp.Woman, s.hasProposed m w → match s.engaged w with
    | none => False
    | some cur_m => cur_m ≼[w] m

/-- allWomenEngagedToBestProposalがアルゴリズム中で保持される -/
theorem proposeStep_preserves_allWomenEngagedToBestProposal
    {smp : SMP n}
    (s : GSState smp)
    (m : smp.Man)
    (hnext : s.nextRank m < n)
    (hvalid : s.allWomenEngagedToBestProposal) :
    (proposeStep s m hnext).allWomenEngagedToBestProposal := by
  unfold allWomenEngagedToBestProposal at *
  intro m_1 w new_proposed
  have hvalid_mw := hvalid m_1 w
  set next_rank_m : Fin n := ⟨s.nextRank m, hnext⟩ with hnext_rank
  -- set new_s := proposeStep s m hm hnext with hnew_s
  -- wが提案相手かどうかで場合分けをする
  -- if h_w_is_proposed : w = smp.womanAtRank m next_rank_m then
  if h_w_is_proposed : w = s.proposedWoman m hnext then
    -- wが提案相手の場合、m_1が現在の提案男性mと同じかどうかで場合分けをする
    if h_m_eq : m_1 = m then
      simp [h_m_eq]
      -- m_1が現在の提案男性mと同じ場合
      -- 提案が受け入れられたかどうかで場合分けをする
      if h_accept : receivesProposal w m (s.engaged w) then
        -- 提案が受け入れられた場合
        -- simp [proposeStep, ← h_w_is_proposed, h_accept]
        simp [proposeStep, ← h_w_is_proposed]
        simp [h_accept]
      else
        -- 提案が拒否された場合
        simp [proposeStep, ← h_w_is_proposed]
        simp [h_accept]
        unfold receivesProposal at h_accept
        match engaged:s.engaged w with
        | none =>
          simp [engaged] at h_accept
        | some cur_m =>
          simp [engaged] at h_accept
          simp
          unfold Woman.Prefers Woman.PrefersOrEqual at *
          -- womanRank関数がinjectiveであることを用いて m = cur_m ↔ womanRank w m = womanRank w cur_m を示す
          have : m = cur_m ↔ womanRank w m = womanRank w cur_m := by
            constructor
            · intro h_eq
              rw [h_eq]
            · intro h_eq
              exact womanRank_injective w h_eq
          omega
    else
      -- m_1が現在の提案男性mと異なる場合
      -- まず、sの時点でwがm_1に提案されたことがあることを示す。
      have : s.hasProposed m_1 w := by
        simp [hasProposed]
        simp [hasProposed, proposeStep, h_m_eq] at new_proposed
        exact new_proposed
      have hprev_mw := hvalid_mw this
      match pre_engage:s.engaged w with
      | none =>
        simp [pre_engage] at hprev_mw
      | some prev_m =>
        simp [pre_engage] at hprev_mw
        if h_accept : receivesProposal w m (s.engaged w) then
          -- 提案が受け入れられた場合
          simp [proposeStep, ← h_w_is_proposed]
          simp [h_accept]
          -- unfold receivesProposal at h_accept
          simp [receivesProposal, pre_engage] at h_accept
          unfold Woman.Prefers Woman.PrefersOrEqual at *
          omega
        else
          -- 提案が拒否された場合
          simp [proposeStep, ← h_w_is_proposed]
          simp [h_accept]
          simp [pre_engage]
          exact hprev_mw
  else
    -- wが提案相手でない場合、wに提案したことがある男性集合は変わらない。
    -- そして現在の相手も変わらない。
    have invariant_engage:= proposeStep_engaged_of_ne s m hnext w h_w_is_proposed
    -- rw [← hnew_s] at invariant_engage
    simp [invariant_engage]
    have hprev_mw := proposeStep_hasProposed_of_ne s m hnext w h_w_is_proposed m_1
    -- rw [← hnew_s] at hprev_mw
    simp [hprev_mw] at new_proposed
    exact hvalid_mw new_proposed

/-- 初期状態において、すべての女性は過去に提案してきた男性の中で最良の人と仮の婚約をしていることを示す -/
theorem initial_allWomenEngagedToBestProposal
    {smp : SMP n} :
    (GSState.initial smp).allWomenEngagedToBestProposal := by simp [initial, allWomenEngagedToBestProposal, hasProposed]

/-- 仮の婚約をしている相手のランクよりもnextRankのほうが大きい -/
def nextRank_gt_engagedRank
    {smp : SMP n}
    (s : GSState smp)
    : Prop :=
  ∀ m: smp.Man, ∀ w: smp.Woman, s.engaged w = some m → (s.nextRank m).val = (smp.manRank m w).val + 1

/-- nextRank_gt_engagedRankがアルゴリズム中で保持される -/
theorem proposeStep_preserves_nextRank_gt_engagedRank
    {smp : SMP n}
    (s : GSState smp)
    (m : smp.Man)
    (hm: ¬ s.isEngaged m)
    (hnext : s.nextRank m < n)
    (hvalid : s.nextRank_gt_engagedRank) :
    (proposeStep s m hnext).nextRank_gt_engagedRank := by
  unfold nextRank_gt_engagedRank at *
  intro m_1 w_1 h_engaged

  -- proposedWomanがw_1と同じかどうかで場合分けをする
  if h_w_eq : w_1 = s.proposedWoman m hnext then
    simp [proposeStep,] at *
    simp [← h_w_eq] at h_engaged

    if h_accept : receivesProposal w_1 m (s.engaged w_1) then
      -- 提案が受け入れられた場合は m_1 = mであることがわかる
      simp [h_accept] at h_engaged
      simp [← h_engaged]
      -- そして w_1は提案相手なので、manRank m w_1 = nextRank m であることがわかる
      simp [proposedWoman] at h_w_eq
      have : (manRank m w_1).val = (s.nextRank m).val := by
        rw [h_w_eq]
        simp [manRank_womanAtRank]
      rw [this]
    else
      -- 提案が拒否された場合
      simp [h_accept] at h_engaged
      -- もともとm_1はw_1と仮の婚約をしていたことになる
      have := hvalid m_1 w_1 h_engaged
      if h_m_eq : m_1 = m then
        simp [h_m_eq] at h_engaged
        simp [isEngaged] at hm
        exfalso
        exact hm w_1 h_engaged
      else
        simp [h_m_eq]
        exact this
  else
    -- proposedWomanがw_1と異なる場合、engagedは変わらないので、sの時点での不等式を使う
    have h_engaged_prev := proposeStep_engaged_of_ne s m hnext w_1 h_w_eq
    rw [h_engaged_prev] at h_engaged
    have := hvalid m_1 w_1 h_engaged
    simp [proposeStep_nextRank]
    if h_m_eq : m_1 = m then
      simp [h_m_eq] at h_engaged
      simp [isEngaged] at hm
      exfalso
      exact hm w_1 h_engaged
    else
      simp [h_m_eq]
      exact this

/-- 初期状態において、nextRank_gt_engagedRankが成り立つ -/
theorem initial_nextRank_gt_engagedRank
    {smp : SMP n} :
    (GSState.initial smp).nextRank_gt_engagedRank := by
  simp [initial, nextRank_gt_engagedRank]

end GSState

end SMP

end StableMatching


