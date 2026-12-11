-- Prove2me | Definitions.hex_80.hex_cd.Def_StableMatching_Rotation_Edge
-- name    : StableMatching_Rotation_Edge
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T07:54:03.712022+00:00
-- url     : https://prove2.me/theorems/80cdb9ef-bb61-50ba-aaa7-717360ae5bd8
-- title:
--   Stable matching covers and their join-irreducibles
-- statement:
--   Defines SMEdge as a cover in the stable matching lattice. Supplies the absence of intermediate stable partners for changed pairs and constructs the unique join-irreducible associated with an edge. This representation is used to define and order rotations.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Edge.lean
--   Lean source: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Edge.lean#L7-L10, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Edge.lean#L12-L13, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Edge.lean#L15-L16, https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Edge.lean#L18-L19
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Mathlib.Order.Irreducible
import Definitions.hex_78.hex_ce.Def_StableMatching_Algorithm_GaleShapley_Correctness
import Definitions.hex_a4.hex_df.Def_StableMatching_Algorithm_GaleShapley_Invariants
import Definitions.hex_34.hex_f4.Def_StableMatching_Algorithm_GaleShapley_Iteration
import Definitions.hex_89.hex_35.Def_StableMatching_Algorithm_GaleShapley_MatchingOutput
import Definitions.hex_6b.hex_3a.Def_StableMatching_Algorithm_GaleShapley_StableOutput
import Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
import Definitions.hex_ad.hex_f3.Def_StableMatching_Algorithm_GaleShapley_Step
import Definitions.hex_9a.hex_54.Def_StableMatching_Algorithm_GaleShapley_Termination
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_c5.hex_39.Def_StableMatching_Lattice_Distributive
import Definitions.hex_2c.hex_2e.Def_StableMatching_Lattice_Finite
import Definitions.hex_53.hex_e1.Def_StableMatching_Lattice_Lattice
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order
import Definitions.hex_f4.hex_e6.Def_StableMatching_Lattice_PartnerThreshold

variable {n : ℕ} {smp : StableMatching.SMP n}



namespace StableMatching

namespace SMP

namespace Rotation

structure SMEdge (smp : SMP n) where
  source : StableMatching smp
  target : StableMatching smp
  covBy : CovBy source target

theorem SMEdge.lt (e : SMEdge smp) : e.source < e.target :=
  e.covBy.lt

theorem SMEdge.le (e : SMEdge smp) : e.source ≤ e.target :=
  e.covBy.le

theorem SMEdge.ne (e : SMEdge smp) : e.source ≠ e.target :=
  e.covBy.ne

theorem SMEdge.not_exists_between (e : SMEdge smp) :
    ¬ ∃ M : StableMatching smp, e.source < M ∧ M < e.target := by
  intro h
  obtain ⟨M, h1, h2⟩ := h
  cases e.covBy.eq_or_eq h1.le h2.le with
  | inl h3 => exact h1.ne h3.symm
  | inr h4 => exact h2.ne h4

/-- 被覆辺の両端での相手の間には、その男性の安定相手は存在しない。 -/
theorem SMEdge.not_exists_intermediate_stable_partner
    (e : SMEdge smp) (m : smp.Man) (w : smp.Woman)
    (hsource : e.source.matching.partnerOfMan m ≺[m] w)
    (htarget : w ≺[m] e.target.matching.partnerOfMan m) :
    ¬ ∃ P : StableMatching smp, P.matching.partnerOfMan m = w := by
  rintro ⟨P, hP⟩
  let Q := (e.source ⊔ P) ⊓ e.target
  have hsourceQ : e.source ≤ Q := le_inf le_sup_left e.le
  have hQtarget : Q ≤ e.target := inf_le_right
  have hsup : (e.source ⊔ P).matching.partnerOfMan m = w := by
    rw [Lattice.sup_partnerOfMan, Lattice.menWorsePartner, hP, if_pos hsource]
  have hQ : Q.matching.partnerOfMan m = w := by
    change ((e.source ⊔ P) ⊓ e.target).matching.partnerOfMan m = w
    rw [Lattice.inf_partnerOfMan, Lattice.menBetterPartner, hsup, if_pos htarget]
  apply e.not_exists_between
  refine ⟨Q, lt_of_le_of_ne hsourceQ ?_, lt_of_le_of_ne hQtarget ?_⟩
  · intro h
    rw [h, hQ] at hsource
    exact m.prefers_irrefl w hsource
  · intro h
    rw [← h, hQ] at htarget
    exact m.prefers_irrefl w htarget

/-- 被覆辺の終点以下で始点以下でない `SupIrred` 元は一意に存在する。 -/
theorem SMEdge.existsUnique_supIrred (e : SMEdge smp) :
    ∃! j : StableMatching smp, SupIrred j ∧ j ≤ e.target ∧ ¬ j ≤ e.source := by

  -- まず、被覆関係からMとNを取り出す
  set M := e.source
  set N := e.target
  have hmn : M < N := e.lt
  -- M < Nより、ある男性mが存在してM(m) < N(m)となる。lt_iff_le_and_not_eq_manを使う
  obtain ⟨m, h_m⟩ := ((Lattice.lt_iff_le_and_not_eq_man M N).mp hmn).2
  -- その男性mに対して、partnerThresholdを使う
  set w := M.matching.partnerOfMan m with hw
  have hWorse : ∃ P : StableMatching smp, w ≺[m] P.matching.partnerOfMan m := by
    exists N
  set j := Lattice.partnerThreshold m w with hj
  have hjProps : SupIrred j ∧ j ≤ N ∧ ¬ j ≤ M := by
    -- ここに、今書いている j の性質の証明を置く
    constructor
    . exact Lattice.supIrred_partnerThreshold m w (by exists M) (by exists N)
    . constructor
      . exact (Lattice.partnerThreshold_le_iff m w hWorse N).mpr h_m
      .
        rw [hj]
        intro h
        have := (Lattice.partnerThreshold_le_iff m w hWorse M).mp h
        rw [hw] at this
        exact m.prefers_irrefl w this
  refine ⟨j, hjProps, ?_⟩

  intro k kProps
  have le_of_props (a b : StableMatching smp)
      (ha : SupIrred a ∧ a ≤ N ∧ ¬ a ≤ M)
      (hb : SupIrred b ∧ b ≤ N ∧ ¬ b ≤ M) : a ≤ b := by
    have hLt : M < M ⊔ b := by
      apply lt_of_le_of_ne le_sup_left
      intro h
      exact hb.2.2 (sup_eq_left.mp h.symm)
    -- 被覆関係から M ⊔ b = N が従う。
    have hSup : M ⊔ b = N := by
      have hLe : M ⊔ b ≤ N := sup_le e.le hb.2.1
      exact (lt_or_eq_of_le hLe).resolve_left (e.covBy.2 hLt)
    have hDecomp : (a ⊓ M) ⊔ (a ⊓ b) = a := by
      rw [← inf_sup_left, hSup]
      exact inf_eq_left.mpr ha.2.1
    have hInfNe : a ⊓ M ≠ a := by
      intro h
      exact ha.2.2 (inf_eq_left.mp h)
    exact inf_eq_left.mp ((ha.1.2 hDecomp).resolve_left hInfNe)
  exact le_antisymm (le_of_props k j kProps hjProps) (le_of_props j k hjProps kProps)

/-- 被覆辺の終点以下で始点以下でない唯一の `SupIrred` 元。 -/
noncomputable def SMEdge.supIrred (e : SMEdge smp) : StableMatching smp :=
  Classical.choose e.existsUnique_supIrred.exists

/-- 被覆辺に対応する元は `SupIrred` で、終点以下かつ始点以下ではない。 -/
theorem SMEdge.supIrred_spec (e : SMEdge smp) :
    SupIrred e.supIrred ∧ e.supIrred ≤ e.target ∧ ¬ e.supIrred ≤ e.source :=
  Classical.choose_spec e.existsUnique_supIrred.exists

end Rotation

end SMP

end StableMatching


