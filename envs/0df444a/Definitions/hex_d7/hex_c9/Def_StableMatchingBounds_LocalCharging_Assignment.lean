-- Prove2me | Definitions.hex_d7.hex_c9.Def_StableMatchingBounds_LocalCharging_Assignment
-- name    : StableMatchingBounds_LocalCharging_Assignment
-- status  : Definition
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:18:49.233793+00:00
-- url     : https://prove2.me/theorems/d7c94eb9-0014-57d2-ad4e-4862270006f2
-- title:
--   Requesters and valid charge assignments
-- statement:
--   Defines SimpleRequester and ImageRequester subtypes and the ChargeAssignment structure. Assignments choose eligible recipients, record the required support and capacity properties, and determine simpleRequestCount, imageRequestCount and load. chooseChargeAssignment packages the existence argument for use in total credits.
-- source:
--   Original Lean module: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/LocalCharging/Assignment.lean
--   Lean source: https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/LocalCharging/Assignment.lean#L9-L11, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/LocalCharging/Assignment.lean#L13-L15, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/LocalCharging/Assignment.lean#L18-L32, https://github.com/constantpi/StableMatchingBounds/blob/65354cbef1c607528bca73ed63292355bd8addf7/StableMatchingBounds/LocalCharging/Assignment.lean#L34-L50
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
import Definitions.hex_c7.hex_a0.Def_StableMatchingBounds_LocalCharging_FourPerson_Image
import Definitions.hex_8b.hex_89.Def_StableMatchingBounds_LocalCharging_FourPerson_Minimal
import Definitions.hex_d5.hex_0c.Def_StableMatchingBounds_LocalCharging_FourPerson_Structure
import Definitions.hex_7a.hex_da.Def_StableMatchingBounds_LocalCharging_Recipients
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

/-- 自己充足でない simple の依頼者。 -/
abbrev SimpleRequester (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :=
  {m : smp.Man // IsSimple D dir m ∧ ¬ IsSelfSufficientSimple D dir m}

/-- 自己充足でない image の依頼者。 -/
abbrev ImageRequester (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :=
  {a : classI D dir // ¬ IsSelfSufficientImage D dir a.val}

/-- 自己充足でない各依頼者に、所定の support 条件を満たす strong な受取人を割り当てる。 -/
structure ChargeAssignment (D : LowerSet (Rotation smp)) (dir : OutwardDirection) where
  simpleRecipient : SimpleRequester D dir → {h : smp.Man // IsStrong D dir h}
  imageRecipient : ImageRequester D dir → {h : smp.Man // IsStrong D dir h}
  simpleRecipient_spec (m : SimpleRequester D dir) :
    let h := (simpleRecipient m).val
    ∃ S : Set smp.Man,
      Cone.kthSupportSize D dir h 1 ≤ 5 ∧
      Cone.kthSupport D dir h 1 = some S ∧ m.val ∈ S
  imageRecipient_spec (a : ImageRequester D dir) :
    let h := (imageRecipient a).val
    ∃ S : Set smp.Man,
      Cone.kthSupportSize D dir h 1 ≤ 5 ∧
      Cone.kthSupport D dir h 1 = some S ∧
      (preimageOfI D dir a.val).val ∈ S ∧ (classI D dir ∩ S).Nonempty

/-- チャージ先の存在定理を使って、各依頼者の受取人を一人ずつ選ぶ。 -/
noncomputable def chooseChargeAssignment
    (D : LowerSet (Rotation smp)) (dir : OutwardDirection) :
    ChargeAssignment D dir := by
  classical
  choose hs Ss hStrongS hSizeS hSupportS hMemS using
    (fun m : SimpleRequester D dir =>
      exists_chargeRecipient_of_not_selfSufficientSimple
        D dir m.val m.property.1 m.property.2)
  choose hi Si hStrongI hSizeI hSupportI hMemI hImageI using
    (fun a : ImageRequester D dir =>
      exists_chargeRecipient_of_not_selfSufficientImage D dir a.val a.property)
  exact
    { simpleRecipient := fun m => ⟨hs m, hStrongS m⟩
      imageRecipient := fun a => ⟨hi a, hStrongI a⟩
      simpleRecipient_spec := fun m => ⟨Ss m, hSizeS m, hSupportS m, hMemS m⟩
      imageRecipient_spec := fun a => ⟨Si a, hSizeI a, hSupportI a, hMemI a, hImageI a⟩ }

/-- 指定した受取人に割り当てられた simple の依頼者数。 -/
noncomputable def ChargeAssignment.simpleRequestCount
    (A : ChargeAssignment D dir) (h : smp.Man) : ℕ :=
  {m : SimpleRequester D dir | (A.simpleRecipient m).val = h}.ncard

/-- 指定した受取人に割り当てられた image の依頼者数。 -/
noncomputable def ChargeAssignment.imageRequestCount
    (A : ChargeAssignment D dir) (h : smp.Man) : ℕ :=
  {a : ImageRequester D dir | (A.imageRecipient a).val = h}.ncard

/-- 指定した受取人への依頼額の合計。 -/
noncomputable def ChargeAssignment.load
    (A : ChargeAssignment D dir) (h : smp.Man) : ℝ :=
  creditUnit * (A.simpleRequestCount h : ℝ) +
    4 * creditUnit * (A.imageRequestCount h : ℝ)

end StableMatchingBounds


