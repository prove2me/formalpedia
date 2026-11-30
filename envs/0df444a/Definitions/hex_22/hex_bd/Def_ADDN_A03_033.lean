-- Prove2me | Definitions.hex_22.hex_bd.Def_ADDN_A03_033
-- name    : ADDN_A03_033
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:04:02.727337+00:00
-- url     : https://prove2.me/theorems/22bd88b8-9c32-5524-b55d-c5d8d936d907
-- title:
--   ADDN library part A03_033
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.TimingProtocol`, `Counting.TimingProtocolCorrectness`, `Counting.ExecutableRefinementCertificate`, `Counting.ExecutableRefinementComplete`, `Counting.ExecutableRefinementCompleteWeights`, `Counting.ExecutableRefinementEquivalence`, `Counting.ExecutableRefinementSchedule`, `Counting.ExecutableRefinementProtocol`, `Counting.ExecutableRefinementCore`, `Counting.ProtocolStateEncoding`, `Counting.StackVistaMessageRead`, `Counting.StackDagAddCountMerge`, `Counting.StackDagAddCountActions`, `Counting.StackDagAddCountSelect` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A02_004`, `Definitions.Def_ADDN_A02_021`, `Definitions.Def_ADDN_A02_027`, `Definitions.Def_ADDN_Q01_02`, `Definitions.Def_ADDN_Q01_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_5c.hex_a8.Def_ADDN_A02_004
import Definitions.hex_20.hex_40.Def_ADDN_A02_021
import Definitions.hex_54.hex_80.Def_ADDN_A02_027
import Definitions.hex_21.hex_c2.Def_ADDN_Q01_02
import Definitions.hex_f1.hex_41.Def_ADDN_Q01_03

section
set_option backward.isDefEq.respectTransparency false
namespace Counting.TimingProtocol
open DirectedCounting PaperHistory
open TimingProtocolLocal
abbrev State := (t : ℕ) × FullHistory t
def pack (t : ℕ) (H : FullHistory t) : State := ⟨t, H⟩
def atDepth (t : ℕ) (s : State) : Option (FullHistory t) :=
  if eq : s.1 = t then some (cast (congrArg FullHistory eq) s.2) else none
@[simp] theorem atDepth_pack (t : ℕ) (H : FullHistory t) : atDepth t (pack t H) = some H := by
  simp [atDepth, pack]
def update (old : State) (messages : Multiset State) (outdegree : ℕ) : State :=
  pack (old.1 + 1) (old.2, outdegree, messages.filterMap (atDepth old.1))
@[simp] theorem update_packed (t : ℕ) (H : FullHistory t)
    (messages : Multiset (FullHistory t)) (outdegree : ℕ) :
    update (pack t H) (messages.map (pack t)) outdegree = pack (t + 1) (H, outdegree, messages) := by
  simp [update, pack, Multiset.filterMap_map, Function.comp_def, atDepth]
noncomputable def coreDecision (ell t : ℕ) (H : FullHistory t) : Option ℕ := by
  classical
  let m := (t + 1) / 2
  exact if ell ≤ m ∧ t = 2 * m - 1 ∧ Pass ell m m t H then some m else none
noncomputable def shortDecision (ell t : ℕ) (H : FullHistory t) : Option ℕ := by
  classical
  let m := t / 2 + 1
  exact if ell < m ∧ t = 2 * m - 2 ∧ Pass ell m (m - 1) t H then some m else none
noncomputable def optimizedDecision (ell t : ℕ) (H : FullHistory t) : Option ℕ := by
  classical
  exact if t = ell then
    if false ∉ levels t H 0 then some ell else none
  else if ell = 1 then coreDecision ell t H else shortDecision ell t H
noncomputable def protocol (decision : (ell t : ℕ) → FullHistory t → Option ℕ) : Protocol State where
  init := fun _ label => pack 0 label
  update := update
  out := fun s ell => decision ell s.1 s.2
noncomputable def core : Protocol State := protocol coreDecision
noncomputable def optimized : Protocol State := protocol optimizedDecision
def optimizedTime (n ell : ℕ) : ℕ :=
  if n = ell then n else if ell = 1 then 2 * n - 1 else 2 * n - 2
variable {V : Type} [Fintype V]
variable (G : ℕ → V → V → ℕ) (leader : V → Bool)
theorem active_messages {A : Type} (edge : V → V → ℕ) (states : V → A) (x : V) :
    (incoming edge (fun y => Status.active (states y)) x).filterMap Status.message = incoming edge states x := by
  rw [← incoming_map edge states x Status.active, Multiset.filterMap_map]
  simp only [Function.comp_def, Status.message, Multiset.filterMap_some]
theorem trace_step (decision : (ell t : ℕ) → FullHistory t → Option ℕ) (ell t : ℕ)
    (active : ∀ x, (protocol decision).trace ell G leader t x = .active (pack t (history G leader t x)))
    (x : V) :
    (protocol decision).trace ell G leader (t + 1) x =
      match decision ell (t + 1) (history G leader (t + 1) x) with
      | none => .active (pack (t + 1) (history G leader (t + 1) x))
      | some n => .halted (pack (t + 1) (history G leader (t + 1) x)) n := by
  have states : (protocol decision).trace ell G leader t =
      fun x => Status.active (pack t (history G leader t x)) := funext active
  rw [Protocol.trace, states, active_messages]
  rw [← incoming_map (G (t + 1)) (history G leader t) x (pack t)]
  simp only [Protocol.advance, protocol, update_packed, history]
  rfl
theorem simultaneous_from_decisions
    (decision : (ell t : ℕ) → FullHistory t → Option ℕ) (ell stop output : ℕ)
    (positive : 0 < stop)
    (before : ∀ t, 0 < t → t < stop → ∀ x, decision ell t (history G leader t x) = none)
    (atStop : ∀ x, decision ell stop (history G leader stop x) = some output) :
    (∀ t, t < stop → ∀ x, (protocol decision).trace ell G leader t x = .active (pack t (history G leader t x))) ∧
    (∀ x, (protocol decision).trace ell G leader stop x = .halted (pack stop (history G leader stop x)) output) := by
  have active : ∀ t, t < stop → ∀ x,
      (protocol decision).trace ell G leader t x = .active (pack t (history G leader t x)) := by
    intro t
    induction t with
    | zero => intro _ x; rfl
    | succ t ih =>
      intro ht x
      rw [trace_step G leader decision ell t (ih (by omega)), before (t + 1) (by omega) ht x]
  refine ⟨active, ?_⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  intro x
  rw [trace_step G leader decision ell t (active t (by omega)), atStop x]
end Counting.TimingProtocol
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.TimingProtocol
open DirectedCounting PaperHistory
open TimingProtocolLocal
variable {V : Type} [Fintype V]
variable (G : ℕ → V → V → ℕ) (leader : V → Bool)
theorem coreDecision_before (ell t : ℕ) (observer : V) (valid : Admissible ell G leader)
    (before : t < 2 * Fintype.card V - 1) :
    coreDecision ell t (history G leader t observer) = none := by
  classical
  unfold coreDecision
  dsimp only
  split
  · rename_i accepted
    have positive := valid.positive
    have pop := core_pass_sound G leader ell ((t + 1) / 2) t observer valid (by omega) accepted.2.2
    have scheduled := accepted.2.1
    omega
  · rfl
theorem coreDecision_at (ell : ℕ) (observer : V) (valid : Admissible ell G leader) :
    coreDecision ell (2 * Fintype.card V - 1) (history G leader (2 * Fintype.card V - 1) observer) =
      some (Fintype.card V) := by
  classical
  have positive : 0 < Fintype.card V := lt_of_lt_of_le valid.positive valid.leaderCount_le_card
  have candidate : (2 * Fintype.card V - 1 + 1) / 2 = Fintype.card V := by omega
  unfold coreDecision
  dsimp only
  rw [candidate, if_pos ⟨valid.leaderCount_le_card, rfl, true_core_pass G leader ell observer valid⟩]
theorem shortDecision_before (ell t : ℕ) (observer : V) (valid : Admissible ell G leader)
    (leaders : 2 ≤ ell) (before : t < 2 * Fintype.card V - 2) :
    shortDecision ell t (history G leader t observer) = none := by
  classical
  unfold shortDecision
  dsimp only
  split
  · rename_i accepted
    have small : t / 2 + 1 < Fintype.card V := by omega
    have pass := accepted.2.2
    have scheduled := accepted.2.1
    have no := false_short_pass G leader ell (t / 2 + 1) observer valid leaders accepted.1 small
    exact False.elim (no (scheduled ▸ pass))
  · rfl
theorem shortDecision_at (ell : ℕ) (observer : V) (valid : Admissible ell G leader)
    (nonleaders : ell < Fintype.card V) :
    shortDecision ell (2 * Fintype.card V - 2) (history G leader (2 * Fintype.card V - 2) observer) =
      some (Fintype.card V) := by
  classical
  have positive := valid.positive
  have candidate : (2 * Fintype.card V - 2) / 2 + 1 = Fintype.card V := by omega
  unfold shortDecision
  dsimp only
  rw [candidate, if_pos ⟨nonleaders, rfl, true_short_pass G leader ell observer valid nonleaders⟩]
theorem local_all_leaders_iff (ell : ℕ) (observer : V) (valid : Admissible ell G leader) :
    (false ∉ levels ell (history G leader ell observer) 0) ↔ Fintype.card V = ell := by
  classical
  have occurrence : false ∈ levels ell (history G leader ell observer) 0 ↔
      Sees (r := 0) false ell (history G leader (0 + ell) observer) := by
    unfold levels
    rw [dif_pos (Nat.zero_le ell), cast_history G leader ell (0 + (ell - 0)) (by omega) observer]
    change false ∈ occurrences 0 ell (history G leader (0 + ell) observer) ↔ _
    exact mem_occurrences 0 ell _ false
  exact (not_congr occurrence).trans (all_leaders_test_iff G leader ell valid observer)
theorem optimizedTime_positive (ell : ℕ) (valid : Admissible ell G leader) :
    0 < optimizedTime (Fintype.card V) ell := by
  have population := valid.leaderCount_le_card
  have positive := valid.positive
  unfold optimizedTime
  split_ifs <;> omega
theorem optimizedDecision_before (ell t : ℕ) (observer : V) (valid : Admissible ell G leader)
    (before : t < optimizedTime (Fintype.card V) ell) :
    optimizedDecision ell t (history G leader t observer) = none := by
  classical
  have population := valid.leaderCount_le_card
  have positive := valid.positive
  unfold optimizedDecision
  split
  · rename_i equal
    subst t
    rw [if_neg]
    intro absent
    have all := (local_all_leaders_iff G leader ell observer valid).mp absent
    simp only [optimizedTime, if_pos all] at before
    omega
  · split
    · apply coreDecision_before G leader ell t observer valid
      unfold optimizedTime at before
      split_ifs at before <;> omega
    · rename_i notOne
      apply shortDecision_before G leader ell t observer valid (by omega)
      unfold optimizedTime at before
      split_ifs at before <;> omega
theorem optimizedDecision_at (ell : ℕ) (observer : V) (valid : Admissible ell G leader) :
    optimizedDecision ell (optimizedTime (Fintype.card V) ell)
      (history G leader (optimizedTime (Fintype.card V) ell) observer) = some (Fintype.card V) := by
  classical
  have population := valid.leaderCount_le_card
  have positive := valid.positive
  by_cases all : Fintype.card V = ell
  · have stop : optimizedTime (Fintype.card V) ell = ell := by simp [optimizedTime, all]
    rw [stop]
    have absent := (local_all_leaders_iff G leader ell observer valid).mpr all
    simp only [optimizedDecision, if_pos absent]
    exact congrArg some all.symm
  · by_cases one : ell = 1
    · have stop : optimizedTime (Fintype.card V) ell = 2 * Fintype.card V - 1 := by
        unfold optimizedTime
        rw [if_neg all, if_pos one]
      rw [stop]
      have different : 2 * Fintype.card V - 1 ≠ ell := by omega
      simp only [optimizedDecision, if_neg different, if_pos one]
      exact coreDecision_at G leader ell observer valid
    · have stop : optimizedTime (Fintype.card V) ell = 2 * Fintype.card V - 2 := by
        unfold optimizedTime
        rw [if_neg all, if_neg one]
      rw [stop]
      have different : 2 * Fintype.card V - 2 ≠ ell := by omega
      simp only [optimizedDecision, if_neg different, if_neg one]
      exact shortDecision_at G leader ell observer valid (by omega)
theorem core_simultaneous (ell : ℕ) (valid : Admissible ell G leader) :
    (∀ t, t < 2 * Fintype.card V - 1 → ∀ x,
      core.trace ell G leader t x = .active (pack t (history G leader t x))) ∧
    (∀ x, core.trace ell G leader (2 * Fintype.card V - 1) x =
      .halted (pack (2 * Fintype.card V - 1) (history G leader (2 * Fintype.card V - 1) x)) (Fintype.card V)) := by
  have positive : 0 < Fintype.card V := lt_of_lt_of_le valid.positive valid.leaderCount_le_card
  exact simultaneous_from_decisions G leader coreDecision ell (2 * Fintype.card V - 1) (Fintype.card V)
    (by omega) (fun t _ ht x => coreDecision_before G leader ell t x valid ht)
    (fun x => coreDecision_at G leader ell x valid)
theorem optimized_simultaneous (ell : ℕ) (valid : Admissible ell G leader) :
    (∀ t, t < optimizedTime (Fintype.card V) ell → ∀ x,
      optimized.trace ell G leader t x = .active (pack t (history G leader t x))) ∧
    (∀ x, optimized.trace ell G leader (optimizedTime (Fintype.card V) ell) x =
      .halted (pack (optimizedTime (Fintype.card V) ell)
        (history G leader (optimizedTime (Fintype.card V) ell) x)) (Fintype.card V)) :=
  simultaneous_from_decisions G leader optimizedDecision ell (optimizedTime (Fintype.card V) ell) (Fintype.card V)
    (optimizedTime_positive G leader ell valid)
    (fun t _ ht x => optimizedDecision_before G leader ell t x valid ht)
    (fun x => optimizedDecision_at G leader ell x valid)
theorem core_halted_silent_forever (ell : ℕ) (valid : Admissible ell G leader) (d : ℕ) (x : V) :
    core.trace ell G leader (2 * Fintype.card V - 1 + d) x =
      .halted (pack (2 * Fintype.card V - 1) (history G leader (2 * Fintype.card V - 1) x)) (Fintype.card V) ∧
    (core.trace ell G leader (2 * Fintype.card V - 1 + d) x).message = none := by
  have forever := core.halted_forever ell G leader _ x _ _ ((core_simultaneous G leader ell valid).2 x) d
  exact ⟨forever, by rw [forever]; rfl⟩
theorem optimized_halted_silent_forever (ell : ℕ) (valid : Admissible ell G leader) (d : ℕ) (x : V) :
    optimized.trace ell G leader (optimizedTime (Fintype.card V) ell + d) x =
      .halted (pack (optimizedTime (Fintype.card V) ell)
        (history G leader (optimizedTime (Fintype.card V) ell) x)) (Fintype.card V) ∧
    (optimized.trace ell G leader (optimizedTime (Fintype.card V) ell + d) x).message = none := by
  have forever := optimized.halted_forever ell G leader _ x _ _ ((optimized_simultaneous G leader ell valid).2 x) d
  exact ⟨forever, by rw [forever]; rfl⟩
theorem core_solves_counting : core.SolvesCounting := by
  intro V _ ell G leader valid
  obtain ⟨active, halted⟩ := core_simultaneous G leader ell valid
  refine ⟨?_, ⟨2 * Fintype.card V - 1, fun x => ⟨_, halted x⟩⟩⟩
  intro t x s k hk
  by_cases before : t < 2 * Fintype.card V - 1
  · rw [active t before x] at hk
    cases hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt before)
    rw [(core_halted_silent_forever G leader ell valid d x).1] at hk
    cases hk
    rfl
theorem optimized_solves_counting : optimized.SolvesCounting := by
  intro V _ ell G leader valid
  obtain ⟨active, halted⟩ := optimized_simultaneous G leader ell valid
  refine ⟨?_, ⟨optimizedTime (Fintype.card V) ell, fun x => ⟨_, halted x⟩⟩⟩
  intro t x s k hk
  by_cases before : t < optimizedTime (Fintype.card V) ell
  · rw [active t before x] at hk
    cases hk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt before)
    rw [(optimized_halted_silent_forever G leader ell valid d x).1] at hk
    cases hk
    rfl
end Counting.TimingProtocol
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
open Counting.TimingProtocolLocal
open scoped BigOperators
theorem sum_decoded_weights (vista : Vista) (valid : vista.valid = true) (weights : Array Nat) (r : Nat) :
    (∑ H ∈ decodedLevel vista r, decodedWeight vista weights r H) =
      ((levelNodes vista r).map (fun i => weights[i]?.getD 0)).sum := by
  rw [sum_decodedLevel vista valid]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  exact decodedWeight_decode vista valid weights r i hi
theorem sum_decoded_leader_weights (vista : Vista) (valid : vista.valid = true)
    (weights : Array Nat) (r : Nat) :
    (∑ H ∈ (decodedLevel vista r).filter (fun H => input r H = true), decodedWeight vista weights r H) =
      ((levelNodes vista r).map (fun i => if (vista.node i).leader then weights[i]?.getD 0 else 0)).sum := by
  classical
  rw [Finset.sum_filter, sum_decodedLevel vista valid]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have info := (mem_levelNodes vista r i).mp hi
  rw [input_decode vista valid r i info.1 info.2, decodedWeight_decode vista valid weights r i hi]
theorem sum_decoded_red_weights (vista : Vista) (valid : vista.valid = true)
    (weights : Array Nat) (r old : Nat) (present : old ∈ levelNodes vista r) :
    (∑ H ∈ decodedLevel vista (r + 1), red r (decodeNode vista r old) H *
      decodedWeight vista weights (r + 1) H) =
      ((levelNodes vista (r + 1)).map (fun i => countFrom (vista.node i) old * weights[i]?.getD 0)).sum := by
  rw [sum_decodedLevel vista valid]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  have oldInfo := (mem_levelNodes vista r old).mp present
  have info := (mem_levelNodes vista (r + 1) i).mp hi
  rw [red_decode vista valid r old i oldInfo.1 info.1 oldInfo.2 info.2,
    decodedWeight_decode vista valid weights (r + 1) i hi]
theorem sum_decoded_degree_weights (vista : Vista) (valid : vista.valid = true)
    (weights : Array Nat) (r old : Nat) (present : old ∈ levelNodes vista r) :
    (∑ H ∈ decodedLevel vista (r + 1), if parent r H = decodeNode vista r old then
      degree r H * decodedWeight vista weights (r + 1) H else 0) =
      ((children vista old (r + 1)).map (fun i => (vista.node i).degree * weights[i]?.getD 0)).sum := by
  classical
  rw [sum_decodedLevel vista valid, children, list_sum_filter_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  simp only [parent_decode_eq_iff vista valid r old i present hi,
    degree_decode, decodedWeight_decode vista valid weights (r + 1) i hi, beq_iff_eq]
theorem nodeAnchorSolution_of_intrinsic (vista : Vista) (valid : vista.valid = true)
    (leaders r : Nat) (z : Counting.FullHistory (r + 1) → ℚ)
    (solution : AnchorSolution leaders r (decodedLevel vista) z) :
    NodeAnchorSolution vista (r + 1) leaders (fun i => z (decodeNode vista (r + 1) i)) := by
  classical
  constructor
  · intro old present
    have oldPresent : old ∈ levelNodes vista r := by simpa only [Nat.add_sub_cancel] using present
    have oldInfo := (mem_levelNodes vista r old).mp oldPresent
    have equation := solution.1 (decodeNode vista r old)
      ((mem_decodedLevel vista r _).mpr ⟨old, oldInfo.1, oldInfo.2, rfl⟩)
    rw [sum_decodedLevel vista valid, sum_decodedLevel vista valid] at equation
    convert equation using 1
    · apply congrArg List.sum
      apply List.map_congr_left
      intro i hi
      have info := (mem_levelNodes vista (r + 1) i).mp hi
      rw [red_decode vista valid r old i oldInfo.1 info.1 oldInfo.2 info.2]
    · apply congrArg List.sum
      apply List.map_congr_left
      intro i hi
      simp only [parent_decode_eq_iff vista valid r old i oldPresent hi, degree_decode]
  · have equation := solution.2
    rw [Finset.sum_filter, sum_decodedLevel vista valid] at equation
    convert equation using 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    have info := (mem_levelNodes vista (r + 1) i).mp hi
    rw [input_decode vista valid (r + 1) i info.1 info.2]
theorem AuditExtracted.toFullCertificate {vista : Vista} {leaders candidate last r : Nat}
    {weights : Array Nat} {values : Array ℚ} {natural : Array Nat}
    (evidence : AuditExtracted vista leaders candidate last ⟨r + 1, weights⟩ values natural) :
    FullCertificate leaders candidate last r (decodedLevel vista) (decodedWeight vista weights) := by
  classical
  obtain ⟨valid, leadersPositive, _, lastPositive, within, anchorPositive, anchorWithin,
    anchorFlat, maximal, _⟩ := evidence.basic
  refine {
    leader_positive := leadersPositive
    anchor_positive := anchorPositive
    anchor_le_final := anchorWithin
    anchor_candidate_positive := ?_
    anchor_leader_candidate := ?_
    anchor_total := ?_
    parent_visible := ?_
    children_nonempty := ?_
    backward := ?_
    candidate_flow := ?_
    suffix_nonflat := ?_
    suffix_audit := ?_
    initial_leader := ?_
    node_bound := ?_
    anchor_flat := ?_
    anchor_unique := ?_ }
  · intro H hH
    obtain ⟨i, hi, li, rfl⟩ := (mem_decodedLevel vista (r + 1) H).mp hH
    have present := (mem_levelNodes vista (r + 1) i).mpr ⟨hi, li⟩
    rw [decodedWeight_decode vista valid weights (r + 1) i present]
    exact evidence.anchor_positive_weights i present
  · rw [sum_decoded_leader_weights vista valid]
    exact evidence.anchor_leader_weights
  · rw [sum_decoded_weights vista valid]
    exact evidence.anchor_total_weights
  · intro k _ H hH
    exact decoded_parent_visible vista valid k H hH
  · intro k hk H hH
    obtain ⟨i, hi, li, rfl⟩ := (mem_decodedLevel vista k H).mp hH
    have present := (mem_levelNodes vista k i).mpr ⟨hi, li⟩
    have check := List.all_eq_true.mp
      (List.all_eq_true.mp evidence.childrenPresent k (List.mem_range.mpr hk)) i present
    apply Finset.card_pos.mp
    rw [decoded_children_card vista valid k i present]
    have nonempty : children vista i (k + 1) ≠ [] := by intro empty; simp [empty] at check
    exact List.length_pos_iff.mpr nonempty
  · intro k hk H hH
    obtain ⟨i, hi, li, rfl⟩ := (mem_decodedLevel vista k H).mp hH
    have present := (mem_levelNodes vista k i).mpr ⟨hi, li⟩
    rw [sum_decoded_children vista valid weights k i present,
      decodedWeight_decode vista valid weights k i present]
    have equation := propagateWeights_backward vista (r + 1) natural k hk i present
    rw [← evidence.weights] at equation
    exact equation.symm
  · intro k hk H hH
    obtain ⟨i, hi, li, rfl⟩ := (mem_decodedLevel vista k H).mp hH
    have present := (mem_levelNodes vista k i).mpr ⟨hi, li⟩
    rw [sum_decoded_degree_weights vista valid weights k i present,
      sum_decoded_red_weights vista valid weights k i present]
    exact (evidence.all_flow k hk i present).symm
  · intro k hk kl flatAll
    have noFlat := maximal (k + 1) (by dsimp at hk ⊢; omega) (by omega)
    have nonempty := levelNodes_nonempty_of_le vista valid k (by omega)
    have actualFlat : flat vista (k + 1) = true := by
      simp only [flat, Bool.and_eq_true, decide_eq_true_eq, Nat.add_sub_cancel]
      refine ⟨⟨by omega, ?_⟩, ?_⟩
      · cases h : levelNodes vista k with
        | nil => exact False.elim (nonempty h)
        | cons head rest => rfl
      · apply List.all_eq_true.mpr
        intro i hi
        have info := (mem_levelNodes vista k i).mp hi
        have equal := flatAll (decodeNode vista k i)
          ((mem_decodedLevel vista k _).mpr ⟨i, info.1, info.2, rfl⟩)
        rw [decoded_children_card vista valid k i hi] at equal
        exact beq_iff_eq.mpr equal
    rw [actualFlat] at noFlat
    contradiction
  · intro H hH
    obtain ⟨i, hi, li, rfl⟩ := (mem_decodedLevel vista (r + 1) H).mp hH
    have present := (mem_levelNodes vista (r + 1) i).mpr ⟨hi, li⟩
    rw [decoded_descendants_card vista valid (r + 1) last i anchorWithin present,
      decodedWeight_decode vista valid weights (r + 1) i present]
    exact of_decide_eq_true (List.all_eq_true.mp evidence.suffixCheck i present)
  · obtain ⟨i, hi, leader⟩ := List.any_eq_true.mp evidence.leaderSeen
    have info := (mem_levelNodes vista 0 i).mp hi
    refine ⟨decodeNode vista 0 i, (mem_decodedLevel vista 0 _).mpr ⟨i, info.1, info.2, rfl⟩, ?_⟩
    exact (input_decode vista valid 0 i info.1 info.2).trans leader
  · intro k hk
    rw [decodedLevel_eq_levels vista valid, ← levelNodes_length_eq_visible_card vista valid]
    exact of_decide_eq_true (List.all_eq_true.mp evidence.bounded k (List.mem_range.mpr (by omega)))
  · intro H hH
    obtain ⟨i, hi, li, rfl⟩ := (mem_decodedLevel vista r H).mp hH
    have present := (mem_levelNodes vista r i).mpr ⟨hi, li⟩
    rw [decoded_children_card vista valid r i present]
    have checks := anchorFlat
    simp only [flat, Bool.and_eq_true, Nat.add_sub_cancel] at checks
    exact beq_iff_eq.mp (List.all_eq_true.mp checks.2 i present)
  · intro z solution H hH
    obtain ⟨i, hi, li, rfl⟩ := (mem_decodedLevel vista (r + 1) H).mp hH
    have present := (mem_levelNodes vista (r + 1) i).mpr ⟨hi, li⟩
    rw [decodedWeight_decode vista valid weights (r + 1) i present]
    exact evidence.anchor_unique (fun i => z (decodeNode vista (r + 1) i))
      (nodeAnchorSolution_of_intrinsic vista valid leaders r z solution) i present
theorem audit_pass (vista : Vista) (leaders candidate last : Nat) (witness : AuditWitness)
    (accepted : audit? vista leaders candidate last = some witness) :
    Pass leaders candidate last (vista.node vista.bottom).level vista.denotes := by
  obtain ⟨values, natural, evidence⟩ := audit_extract vista leaders candidate last witness accepted
  have valid := evidence.basic.1
  have positive := evidence.basic.2.2.2.2.2.1
  rcases witness with ⟨anchor, weights⟩
  cases anchor with
  | zero => simp only at positive; omega
  | succ r =>
      refine ⟨r, decodedWeight vista weights, ⟨?_⟩⟩
      have certificate := evidence.toFullCertificate
      have visible : decodedLevel vista = levels (vista.node vista.bottom).level vista.denotes := by
        funext k
        exact decodedLevel_eq_levels vista valid k
      rw [visible] at certificate
      exact certificate
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
open Counting.TimingProtocolLocal
open scoped BigOperators
noncomputable def extendCoordinates (vista : Vista) (r : Nat)
    (x : Fin (levelNodes vista r).length → ℚ) (H : Counting.FullHistory r) : ℚ := by
  classical
  exact if found : ∃ j : Fin (levelNodes vista r).length,
      decodeNode vista r (levelNodes vista r)[j.val] = H then x found.choose else 0
theorem extendCoordinates_decode (vista : Vista) (valid : vista.valid = true) (r : Nat)
    (x : Fin (levelNodes vista r).length → ℚ) (j : Fin (levelNodes vista r).length) :
    extendCoordinates vista r x (decodeNode vista r (levelNodes vista r)[j.val]) = x j := by
  classical
  unfold extendCoordinates
  have found : ∃ k : Fin (levelNodes vista r).length,
      decodeNode vista r (levelNodes vista r)[k.val] = decodeNode vista r (levelNodes vista r)[j.val] :=
    ⟨j, rfl⟩
  rw [dif_pos found]
  have equal := level_decoding_injOn vista valid r
    (List.mem_toFinset.mpr (List.getElem_mem found.choose.isLt))
    (List.mem_toFinset.mpr (List.getElem_mem j.isLt)) found.choose_spec
  have same : found.choose = j := (levelNodes_nodup vista r).injective_get equal
  rw [same]
theorem intrinsic_of_nodeAnchorSolution (vista : Vista) (valid : vista.valid = true)
    (leaders r : Nat) (z : Counting.FullHistory (r + 1) → ℚ)
    (solution : NodeAnchorSolution vista (r + 1) leaders (fun i => z (decodeNode vista (r + 1) i))) :
    AnchorSolution leaders r (decodedLevel vista) z := by
  classical
  constructor
  · intro H hH
    obtain ⟨old, oldInside, oldLevel, rfl⟩ := (mem_decodedLevel vista r H).mp hH
    have oldPresent := (mem_levelNodes vista r old).mpr ⟨oldInside, oldLevel⟩
    have equation := solution.1 old (by simpa only [Nat.add_sub_cancel] using oldPresent)
    rw [sum_decodedLevel vista valid, sum_decodedLevel vista valid]
    convert equation using 1
    · apply congrArg List.sum
      apply List.map_congr_left
      intro i hi
      have info := (mem_levelNodes vista (r + 1) i).mp hi
      rw [red_decode vista valid r old i oldInside info.1 oldLevel info.2]
    · apply congrArg List.sum
      apply List.map_congr_left
      intro i hi
      simp only [parent_decode_eq_iff vista valid r old i oldPresent hi, degree_decode]
  · rw [Finset.sum_filter, sum_decodedLevel vista valid]
    convert solution.2 using 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    have info := (mem_levelNodes vista (r + 1) i).mp hi
    rw [input_decode vista valid (r + 1) i info.1 info.2]
theorem intrinsic_of_rows (vista : Vista) (valid : vista.valid = true) (leaders r : Nat)
    (x : Fin (levelNodes vista (r + 1)).length → ℚ)
    (rows : RowsSatisfied (levelNodes vista (r + 1)).length (anchorRows vista (r + 1) leaders) x) :
    AnchorSolution leaders r (decodedLevel vista) (extendCoordinates vista (r + 1) x) := by
  apply intrinsic_of_nodeAnchorSolution vista valid leaders r
  apply (anchorRows_satisfied_iff _ _ _ _).mp
  have equal : (fun j : Fin (levelNodes vista (r + 1)).length =>
      extendCoordinates vista (r + 1) x (decodeNode vista (r + 1) (levelNodes vista (r + 1))[j.val])) = x := by
    funext j
    exact extendCoordinates_decode vista valid (r + 1) x j
  rw [equal]
  exact rows
theorem fullCertificate_solver (vista : Vista) (valid : vista.valid = true) (leaders candidate last r : Nat)
    (c : ∀ k, Counting.FullHistory k → Nat)
    (certificate : FullCertificate leaders candidate last r (decodedLevel vista) c) :
    solveLinear? (levelNodes vista (r + 1)).length (anchorRows vista (r + 1) leaders) =
      some (vectorArray (fun j => (c (r + 1)
        (decodeNode vista (r + 1) (levelNodes vista (r + 1))[j.val]) : ℚ))) := by
  apply solveLinear_complete_of_unique _ _ (anchorRows_sized _ _ _) _
  · exact (anchorRows_satisfied_iff _ _ _ _).mpr
      (nodeAnchorSolution_of_intrinsic vista valid leaders r _ certificate.candidate_anchor_solution)
  · intro y hy
    funext j
    have present := (List.getElem_mem j.isLt : (levelNodes vista (r + 1))[j.val] ∈ levelNodes vista (r + 1))
    have info := (mem_levelNodes vista (r + 1) _).mp present
    have unique := certificate.anchor_unique (extendCoordinates vista (r + 1) y)
      (intrinsic_of_rows vista valid leaders r y hy) (decodeNode vista (r + 1) _)
      ((mem_decodedLevel vista (r + 1) _).mpr ⟨_, info.1, info.2, rfl⟩)
    rwa [extendCoordinates_decode vista valid (r + 1) y j] at unique
def anchorNatural (vista : Vista) (r : Nat) (c : ∀ k, Counting.FullHistory k → Nat) : Array Nat :=
  ((levelNodes vista (r + 1)).map (fun i => c (r + 1) (decodeNode vista (r + 1) i))).toArray
theorem anchorNatural_size (vista : Vista) (r : Nat) (c : ∀ k, Counting.FullHistory k → Nat) :
    (anchorNatural vista r c).size = (levelNodes vista (r + 1)).length := by simp [anchorNatural]
theorem anchorNatural_coordinate (vista : Vista) (r : Nat) (c : ∀ k, Counting.FullHistory k → Nat)
    (j : Fin (levelNodes vista (r + 1)).length) :
    (anchorNatural vista r c)[j.val]?.getD 0 =
      c (r + 1) (decodeNode vista (r + 1) (levelNodes vista (r + 1))[j.val]) := by
  simp [anchorNatural, j.isLt]
theorem anchorNatural_cast (vista : Vista) (r : Nat) (c : ∀ k, Counting.FullHistory k → Nat) :
    vectorArray (fun j : Fin (levelNodes vista (r + 1)).length =>
      (c (r + 1) (decodeNode vista (r + 1) (levelNodes vista (r + 1))[j.val]) : ℚ)) =
      (anchorNatural vista r c).map (fun n : Nat => (n : ℚ)) := by
  simp only [vectorArray, ← List.ofFn_eq_map,
    anchorNatural, List.map_toArray, List.map_map, Function.comp_def]
  apply congrArg List.toArray
  exact List.ofFn_getElem_eq_map _ (fun i => (c (r + 1) (decodeNode vista (r + 1) i) : ℚ))
theorem fullCertificate_natural (vista : Vista) (_valid : vista.valid = true) (leaders candidate last r : Nat)
    (c : ∀ k, Counting.FullHistory k → Nat)
    (certificate : FullCertificate leaders candidate last r (decodedLevel vista) c) :
    positiveNaturals? ((anchorNatural vista r c).map (fun n : Nat => (n : ℚ))) =
      some (anchorNatural vista r c) := by
  apply positiveNaturals_complete
  intro j
  have hj : j.val < (levelNodes vista (r + 1)).length := by
    simpa only [anchorNatural_size] using j.isLt
  have present := (List.getElem_mem hj : (levelNodes vista (r + 1))[j.val] ∈ levelNodes vista (r + 1))
  have info := (mem_levelNodes vista (r + 1) _).mp present
  have positive := certificate.anchor_candidate_positive _
    ((mem_decodedLevel vista (r + 1) _).mpr ⟨_, info.1, info.2, rfl⟩)
  simpa [anchorNatural, hj] using positive
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
open Counting.TimingProtocolLocal
open scoped BigOperators
theorem certificate_backward_nodes (vista : Vista) (valid : vista.valid = true)
    (leaders candidate last r : Nat) (c : ∀ k, Counting.FullHistory k → Nat)
    (certificate : FullCertificate leaders candidate last r (decodedLevel vista) c)
    (k : Nat) (below : k < r + 1) (i : Nat) (present : i ∈ levelNodes vista k) :
    ((children vista i (k + 1)).map (fun j => c (k + 1) (decodeNode vista (k + 1) j))).sum =
      c k (decodeNode vista k i) := by
  classical
  have info := (mem_levelNodes vista k i).mp present
  have backward := certificate.backward k below (decodeNode vista k i)
    ((mem_decodedLevel vista k _).mpr ⟨i, info.1, info.2, rfl⟩)
  rw [sum_filter_decodedLevel vista valid, decoded_children_filter vista valid k i present] at backward
  exact backward
theorem fullCertificate_propagated (vista : Vista) (valid : vista.valid = true)
    (leaders candidate last r : Nat) (c : ∀ k, Counting.FullHistory k → Nat)
    (certificate : FullCertificate leaders candidate last r (decodedLevel vista) c)
    (k : Nat) (within : k ≤ r + 1) (i : Nat) (present : i ∈ levelNodes vista k) :
    (propagateWeights vista (r + 1) (anchorNatural vista r c))[i]?.getD 0 =
      c k (decodeNode vista k i) := by
  have helper : ∀ d k, k + d = r + 1 → ∀ i ∈ levelNodes vista k,
      (propagateWeights vista (r + 1) (anchorNatural vista r c))[i]?.getD 0 =
        c k (decodeNode vista k i) := by
    intro d
    induction d with
    | zero =>
        intro k equation i present
        have equal : k = r + 1 := by omega
        subst k
        obtain ⟨j, equal⟩ := List.mem_iff_get.mp present
        rw [← equal]
        change (propagateWeights vista (r + 1) (anchorNatural vista r c))[(levelNodes vista (r + 1))[j.val]]?.getD 0 = _
        rw [propagateWeights_anchor vista (r + 1) (anchorNatural vista r c) (anchorNatural_size vista r c) j,
          anchorNatural_coordinate]
        rfl
    | succ d ih =>
        intro k equation i present
        rw [propagateWeights_backward vista (r + 1) (anchorNatural vista r c) k (by omega) i present,
          ← certificate_backward_nodes vista valid leaders candidate last r c certificate k (by omega) i present]
        apply congrArg List.sum
        apply List.map_congr_left
        intro child hc
        exact ih (k + 1) (by omega) child (List.mem_filter.mp hc).1
  exact helper (r + 1 - k) k (by omega) i present
theorem fullCertificate_decoded_weights (vista : Vista) (valid : vista.valid = true)
    (leaders candidate last r : Nat) (c : ∀ k, Counting.FullHistory k → Nat)
    (certificate : FullCertificate leaders candidate last r (decodedLevel vista) c)
    (k : Nat) (within : k ≤ r + 1) (H : Counting.FullHistory k) (present : H ∈ decodedLevel vista k) :
    decodedWeight vista (propagateWeights vista (r + 1) (anchorNatural vista r c)) k H = c k H := by
  obtain ⟨i, hi, li, rfl⟩ := (mem_decodedLevel vista k H).mp present
  have stored := (mem_levelNodes vista k i).mpr ⟨hi, li⟩
  rw [decodedWeight_decode vista valid _ k i stored]
  exact fullCertificate_propagated vista valid leaders candidate last r c certificate k within i stored
theorem fullCertificate_flow_weights (vista : Vista) (valid : vista.valid = true)
    (leaders candidate last r : Nat) (c : ∀ k, Counting.FullHistory k → Nat)
    (certificate : FullCertificate leaders candidate last r (decodedLevel vista) c)
    (k : Nat) (below : k < r + 1) (old : Nat) (present : old ∈ levelNodes vista k) :
    ((levelNodes vista (k + 1)).map (fun i => countFrom (vista.node i) old *
      (propagateWeights vista (r + 1) (anchorNatural vista r c))[i]?.getD 0)).sum =
    ((children vista old (k + 1)).map (fun i => (vista.node i).degree *
      (propagateWeights vista (r + 1) (anchorNatural vista r c))[i]?.getD 0)).sum := by
  classical
  rw [← sum_decoded_red_weights vista valid _ k old present,
    ← sum_decoded_degree_weights vista valid _ k old present]
  have info := (mem_levelNodes vista k old).mp present
  have flow := certificate.candidate_flow k below (decodeNode vista k old)
    ((mem_decodedLevel vista k _).mpr ⟨old, info.1, info.2, rfl⟩)
  convert flow.symm using 1 <;>
    apply Finset.sum_congr rfl <;>
    intro H hH <;>
    rw [fullCertificate_decoded_weights vista valid leaders candidate last r c certificate (k + 1) (by omega) H hH]
theorem find_reverse_range_of_maximum (predicate : Nat → Bool) (bound anchor : Nat)
    (within : anchor < bound) (passes : predicate anchor = true)
    (maximal : ∀ k, anchor < k → k < bound → predicate k = false) :
    (List.range bound).reverse.find? predicate = some anchor := by
  induction bound with
  | zero => omega
  | succ bound ih =>
      rw [List.range_succ, List.reverse_append]
      simp only [List.reverse_singleton, List.singleton_append, List.find?_cons]
      by_cases equal : anchor = bound
      · subst anchor
        rw [passes]
      · have below : anchor < bound := by omega
        rw [maximal bound below (Nat.lt_succ_self bound)]
        exact ih below (fun k hk hb => maximal k hk (Nat.lt_succ_of_lt hb))
theorem fullCertificate_anchor_found (vista : Vista) (valid : vista.valid = true)
    (leaders candidate last r : Nat) (c : ∀ k, Counting.FullHistory k → Nat)
    (certificate : FullCertificate leaders candidate last r (decodedLevel vista) c)
    (within : last ≤ (vista.node vista.bottom).level) :
    (List.range (last + 1)).reverse.find? (flat vista) = some (r + 1) := by
  classical
  have anchorWithin := certificate.anchor_le_final
  apply find_reverse_range_of_maximum _ _ _ (by omega)
  · have nonempty := levelNodes_nonempty_of_le vista valid r (by omega)
    simp only [flat, Bool.and_eq_true, Nat.add_sub_cancel, decide_eq_true_eq]
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · cases h : levelNodes vista r with
      | nil => exact False.elim (nonempty h)
      | cons head rest => rfl
    · apply List.all_eq_true.mpr
      intro old present
      have info := (mem_levelNodes vista r old).mp present
      have flat := certificate.anchor_flat (decodeNode vista r old)
        ((mem_decodedLevel vista r _).mpr ⟨old, info.1, info.2, rfl⟩)
      rw [decoded_children_card vista valid r old present] at flat
      exact beq_iff_eq.mpr flat
  · intro k lower upper
    cases hk : flat vista k with
    | false => rfl
    | true =>
        exfalso
        have noFlat := certificate.suffix_nonflat (k - 1) (by omega) (by omega)
        apply noFlat
        intro H hH
        obtain ⟨i, hi, li, rfl⟩ := (mem_decodedLevel vista (k - 1) H).mp hH
        have present := (mem_levelNodes vista (k - 1) i).mpr ⟨hi, li⟩
        rw [decoded_children_card vista valid (k - 1) i present]
        have kk : k - 1 + 1 = k := by omega
        rw [kk]
        simp only [flat, Bool.and_eq_true] at hk
        exact beq_iff_eq.mp (List.all_eq_true.mp hk.2 i present)
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
open Counting.TimingProtocolLocal
open scoped BigOperators
theorem fullCertificate_leaders_le_candidate (vista : Vista) (leaders candidate last r : Nat)
    (c : ∀ k, Counting.FullHistory k → Nat)
    (certificate : FullCertificate leaders candidate last r (decodedLevel vista) c) : leaders ≤ candidate := by
  rw [← certificate.anchor_leader_candidate, ← certificate.anchor_total]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => Nat.zero_le _)
theorem fullCertificate_audit (vista : Vista) (valid : vista.valid = true)
    (leaders candidate last r : Nat) (c : ∀ k, Counting.FullHistory k → Nat)
    (certificate : FullCertificate leaders candidate last r (decodedLevel vista) c)
    (within : last ≤ (vista.node vista.bottom).level) :
    ∃ witness, audit? vista leaders candidate last = some witness := by
  classical
  let natural := anchorNatural vista r c
  let values := natural.map (fun n : Nat => (n : ℚ))
  let weights := propagateWeights vista (r + 1) natural
  have anchorWithin := certificate.anchor_le_final
  have lastPositive : 0 < last := by omega
  have leadersLe := fullCertificate_leaders_le_candidate vista leaders candidate last r c certificate
  refine ⟨⟨r + 1, weights⟩, AuditExtracted.accepted (values := values) (natural := natural) ?_⟩
  refine {
    opening := ?_
    leaderSeen := ?_
    bounded := ?_
    childrenPresent := ?_
    anchorFound := fullCertificate_anchor_found vista valid leaders candidate last r c certificate within
    solved := ?_
    naturalExact := fullCertificate_natural vista valid leaders candidate last r c certificate
    total := ?_
    weights := rfl
    flowCheck := ?_
    suffixCheck := ?_ }
  · simp [valid, Nat.ne_of_gt certificate.leader_positive, Nat.not_lt.mpr leadersLe,
      Nat.ne_of_gt lastPositive, Nat.not_lt.mpr within]
  · obtain ⟨H, hH, leader⟩ := certificate.initial_leader
    obtain ⟨i, hi, li, rfl⟩ := (mem_decodedLevel vista 0 H).mp hH
    apply List.any_eq_true.mpr
    refine ⟨i, (mem_levelNodes vista 0 i).mpr ⟨hi, li⟩, ?_⟩
    exact (input_decode vista valid 0 i hi li).symm.trans leader
  · apply List.all_eq_true.mpr
    intro k hk
    apply decide_eq_true_eq.mpr
    rw [levelNodes_length_eq_visible_card vista valid, ← decodedLevel_eq_levels vista valid]
    exact certificate.node_bound k (by have := List.mem_range.mp hk; omega)
  · apply List.all_eq_true.mpr
    intro k hk
    apply List.all_eq_true.mpr
    intro i hi
    have info := (mem_levelNodes vista k i).mp hi
    have hasChild := certificate.children_nonempty k (List.mem_range.mp hk) (decodeNode vista k i)
      ((mem_decodedLevel vista k _).mpr ⟨i, info.1, info.2, rfl⟩)
    have positive := Finset.card_pos.mpr hasChild
    rw [decoded_children_card vista valid k i hi] at positive
    cases h : children vista i (k + 1) with
    | nil => simp [h] at positive
    | cons head rest => rfl
  · exact (fullCertificate_solver vista valid leaders candidate last r c certificate).trans
      (congrArg some (anchorNatural_cast vista r c))
  · change ((levelNodes vista (r + 1)).map (fun i => c (r + 1) (decodeNode vista (r + 1) i))).sum = candidate
    rw [← sum_decodedLevel vista valid]
    exact certificate.anchor_total
  · apply List.all_eq_true.mpr
    intro k hk
    cases k with
    | zero => simp
    | succ k =>
        have nozero : (k + 1 == 0) = false := by simp
        change (k + 1 == 0 || _) = true
        rw [nozero, Bool.false_or]
        apply List.all_eq_true.mpr
        intro i hi
        apply beq_iff_eq.mpr
        exact fullCertificate_flow_weights vista valid leaders candidate last r c certificate k
          (by have := List.mem_range.mp hk; dsimp at this; omega) i
          (by simpa only [Nat.add_sub_cancel] using hi)
  · apply List.all_eq_true.mpr
    intro i hi
    apply decide_eq_true_eq.mpr
    have info := (mem_levelNodes vista (r + 1) i).mp hi
    have suffix := certificate.suffix_audit (decodeNode vista (r + 1) i)
      ((mem_decodedLevel vista (r + 1) _).mpr ⟨i, info.1, info.2, rfl⟩)
    rw [decoded_descendants_card vista valid (r + 1) last i anchorWithin hi] at suffix
    change _ ≤ (propagateWeights vista (r + 1) (anchorNatural vista r c))[i]?.getD 0
    rw [fullCertificate_propagated vista valid leaders candidate last r c certificate (r + 1) (le_refl _) i hi]
    exact suffix
theorem pass_audit (vista : Vista) (valid : vista.valid = true) (leaders candidate last : Nat)
    (within : last ≤ (vista.node vista.bottom).level)
    (passes : Pass leaders candidate last (vista.node vista.bottom).level vista.denotes) :
    ∃ witness, audit? vista leaders candidate last = some witness := by
  obtain ⟨r, c, ⟨certificate⟩⟩ := passes
  have visible : decodedLevel vista = levels (vista.node vista.bottom).level vista.denotes := by
    funext k
    exact decodedLevel_eq_levels vista valid k
  have localCertificate : FullCertificate leaders candidate last r (decodedLevel vista) c := by
    rw [visible]
    exact certificate
  exact fullCertificate_audit vista valid leaders candidate last r c localCertificate within
theorem audit_isSome_iff_pass (vista : Vista) (valid : vista.valid = true) (leaders candidate last : Nat)
    (within : last ≤ (vista.node vista.bottom).level) :
    (audit? vista leaders candidate last).isSome = true ↔
      Pass leaders candidate last (vista.node vista.bottom).level vista.denotes := by
  constructor
  · intro accepted
    cases result : audit? vista leaders candidate last with
    | none => simp [result] at accepted
    | some witness => exact audit_pass vista leaders candidate last witness result
  · intro passes
    obtain ⟨witness, accepted⟩ := pass_audit vista valid leaders candidate last within passes
    simp [accepted]
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
open Counting.TimingProtocolLocal
theorem candidateAt_one_iff (round m final : Nat) :
    candidateAt 1 round = some (m, final) ↔ 1 < m ∧ round = 2*m-1 ∧ final = m := by
  simp only [candidateAt, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  split_ifs <;> simp_all <;> omega
theorem candidateAt_many_iff (ell round m final : Nat) (many : 2 ≤ ell) :
    candidateAt ell round = some (m, final) ↔ ell < m ∧ round = 2*m-2 ∧ final = m-1 := by
  simp only [candidateAt, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]
  split_ifs <;> simp_all <;> omega
@[simp] theorem candidateAt_early (ell round : Nat) (early : round ≤ ell) :
    candidateAt ell round = none := by simp [candidateAt, early]
@[simp] theorem candidateAt_zero (round : Nat) : candidateAt 0 round = none := by
  simp [candidateAt]
theorem candidateAt_eq_semantic_schedule (ell round : Nat) (positive : 0 < ell) :
    candidateAt ell round =
      if round = ell then none else
      if ell = 1 then
        let m := (round+1)/2
        if ell ≤ m ∧ round = 2*m-1 then some (m, m) else none
      else
        let m := round/2+1
        if ell < m ∧ round = 2*m-2 then some (m, m-1) else none := by
  by_cases equal : round = ell
  · subst round
    simp
  by_cases one : ell = 1
  · subst ell
    simp only [equal, if_false, if_true]
    by_cases schedule : 1 ≤ (round+1)/2 ∧ round = 2*((round+1)/2)-1
    · rw [if_pos schedule]
      apply (candidateAt_one_iff _ _ _).mpr
      exact ⟨by omega, schedule.2, rfl⟩
    · rw [if_neg schedule]
      cases outcome : candidateAt 1 round with
      | none => rfl
      | some pair =>
          have values := (candidateAt_one_iff round pair.1 pair.2).mp outcome
          exfalso
          apply schedule
          omega
  · simp only [equal, one, if_false]
    by_cases schedule : ell < round/2+1 ∧ round = 2*(round/2+1)-2
    · rw [if_pos schedule]
      exact (candidateAt_many_iff ell round _ _ (by omega)).mpr ⟨schedule.1, schedule.2, rfl⟩
    · rw [if_neg schedule]
      cases outcome : candidateAt ell round with
      | none => rfl
      | some pair =>
          have values := (candidateAt_many_iff ell round pair.1 pair.2 (by omega)).mp outcome
          exfalso
          apply schedule
          omega
theorem all_leaders_scan_iff (vista : Vista) (valid : vista.valid = true) :
    (!(levelNodes vista 0).any (fun i => !(vista.node i).leader)) = true ↔
      false ∉ levels (vista.node vista.bottom).level vista.denotes 0 := by
  have seen : false ∈ decodedLevel vista 0 ↔
      ∃ i ∈ levelNodes vista 0, (vista.node i).leader = false := by
    constructor
    · intro visible
      obtain ⟨i, inside, level, equal⟩ := (mem_decodedLevel vista 0 false).mp visible
      refine ⟨i, ?_, equal⟩
      simpa only [levelNodes, List.mem_filter, List.mem_range, beq_iff_eq] using And.intro inside level
    · rintro ⟨i, member, equal⟩
      have fields : i < vista.nodes.size ∧ (vista.node i).level = 0 := by
        simpa only [levelNodes, List.mem_filter, List.mem_range, beq_iff_eq] using member
      exact (mem_decodedLevel vista 0 false).mpr ⟨i, fields.1, fields.2, equal⟩
  rw [← decodedLevel_eq_levels vista valid, seen]
  simp only [Bool.not_eq_true', List.any_eq_false, not_exists, not_and]
def scheduledOutput (ell : Nat) (vista : Vista) : Option Nat :=
  let round := (vista.node vista.bottom).level
  if round == ell && !(levelNodes vista 0).any (fun i => !(vista.node i).leader) then some ell
  else match candidateAt ell round with
    | none => none
    | some (candidate, last) => if (audit? vista ell candidate last).isSome then some candidate else none
theorem scheduledOutput_eq_optimized (ell : Nat) (vista : Vista)
    (positive : 0 < ell) (valid : vista.valid = true)
    (auditCorrect : ∀ (m final : Nat) (_within : final ≤ (vista.node vista.bottom).level),
      (audit? vista ell m final).isSome = true ↔
        Pass ell m final (vista.node vista.bottom).level vista.denotes) :
    scheduledOutput ell vista =
      Counting.TimingProtocol.optimizedDecision ell (vista.node vista.bottom).level vista.denotes := by
  classical
  have initialTest := all_leaders_scan_iff vista valid
  unfold scheduledOutput Counting.TimingProtocol.optimizedDecision
  dsimp only
  rw [candidateAt_eq_semantic_schedule ell _ positive]
  simp only [Bool.and_eq_true, beq_iff_eq, initialTest]
  by_cases equal : (vista.node vista.bottom).level = ell
  · simp only [equal, if_true, true_and]
  · simp only [equal, false_and, if_false]
    by_cases one : ell = 1
    · simp only [if_pos one, Counting.TimingProtocol.coreDecision]
      by_cases schedule : ell ≤ ((vista.node vista.bottom).level+1)/2 ∧
          (vista.node vista.bottom).level = 2*(((vista.node vista.bottom).level+1)/2)-1
      · rw [if_pos schedule]
        apply ite_cond_congr
        apply propext
        exact (auditCorrect _ _ (by omega)).trans
          ⟨fun h => ⟨schedule.1, schedule.2, h⟩, fun h => h.2.2⟩
      · have absent : ¬(ell ≤ ((vista.node vista.bottom).level+1)/2 ∧
            (vista.node vista.bottom).level = 2*(((vista.node vista.bottom).level+1)/2)-1 ∧
            Pass ell (((vista.node vista.bottom).level+1)/2) (((vista.node vista.bottom).level+1)/2)
              (vista.node vista.bottom).level vista.denotes) :=
          fun h => schedule ⟨h.1, h.2.1⟩
        rw [if_neg schedule, if_neg absent]
    · simp only [if_neg one, Counting.TimingProtocol.shortDecision]
      by_cases schedule : ell < (vista.node vista.bottom).level/2+1 ∧
          (vista.node vista.bottom).level = 2*((vista.node vista.bottom).level/2+1)-2
      · rw [if_pos schedule]
        apply ite_cond_congr
        apply propext
        exact (auditCorrect _ _ (by omega)).trans
          ⟨fun h => ⟨schedule.1, schedule.2, h⟩, fun h => h.2.2⟩
      · have absent : ¬(ell < (vista.node vista.bottom).level/2+1 ∧
            (vista.node vista.bottom).level = 2*((vista.node vista.bottom).level/2+1)-2 ∧
            Pass ell ((vista.node vista.bottom).level/2+1) ((vista.node vista.bottom).level/2+1-1)
              (vista.node vista.bottom).level vista.denotes) :=
          fun h => schedule ⟨h.1, h.2.1⟩
        rw [if_neg schedule, if_neg absent]
theorem advance_active_of_update (state : LocalState) (received : List (Vista × Nat))
    (outdegree : Nat) (next : Vista) (active : state.output = none) (positive : 0 < state.leaders)
    (success : updateVista? state.vista received outdegree = some next) :
    advance? state received outdegree =
      some {state with vista := next, output := scheduledOutput state.leaders next} := by
  have nonzero : state.leaders ≠ 0 := Nat.ne_of_gt positive
  simp [advance_unfold, active, nonzero, success, scheduledOutput]
  rfl
theorem advance_active_valid (state : LocalState) (received : List (Vista × Nat))
    (outdegree : Nat) (next : LocalState) (active : state.output = none)
    (success : advance? state received outdegree = some next) : next.vista.valid = true := by
  by_cases zero : state.leaders = 0
  · simp [advance_unfold, active, zero] at success
  · have positive : 0 < state.leaders := Nat.pos_of_ne_zero zero
    cases updated : updateVista? state.vista received outdegree with
    | none => simp [advance_unfold, active, zero, updated] at success
    | some vista =>
        rw [advance_active_of_update state received outdegree vista active positive updated] at success
        have equal := Option.some.inj success
        rw [← equal]
        exact updateVista_valid _ _ _ _ updated
theorem all_leaders_scan_actual_iff {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell : Nat)
    (network : Counting.Admissible ell G leader) (observer : V) (vista : Vista)
    (valid : vista.valid = true) (level : (vista.node vista.bottom).level = ell)
    (history : decodeNode vista ell vista.bottom = Counting.history G leader ell observer) :
    (!(levelNodes vista 0).any (fun i => !(vista.node i).leader)) = true ↔
      Fintype.card V = ell := by
  subst ell
  rw [all_leaders_scan_iff vista valid]
  change (false ∉ levels (vista.node vista.bottom).level
    (decodeNode vista (vista.node vista.bottom).level vista.bottom) 0) ↔ _
  rw [history]
  exact Counting.TimingProtocol.local_all_leaders_iff G leader _ observer network
theorem advance_active_refines (state : LocalState) (received : List (Vista × Nat))
    (outdegree : Nat) (vista : Vista) (active : state.output = none) (positive : 0 < state.leaders)
    (updated : updateVista? state.vista received outdegree = some vista)
    (auditCorrect : ∀ (m final : Nat) (_within : final ≤ (vista.node vista.bottom).level),
      (audit? vista state.leaders m final).isSome = true ↔
        Pass state.leaders m final (vista.node vista.bottom).level vista.denotes) :
    advance? state received outdegree = some {state with
      vista := vista
      output := Counting.TimingProtocol.optimizedDecision state.leaders
        (vista.node vista.bottom).level vista.denotes} := by
  rw [advance_active_of_update state received outdegree vista active positive updated,
    scheduledOutput_eq_optimized state.leaders vista positive
      (updateVista_valid _ _ _ _ updated) auditCorrect]
theorem advance_valid (state : LocalState) (received : List (Vista × Nat))
    (outdegree : Nat) (next : LocalState) (valid : state.vista.valid = true)
    (success : advance? state received outdegree = some next) : next.vista.valid = true := by
  cases output : state.output with
  | none => exact advance_active_valid state received outdegree next output success
  | some value =>
      rw [advance_halted state received outdegree (by simp [output])] at success
      exact Option.some.inj success ▸ valid
theorem advance_active_total (state : LocalState) (received : List (Vista × Nat)) (outdegree : Nat)
    (active : state.output = none) (positive : 0 < state.leaders) (valid : state.vista.valid = true)
    (receivedValid : ∀ message ∈ received, message.1.valid = true ∧ 0 < message.2 ∧
      (message.1.node message.1.bottom).level = (state.vista.node state.vista.bottom).level) :
    ∃ next, advance? state received outdegree = some next ∧ next.vista.valid = true ∧
      next.leaders = state.leaders ∧
      (next.vista.node next.vista.bottom).level = (state.vista.node state.vista.bottom).level + 1 := by
  obtain ⟨vista, updated, vistaValid, level⟩ := updateVista_total state.vista received outdegree valid receivedValid
  exact ⟨_, advance_active_of_update state received outdegree vista active positive updated,
    vistaValid, rfl, level⟩
theorem scheduledOutput_optimized (ell : Nat) (vista : Vista)
    (positive : 0 < ell) (valid : vista.valid = true) :
    scheduledOutput ell vista =
      Counting.TimingProtocol.optimizedDecision ell (vista.node vista.bottom).level vista.denotes :=
  scheduledOutput_eq_optimized ell vista positive valid
    (fun m final within => audit_isSome_iff_pass vista valid ell m final within)
theorem advance_active_optimized (state : LocalState) (received : List (Vista × Nat))
    (outdegree : Nat) (vista : Vista) (active : state.output = none) (positive : 0 < state.leaders)
    (updated : updateVista? state.vista received outdegree = some vista) :
    advance? state received outdegree = some {state with
      vista := vista
      output := Counting.TimingProtocol.optimizedDecision state.leaders
        (vista.node vista.bottom).level vista.denotes} :=
  advance_active_refines state received outdegree vista active positive updated
    (fun m final within => audit_isSome_iff_pass vista (updateVista_valid _ _ _ _ updated)
      state.leaders m final within)
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
open scoped BigOperators
noncomputable def protocolPackets (messages : Multiset LocalState) : List (Vista × Nat) :=
  messages.toList.map (fun state => (state.vista, 1))
theorem protocolPackets_histories (messages : Multiset LocalState) (depth : Nat) :
    receivedHistories depth (protocolPackets messages) =
      messages.map (fun state => decodeNode state.vista depth state.vista.bottom) := by
  have helper : ∀ states : List LocalState,
      ((states.map (fun state => Multiset.replicate 1
        (decodeNode state.vista depth state.vista.bottom))).sum) =
      (states : Multiset LocalState).map (fun state => decodeNode state.vista depth state.vista.bottom) := by
    intro states
    induction states with
    | nil => rfl
    | cons state rest ih =>
        rw [List.map_cons, List.sum_cons, ih]
        simp
  simpa only [receivedHistories, protocolPackets, List.map_map, Function.comp_def,
    Multiset.coe_toList] using helper messages.toList
noncomputable def executableProtocol : Counting.Protocol LocalState where
  init := initialState
  update := fun state messages degree => (advance? state (protocolPackets messages) degree).getD state
  out := fun state _ => state.output
structure StateRep (leaders depth : Nat) (H : Counting.FullHistory depth) (state : LocalState) : Prop where
  leaderCount : state.leaders = leaders
  valid : state.vista.valid = true
  level : (state.vista.node state.vista.bottom).level = depth
  history : decodeNode state.vista depth state.vista.bottom = H
theorem initialState_rep (leaders : Nat) (label : Bool) :
    StateRep leaders 0 label (initialState leaders label) := by
  exact ⟨rfl, initialVista_valid label, by simp [initialState, initialVista, Vista.node], rfl⟩
theorem scheduledOutput_history (leaders : Nat) (positive : 0 < leaders) (vista : Vista)
    (valid : vista.valid = true) (depth : Nat) (H : Counting.FullHistory depth)
    (level : (vista.node vista.bottom).level = depth)
    (history : decodeNode vista depth vista.bottom = H) :
    scheduledOutput leaders vista = Counting.TimingProtocol.optimizedDecision leaders depth H := by
  subst depth
  rw [scheduledOutput_optimized leaders vista positive valid]
  exact congrArg (Counting.TimingProtocol.optimizedDecision leaders _) history
theorem protocolPackets_valid (messages : Multiset LocalState) (leaders depth : Nat)
    (represented : ∀ state ∈ messages, ∃ H, StateRep leaders depth H state) :
    ∀ message ∈ protocolPackets messages,
      message.1.valid = true ∧ 0 < message.2 ∧ (message.1.node message.1.bottom).level = depth := by
  intro message present
  obtain ⟨state, member, rfl⟩ := List.mem_map.mp present
  obtain ⟨H, rep⟩ := represented state (Multiset.mem_toList.mp member)
  exact ⟨rep.valid, by norm_num, rep.level⟩
theorem executable_update_physical {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell depth : Nat) (positive : 0 < ell)
    (states : V → LocalState)
    (represented : ∀ x, StateRep ell depth (Counting.history G leader depth x) (states x))
    (active : ∀ x, (states x).output = none) (receiver : V) :
    ∃ next, advance? (states receiver)
        (protocolPackets (Counting.incoming (G (depth + 1)) states receiver))
        (∑ sender, G (depth + 1) receiver sender) = some next ∧
      StateRep ell (depth + 1) (Counting.history G leader (depth + 1) receiver) next ∧
      next.output = Counting.TimingProtocol.optimizedDecision ell (depth + 1)
        (Counting.history G leader (depth + 1) receiver) := by
  classical
  let messages := Counting.incoming (G (depth + 1)) states receiver
  have allRepresented : ∀ state ∈ messages, ∃ H, StateRep ell depth H state := by
    intro state member
    have existsSender : ∃ sender, state = states sender := by
      unfold messages Counting.incoming at member
      obtain ⟨sender, _, hin⟩ := Multiset.mem_sum.mp member
      exact ⟨sender, (Multiset.mem_replicate.mp hin).2⟩
    obtain ⟨sender, rfl⟩ := existsSender
    exact ⟨_, represented sender⟩
  have packetValid := protocolPackets_valid messages ell depth allRepresented
  obtain ⟨vista, updated, vistaValid, vistaLevel⟩ := updateVista_total (states receiver).vista
    (protocolPackets messages) (∑ sender, G (depth + 1) receiver sender) (represented receiver).valid
    (by intro message hm; obtain ⟨hv, hp, hl⟩ := packetValid message hm
        exact ⟨hv, hp, hl.trans (represented receiver).level.symm⟩)
  have level : (vista.node vista.bottom).level = depth + 1 :=
    vistaLevel.trans (congrArg (fun t => t + 1) (represented receiver).level)
  have vistaHistory : decodeNode vista (depth + 1) vista.bottom =
      Counting.history G leader (depth + 1) receiver := by
    have sound := (updateVista_sound _ _ _ _ updated).2
    have oldLevel := (represented receiver).level
    subst depth
    rw [protocolPackets_histories] at sound
    have mapping : (fun sender => decodeNode (states sender).vista
        ((states receiver).vista.node (states receiver).vista.bottom).level (states sender).vista.bottom) =
        Counting.history G leader ((states receiver).vista.node (states receiver).vista.bottom).level := by
      funext sender
      exact (represented sender).history
    rw [Counting.incoming_map, mapping] at sound
    exact sound.trans (Prod.ext (represented receiver).history (Prod.ext rfl rfl))
  have output := scheduledOutput_history ell positive vista vistaValid (depth + 1)
    (Counting.history G leader (depth + 1) receiver) level vistaHistory
  let next : LocalState := { (states receiver) with
    vista := vista
    output := Counting.TimingProtocol.optimizedDecision ell (depth + 1)
      (Counting.history G leader (depth + 1) receiver) }
  refine ⟨next, ?_, ⟨(represented receiver).leaderCount, vistaValid, level, vistaHistory⟩, rfl⟩
  rw [advance_active_of_update _ _ _ vista (active receiver)
    (by rw [(represented receiver).leaderCount]; exact positive) updated,
    (represented receiver).leaderCount, output]
  simp only [next, (represented receiver).leaderCount]
theorem executable_trace_step {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell depth : Nat) (positive : 0 < ell)
    (states : V → LocalState)
    (represented : ∀ x, StateRep ell depth (Counting.history G leader depth x) (states x))
    (active : ∀ x, (states x).output = none)
    (trace : ∀ x, executableProtocol.trace ell G leader depth x = .active (states x)) (receiver : V) :
    ∃ next, StateRep ell (depth + 1) (Counting.history G leader (depth + 1) receiver) next ∧
      next.output = Counting.TimingProtocol.optimizedDecision ell (depth + 1)
        (Counting.history G leader (depth + 1) receiver) ∧
      executableProtocol.trace ell G leader (depth + 1) receiver =
        match next.output with
        | none => .active next
        | some n => .halted next n := by
  obtain ⟨next, updated, rep, output⟩ := executable_update_physical G leader ell depth positive
    states represented active receiver
  refine ⟨next, rep, output, ?_⟩
  have all : executableProtocol.trace ell G leader depth = fun x => Counting.Status.active (states x) := funext trace
  rw [Counting.Protocol.trace, all, Counting.TimingProtocol.active_messages]
  simp only [Counting.Protocol.advance, executableProtocol, updated, Option.getD_some]
  rfl
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
open Counting.TimingProtocolLocal
open scoped BigOperators
def coreScheduledPlan (ell : Nat) (vista : Vista) : SolverPlan (Option Nat) :=
  let depth := (vista.node vista.bottom).level
  let m := (depth + 1) / 2
  if ell ≤ m ∧ depth = 2 * m - 1 then
    (auditPlan vista ell m m).map (fun result => if result.isSome then some m else none)
  else .done none
def coreScheduledOutput (ell : Nat) (vista : Vista) : Option Nat := (coreScheduledPlan ell vista).eval
theorem coreScheduledOutput_unfold (ell : Nat) (vista : Vista) :
    coreScheduledOutput ell vista =
      let depth := (vista.node vista.bottom).level
      let m := (depth+1)/2
      if ell ≤ m ∧ depth = 2*m-1 then
        if (audit? vista ell m m).isSome then some m else none
      else none := by
  unfold coreScheduledOutput coreScheduledPlan
  dsimp only
  split
  · rw [SolverPlan.eval_map]; rfl
  · rfl
def advanceCorePlan (state : LocalState) (received : List (Vista × Nat)) (degree : Nat) :
    SolverPlan (Option LocalState) :=
  if state.output.isSome then .done (some state)
  else if state.leaders == 0 then .done none
  else match updateVista? state.vista received degree with
    | none => .done none
    | some vista => (coreScheduledPlan state.leaders vista).map
        (fun output => some { state with vista := vista, output := output })
def advanceCore? (state : LocalState) (received : List (Vista × Nat))
    (outdegree : Nat) : Option LocalState := (advanceCorePlan state received outdegree).eval
theorem advanceCore_unfold (state : LocalState) (received : List (Vista × Nat)) (degree : Nat) :
    advanceCore? state received degree =
      if state.output.isSome then some state else do
        if state.leaders == 0 then none else do
          let vista ← updateVista? state.vista received degree
          return { state with vista := vista, output := coreScheduledOutput state.leaders vista } := by
  unfold advanceCore? advanceCorePlan
  split
  · rfl
  · split
    · rfl
    · cases updateVista? state.vista received degree with
      | none => rfl
      | some vista => rw [SolverPlan.eval_map]; rfl
theorem coreScheduledOutput_eq_core (ell : Nat) (vista : Vista)
    (valid : vista.valid = true) :
    coreScheduledOutput ell vista = Counting.TimingProtocol.coreDecision ell
      (vista.node vista.bottom).level vista.denotes := by
  classical
  rw [coreScheduledOutput_unfold]
  unfold Counting.TimingProtocol.coreDecision
  dsimp only
  by_cases schedule : ell ≤ ((vista.node vista.bottom).level + 1) / 2 ∧
      (vista.node vista.bottom).level = 2 * (((vista.node vista.bottom).level + 1) / 2) - 1
  · rw [if_pos schedule]
    apply ite_cond_congr
    apply propext
    exact (audit_isSome_iff_pass vista valid ell _ _ (by omega)).trans
      ⟨fun h => ⟨schedule.1, schedule.2, h⟩, fun h => h.2.2⟩
  · have absent : ¬(ell ≤ ((vista.node vista.bottom).level + 1) / 2 ∧
        (vista.node vista.bottom).level = 2 * (((vista.node vista.bottom).level + 1) / 2) - 1 ∧
        Pass ell (((vista.node vista.bottom).level + 1) / 2)
          (((vista.node vista.bottom).level + 1) / 2) (vista.node vista.bottom).level vista.denotes) :=
        fun h => schedule ⟨h.1, h.2.1⟩
    rw [if_neg schedule, if_neg absent]
theorem coreScheduledOutput_history (ell : Nat) (vista : Vista)
    (valid : vista.valid = true) (depth : Nat) (H : Counting.FullHistory depth)
    (level : (vista.node vista.bottom).level = depth)
    (history : decodeNode vista depth vista.bottom = H) :
    coreScheduledOutput ell vista = Counting.TimingProtocol.coreDecision ell depth H := by
  subst depth
  rw [coreScheduledOutput_eq_core ell vista valid]
  exact congrArg (Counting.TimingProtocol.coreDecision ell _) history
theorem advanceCore_halted (state : LocalState) (received : List (Vista × Nat))
    (degree : Nat) (halted : state.output.isSome = true) :
    advanceCore? state received degree = some state := by
  simp [advanceCore_unfold, halted]
theorem advanceCore_active_of_update (state : LocalState) (received : List (Vista × Nat))
    (degree : Nat) (vista : Vista) (active : state.output = none) (positive : 0 < state.leaders)
    (updated : updateVista? state.vista received degree = some vista) :
    advanceCore? state received degree = some { state with
      vista := vista
      output := coreScheduledOutput state.leaders vista } := by
  simp [advanceCore_unfold, active, Nat.ne_of_gt positive, updated]
theorem advance_active_update (state : LocalState) (received : List (Vista × Nat))
    (degree : Nat) (next : LocalState) (active : state.output = none)
    (success : advance? state received degree = some next) :
    updateVista? state.vista received degree = some next.vista := by
  by_cases zero : state.leaders = 0
  · simp [advance_unfold, active, zero] at success
  · cases updated : updateVista? state.vista received degree with
    | none => simp [advance_unfold, active, zero, updated] at success
    | some vista =>
      rw [advance_active_of_update state received degree vista active (Nat.pos_of_ne_zero zero) updated] at success
      have equal := Option.some.inj success
      exact congrArg (fun state : LocalState => some state.vista) equal
noncomputable def executableCoreProtocol : Counting.Protocol LocalState where
  init := initialState
  update := fun state messages degree => (advanceCore? state (protocolPackets messages) degree).getD state
  out := fun state _ => state.output
theorem core_update_physical {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell depth : Nat) (positive : 0 < ell)
    (states : V → LocalState)
    (represented : ∀ x, StateRep ell depth (Counting.history G leader depth x) (states x))
    (active : ∀ x, (states x).output = none) (receiver : V) :
    ∃ next, advanceCore? (states receiver)
        (protocolPackets (Counting.incoming (G (depth + 1)) states receiver))
        (∑ sender, G (depth + 1) receiver sender) = some next ∧
      StateRep ell (depth + 1) (Counting.history G leader (depth + 1) receiver) next ∧
      next.output = Counting.TimingProtocol.coreDecision ell (depth + 1)
        (Counting.history G leader (depth + 1) receiver) := by
  obtain ⟨optimized, success, rep, _⟩ := executable_update_physical G leader ell depth positive
    states represented active receiver
  have updated := advance_active_update _ _ _ _ (active receiver) success
  have output := coreScheduledOutput_history ell optimized.vista rep.valid (depth + 1)
    (Counting.history G leader (depth + 1) receiver) rep.level rep.history
  let next : LocalState := { states receiver with
    vista := optimized.vista
    output := Counting.TimingProtocol.coreDecision ell (depth + 1)
      (Counting.history G leader (depth + 1) receiver) }
  refine ⟨next, ?_, ⟨(represented receiver).leaderCount, rep.valid, rep.level, rep.history⟩, rfl⟩
  rw [advanceCore_active_of_update _ _ _ _ (active receiver)
    (by rw [(represented receiver).leaderCount]; exact positive) updated,
    (represented receiver).leaderCount, output]
  simp only [next, (represented receiver).leaderCount]
theorem core_trace_step {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell depth : Nat) (positive : 0 < ell)
    (states : V → LocalState)
    (represented : ∀ x, StateRep ell depth (Counting.history G leader depth x) (states x))
    (active : ∀ x, (states x).output = none)
    (trace : ∀ x, executableCoreProtocol.trace ell G leader depth x = .active (states x)) (receiver : V) :
    ∃ next, StateRep ell (depth + 1) (Counting.history G leader (depth + 1) receiver) next ∧
      next.output = Counting.TimingProtocol.coreDecision ell (depth + 1)
        (Counting.history G leader (depth + 1) receiver) ∧
      executableCoreProtocol.trace ell G leader (depth + 1) receiver =
        match next.output with
        | none => .active next
        | some n => .halted next n := by
  obtain ⟨next, updated, rep, output⟩ := core_update_physical G leader ell depth positive
    states represented active receiver
  refine ⟨next, rep, output, ?_⟩
  have all : executableCoreProtocol.trace ell G leader depth = fun x => Counting.Status.active (states x) := funext trace
  rw [Counting.Protocol.trace, all, Counting.TimingProtocol.active_messages]
  simp only [Counting.Protocol.advance, executableCoreProtocol, updated, Option.getD_some]
  rfl
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.ProtocolAdvance
def stateCodec : Encoding.Codec Executable.LocalState :=
  Encoding.transport (Encoding.product (Encoding.framed (Encoding.optional Encoding.natural))
    (Encoding.product Encoding.natural (Encoding.framed Encoding.vista)))
      (fun state=>(state.output,state.leaders,state.vista))
      (fun fields=>⟨fields.2.1,fields.2.2,fields.1⟩) (by intro state;rfl)
def messagesCodec : Encoding.Codec (List (Executable.Vista×Nat)) :=
  Encoding.list (Encoding.product Encoding.vista Encoding.natural)
def inputCodec : Encoding.Codec (Executable.LocalState×List (Executable.Vista×Nat)×Nat) :=
  Encoding.product stateCodec (Encoding.product (Encoding.framed messagesCodec) Encoding.natural)
def answerCodec : Encoding.Codec (Option Executable.LocalState) := Encoding.optional stateCodec
def stateWord (state : Executable.LocalState) : List Bool := stateCodec.encode state
def inputWord (state : Executable.LocalState) (messages : List (Executable.Vista×Nat)) (degree : Nat) : List Bool :=
  inputCodec.encode (state,messages,degree)
def outputWord (state : Option Executable.LocalState) : List Bool := answerCodec.encode state
theorem inputWord_fields (state : Executable.LocalState) (messages : List (Executable.Vista×Nat)) (degree : Nat) :
    inputWord state messages degree=
      Encoding.frame ((Encoding.optional Encoding.natural).encode state.output)++
      Encoding.natural.encode state.leaders++Encoding.frame (Encoding.vista.encode state.vista)++
      Encoding.frame (messagesCodec.encode messages)++Encoding.natural.encode degree := by
  simp [inputWord,inputCodec,stateCodec,Encoding.transport,Encoding.product,Encoding.framed,List.append_assoc]
theorem stateWord_fields (state : Executable.LocalState) :
    stateWord state=Encoding.frame ((Encoding.optional Encoding.natural).encode state.output)++
      Encoding.natural.encode state.leaders++Encoding.frame (Encoding.vista.encode state.vista) := by
  simp [stateWord,stateCodec,Encoding.transport,Encoding.product,Encoding.framed,List.append_assoc]
theorem inputWord_roundtrip (state : Executable.LocalState) (messages : List (Executable.Vista×Nat)) (degree : Nat) :
    inputCodec.decodeExact (inputWord state messages degree)=some (state,messages,degree) := by
  exact (inputCodec.decodeExact_iff _ _).mpr rfl
theorem outputWord_roundtrip (state : Option Executable.LocalState) :
    answerCodec.decodeExact (outputWord state)=some state := by
  exact (answerCodec.decodeExact_iff _ _).mpr rfl
end Counting.StackMachine.ProtocolAdvance
end
section
namespace Counting.StackMachine.DagUpdate.Receive
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def readTail : Routine 94 :=
  sequence (ofProgram (unframeProgram 93 70 2 0))
    (sequence (frameRoutine 93 2 3 0)
      (ofProgram (unframeProgram 93 70 17 0)))
def tailResult (store : Store 94) (bottom count : Nat) (suffix : List Bool) : Store 94 :=
  Function.update (Function.update (Function.update store 70 suffix)
    3 (Encoding.natural.encode bottom)) 17 count.bits
theorem readTail_executes (store : Store 94) (bottom count : Nat) (suffix : List Bool)
    (source : store 70=Encoding.natural.encode bottom++Encoding.natural.encode count++suffix)
    (empty : ∀ r : Fin 96,r∈([0,2,3,17]:List (Fin 96)) → store r=[]) :
    Executes readTail store (10*bottom.bits.length+5*count.bits.length+10)
      (tailResult store bottom count suffix) := by
  let rest := Encoding.natural.encode count++suffix
  have first := unframe_canonical_executes 93 (70:Fin 96) 2 0
    (by decide) (by decide) (by decide) store bottom.bits rest
    (by simpa only [Encoding.natural,List.append_assoc,rest] using source)
    (empty 0 (by simp))
  rw [empty 2 (by simp),List.append_nil] at first
  let parsed := Function.update (Function.update store 70 rest) 2 bottom.bits
  have frame := frame_executes 93 (2:Fin 96) 3 0 (by decide) (by decide) (by decide)
    parsed (by simp [parsed,empty])
  have parsedAt : parsed 2=bottom.bits := by simp [parsed]
  rw [parsedAt] at frame
  let framed := Function.update (Function.update store 70 rest) 3 (Encoding.natural.encode bottom)
  have frameStore : frameResult 93 2 3 0 parsed=framed := by
    funext r
    by_cases r0 : r=0 <;> by_cases r2 : r=2 <;> by_cases r3 : r=3 <;>
      simp [frameResult,parsed,framed,r0,r2,r3,empty,Encoding.natural]
  rw [frameStore] at frame
  have last := unframe_canonical_executes 93 (70:Fin 96) 17 0
    (by decide) (by decide) (by decide) framed count.bits suffix
    (by simp [framed,rest,Encoding.natural]) (by simp [framed,empty])
  have targetEmpty : framed 17=[] := by simp [framed,empty]
  rw [targetEmpty,List.append_nil] at last
  have final : Function.update (Function.update framed 70 suffix) 17 count.bits=
      tailResult store bottom count suffix := by
    funext r
    by_cases r70 : r=70 <;> by_cases r3 : r=3 <;> by_cases r17 : r=17 <;>
      simp [framed,tailResult,r70,r3,r17]
  rw [final] at last
  convert first.sequence (frame.sequence last) using 1 <;> first | rfl | omega
def bottomRoles : ReferenceWorkspace 82 :=
  ⟨![1,3,4,5,6,7,8,9,10,11,12,13,14,15],by decide⟩
def readBottom : Routine 94 := referenceLookup 82 bottomRoles
theorem readBottom_executes (store : Store 94) (mapping : Array Nat) (bottom : Nat)
    (mapAt : store 1=(Encoding.array Encoding.natural).encode mapping)
    (query : store 3=Encoding.natural.encode bottom)
    (empty : ∀ r : Fin 96,4 ≤ r.val → r.val ≤ 15 → store r=[]) :
    ∃ time ≤ 200*((store 1).length+(store 3).length+1)^3,
      Executes readBottom store time
        (Function.update store 4 (mapping[bottom]?.getD 0).bits) := by
  obtain ⟨time,bound,ran⟩ := referenceLookup_executes 82 bottomRoles store mapping.toList bottom
    mapAt query (by
      intro r n0 n1 n2
      fin_cases r <;> simp_all [bottomRoles])
  have targetEmpty : store (bottomRoles 2)=[] := empty 4 (by decide) (by decide)
  rw [targetEmpty,List.append_nil] at ran
  exact ⟨time,bound,by simpa [readBottom,bottomRoles] using ran⟩
end Counting.StackMachine.DagUpdate.Receive
end
section
namespace Counting.StackMachine.DagUpdate
open Routine
set_option backward.isDefEq.respectTransparency false
variable {extra : Nat}
def AddWorkspace.accumulator (w : AddWorkspace extra) : Fin 4 ↪ Fin (extra+20) :=
  (⟨![7,12,13,14],by decide⟩ : Fin 4 ↪ Fin 20).trans w
def mergeCurrent (extra : Nat) (w : AddWorkspace extra) : Routine (extra+18) :=
  sequence (ofProgram (ListPrograms.copyProgram (extra+17) (w 2) (w 12) (w 10)))
    (RealizabilityCheck.accumulateAt w.accumulator)
theorem mergeCurrent_executes (extra : Nat) (w : AddWorkspace extra) (store : Store (extra+18))
    (empty : ∀ i∈([10,12,13,14]:List (Fin 20)),store (w i)=[]) :
    ∃ time ≤ 16*((store (w 7)).length+(store (w 2)).length)+23,
      Executes (mergeCurrent extra w) store time
        (Function.update store (w 7)
          (Encoding.value (store (w 7))+Encoding.value (store (w 2))).bits) := by
  have copy:=copy_executes (extra+17) (w 2) (w 12) (w 10)
    (by simp [w.injective.eq_iff]) (by simp [w.injective.eq_iff]) (by simp [w.injective.eq_iff])
    store (empty 10 (by simp))
  rw [empty 12 (by simp),List.append_nil] at copy
  let copied:=Function.update store (w 12) (store (w 2))
  obtain ⟨time,bound,adding⟩:=RealizabilityCheck.accumulateAt_executes w.accumulator copied
    (by simp [AddWorkspace.accumulator,copied,w.injective.eq_iff,empty])
    (by simp [AddWorkspace.accumulator,copied,w.injective.eq_iff,empty])
  have firstAt : copied (w.accumulator 0)=store (w 7) := by simp [AddWorkspace.accumulator,copied,w.injective.eq_iff]
  have secondAt : copied (w.accumulator 1)=store (w 2) := by simp [AddWorkspace.accumulator,copied]
  rw [firstAt,secondAt] at bound adding
  have final : Function.update (Function.update copied (w.accumulator 0)
      (Encoding.value (store (w 7))+Encoding.value (store (w 2))).bits) (w.accumulator 1) []=
      Function.update store (w 7) (Encoding.value (store (w 7))+Encoding.value (store (w 2))).bits := by
    funext r
    by_cases a : r=w 12
    · subst r;simp [AddWorkspace.accumulator,w.injective.eq_iff,empty]
    · simp [AddWorkspace.accumulator,copied,Function.update_apply,a]
  rw [final] at adding
  exact ⟨_,by omega,copy.sequence adding⟩
def finishPending (extra : Nat) (w : AddWorkspace extra) : Routine (extra+18) :=
  sequence (discardBit (w 4)) (pushBit (w 4) false)
theorem finishPending_executes (extra : Nat) (w : AddWorkspace extra) (store : Store (extra+18))
    (pending : Bool) (tail : List Bool) (flag : store (w 4)=pending::tail) :
    Executes (finishPending extra w) store 3 (Function.update store (w 4) (false::tail)) := by
  have popping:=discardBit_executes (w 4) store
  rw [flag,List.tail_cons] at popping
  have pushing:=pushBit_executes (w 4) false (Function.update store (w 4) tail)
  simp only [Function.update_self,Function.update_idem] at pushing
  exact popping.sequence pushing
end Counting.StackMachine.DagUpdate
end
section
namespace Counting.StackMachine.DagUpdate
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def edgeCodec : Encoding.Codec (Nat×Nat) := Encoding.product Encoding.natural Encoding.natural
variable {extra : Nat}
def emittedResult (w : AddWorkspace extra) (store : Store (extra+18))
    (edges : List (Nat×Nat)) (pending : Bool) (tail : List Bool) : Store (extra+18) :=
  Function.update (Function.update (Function.update (Function.update (Function.update store
    (w 6) []) (w 7) []) (w 3) ((Encoding.sequence edgeCodec edges).reverse++store (w 3)))
    (w 5) (List.replicate edges.length true++store (w 5))) (w 4) (pending::tail)
theorem emitCurrent_result (extra : Nat) (w : AddWorkspace extra) (store : Store (extra+18))
    (i c : Nat) (pending : Bool) (tail : List Bool)
    (index : store (w 6)=i.bits) (count : store (w 7)=c.bits)
    (flag : store (w 4)=pending::tail) (buffer : store (w 15)=[]) (scratch : store (w 16)=[]) :
    Executes (emitCurrent extra w) store (9*(i.bits.length+c.bits.length)+19)
      (emittedResult w store [(i,c)] pending tail) := by
  have run:=emitCurrent_executes extra w store buffer scratch
  rw [index,count] at run
  convert run using 1
  funext r
  by_cases a : r=w 4
  · subst r;simp [emittedResult,w.injective.eq_iff,flag]
  · simp [emittedResult,edgeCodec,Encoding.sequence,Encoding.product,Encoding.natural,a]
def insertCurrent (extra : Nat) (w : AddWorkspace extra) : Routine (extra+18) :=
  sequence (emitNew extra w) (sequence (emitCurrent extra w) (finishPending extra w))
theorem insertCurrent_executes (extra : Nat) (w : AddWorkspace extra) (store : Store (extra+18))
    (index count i c : Nat) (pending : Bool) (tail : List Bool)
    (query : store (w 1)=index.bits) (increment : store (w 2)=count.bits)
    (currentIndex : store (w 6)=i.bits) (currentCount : store (w 7)=c.bits)
    (flag : store (w 4)=pending::tail)
    (empty : ∀ j∈([8,9,10,15,16]:List (Fin 20)),store (w j)=[]) :
    Executes (insertCurrent extra w) store
      (14*(index.bits.length+count.bits.length)+9*(i.bits.length+c.bits.length)+49)
      (emittedResult w store [(index,count),(i,c)] false tail) := by
  have inserting:=emitNew_executes extra w store empty
  rw [query,increment] at inserting
  let inserted:=Function.update (Function.update store (w 3)
    ((edgeCodec.encode (index,count)).reverse++store (w 3))) (w 5) (true::store (w 5))
  change Executes (emitNew extra w) store (14*(index.bits.length+count.bits.length)+25) inserted at inserting
  have emitting:=emitCurrent_executes extra w inserted
    (by simp [inserted,w.injective.eq_iff,empty]) (by simp [inserted,w.injective.eq_iff,empty])
  have iAt : inserted (w 6)=i.bits := by simp [inserted,w.injective.eq_iff,currentIndex]
  have cAt : inserted (w 7)=c.bits := by simp [inserted,w.injective.eq_iff,currentCount]
  rw [iAt,cAt] at emitting
  let emitted:=Function.update (Function.update (Function.update (Function.update inserted
    (w 6) []) (w 7) []) (w 3) ((edgeCodec.encode (i,c)).reverse++inserted (w 3)))
    (w 5) (true::inserted (w 5))
  have finishing:=finishPending_executes extra w emitted pending tail
    (by simp [emitted,inserted,w.injective.eq_iff,flag])
  have final : Function.update emitted (w 4) (false::tail)=
      emittedResult w store [(index,count),(i,c)] false tail := by
    funext r
    by_cases a : r=w 3
    · subst r;simp [emittedResult,emitted,inserted,Encoding.sequence,List.reverse_append,List.append_assoc,w.injective.eq_iff]
    · by_cases b : r=w 5
      · subst r;simp [emittedResult,emitted,inserted,w.injective.eq_iff]
      · simp [emittedResult,emitted,inserted,Function.update_apply,a,b]
  rw [final] at finishing
  simpa only [insertCurrent,show 14*(index.bits.length+count.bits.length)+25+1+
    (9*(i.bits.length+c.bits.length)+19+1+3)=
      14*(index.bits.length+count.bits.length)+9*(i.bits.length+c.bits.length)+49 by omega]
    using inserting.sequence (emitting.sequence finishing)
def mergeAndEmit (extra : Nat) (w : AddWorkspace extra) : Routine (extra+18) :=
  sequence (mergeCurrent extra w) (sequence (emitCurrent extra w) (finishPending extra w))
theorem mergeAndEmit_executes (extra : Nat) (w : AddWorkspace extra) (store : Store (extra+18))
    (count i c : Nat) (pending : Bool) (tail : List Bool)
    (increment : store (w 2)=count.bits) (currentIndex : store (w 6)=i.bits)
    (currentCount : store (w 7)=c.bits) (flag : store (w 4)=pending::tail)
    (empty : ∀ j∈([10,12,13,14,15,16]:List (Fin 20)),store (w j)=[]) :
    ∃ time ≤ 25*(count.bits.length+i.bits.length+c.bits.length)+56,
      Executes (mergeAndEmit extra w) store time (emittedResult w store [(i,c+count)] false tail) := by
  have coreEmpty (j : Fin 20) (member : j∈([10,12,13,14]:List (Fin 20))) : store (w j)=[] := by
    apply empty
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member ⊢
    tauto
  obtain ⟨time,bound,merging⟩:=mergeCurrent_executes extra w store coreEmpty
  rw [increment,currentCount,Encoding.value_bits,Encoding.value_bits] at merging
  rw [increment,currentCount] at bound
  let merged:=Function.update store (w 7) (c+count).bits
  have emitting:=emitCurrent_executes extra w merged
    (by simp [merged,w.injective.eq_iff,empty]) (by simp [merged,w.injective.eq_iff,empty])
  have iAt : merged (w 6)=i.bits := by simp [merged,w.injective.eq_iff,currentIndex]
  have cAt : merged (w 7)=(c+count).bits := by simp [merged]
  rw [iAt,cAt] at emitting
  let emitted:=Function.update (Function.update (Function.update (Function.update merged
    (w 6) []) (w 7) []) (w 3) ((edgeCodec.encode (i,c+count)).reverse++merged (w 3)))
    (w 5) (true::merged (w 5))
  have finishing:=finishPending_executes extra w emitted pending tail
    (by simp [emitted,merged,w.injective.eq_iff,flag])
  have final : Function.update emitted (w 4) (false::tail)=emittedResult w store [(i,c+count)] false tail := by
    funext r
    by_cases a : r=w 3
    · subst r;simp [emittedResult,emitted,merged,Encoding.sequence,w.injective.eq_iff]
    · by_cases b : r=w 5
      · subst r;simp [emittedResult,emitted,merged,w.injective.eq_iff]
      · by_cases d : r=w 7 <;> simp [emittedResult,emitted,merged,Function.update_apply,a,b,d]
  rw [final] at finishing
  have sumBound:=RealizabilityCheck.sum_bits_length c.bits count.bits
  simp only [Encoding.value_bits] at sumBound
  exact ⟨_,by omega,merging.sequence (emitting.sequence finishing)⟩
end Counting.StackMachine.DagUpdate
end
section
namespace Counting.StackMachine.DagUpdate
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {extra : Nat}
def AddWorkspace.comparison (w : AddWorkspace extra) : Fin 6 ↪ Fin (extra+20) :=
  (⟨![1,6,11,8,9,10],by decide⟩ : Fin 6 ↪ Fin 20).trans w
def compareCurrent (extra : Nat) (w : AddWorkspace extra) : Routine (extra+18) :=
  sequence (Binary.preservingComparison (extra+14) w.comparison)
    (branchRoutine (w 11) (insertCurrent extra w) (emitCurrent extra w))
def processActive (extra : Nat) (w : AddWorkspace extra) : Routine (extra+18) :=
  sequence (Compare.preservingEquality (extra+14) w.comparison)
    (branchRoutine (w 11) (mergeAndEmit extra w) (compareCurrent extra w))
def processCurrent (extra : Nat) (w : AddWorkspace extra) : Routine (extra+18) :=
  branchRead (w 4) (processActive extra w) (emitCurrent extra w)
def actionScratch : List (Fin 20) := [8,9,10,11,12,13,14,15,16]
theorem bits_eq_iff (a b : Nat) : a.bits=b.bits ↔ a=b := by
  constructor
  · intro same
    have value:=congrArg Encoding.value same
    simpa only [Encoding.value_bits] using value
  · intro same;rw [same]
theorem compare_bits_natural (a b : Nat) : Binary.compareBits true a.bits b.bits=decide (a ≤ b) := by
  apply Bool.eq_iff_iff.mpr
  rw [Binary.compareBits_le,Encoding.value_bits,Encoding.value_bits,decide_eq_true_eq]
theorem compareCurrent_executes (extra : Nat) (w : AddWorkspace extra) (store : Store (extra+18))
    (index count i c : Nat) (tail : List Bool)
    (query : store (w 1)=index.bits) (increment : store (w 2)=count.bits)
    (currentIndex : store (w 6)=i.bits) (currentCount : store (w 7)=c.bits)
    (flag : store (w 4)=true::tail) (different : index≠i)
    (empty : ∀ j∈actionScratch,store (w j)=[]) :
    ∃ time ≤ 50*(index.bits.length+count.bits.length+i.bits.length+c.bits.length)+100,
      Executes (compareCurrent extra w) store time
        (emittedResult w store (if index < i then [(index,count),(i,c)] else [(i,c)])
          (decide (¬index < i)) tail) := by
  have comparing:=Binary.preservingComparison_executes (extra+14) w.comparison store
    (by simpa [AddWorkspace.comparison] using empty 8 (by simp [actionScratch]))
    (by simpa [AddWorkspace.comparison] using empty 9 (by simp [actionScratch]))
    (by simpa [AddWorkspace.comparison] using empty 10 (by simp [actionScratch]))
  have queryAt : store (w.comparison 0)=index.bits := query
  have indexAt : store (w.comparison 1)=i.bits := currentIndex
  have outputAt : store (w.comparison 2)=[] := empty 11 (by simp [actionScratch])
  rw [queryAt,indexAt,outputAt,compare_bits_natural] at comparing
  have restore (bit : Bool) : Function.update (Function.update store (w 11) [bit]) (w 11) []=store := by
    rw [Function.update_idem,←empty 11 (by simp [actionScratch]),Function.update_eq_self]
  have comparisonBound:=Binary.preservingCompareCost_le index.bits i.bits
  by_cases smaller : index < i
  · have le : index ≤ i := by omega
    simp only [le,decide_true] at comparing
    have inserting:=insertCurrent_executes extra w store index count i c true tail
      query increment currentIndex currentCount flag (by
        intro j member
        apply empty
        simp only [List.mem_cons,List.not_mem_nil,or_false] at member
        simp only [actionScratch,List.mem_cons,List.not_mem_nil,or_false]
        tauto)
    have branch:=branch_executes_true (w 11) (insertCurrent extra w) (emitCurrent extra w)
      (Function.update store (w 11) [true]) _ [] _ (by simp) (by rw [restore];exact inserting)
    have combined:=comparing.sequence branch
    refine ⟨Binary.preservingCompareCost index.bits i.bits+1+
      (1+(14*(index.bits.length+count.bits.length)+9*(i.bits.length+c.bits.length)+49)),by omega,?_⟩
    simpa only [compareCurrent,smaller,if_true,not_true_eq_false,decide_false] using combined
  · have gt : ¬index ≤ i := by omega
    simp only [gt,decide_false] at comparing
    have emitting:=emitCurrent_result extra w store i c true tail currentIndex currentCount flag
      (empty 15 (by simp [actionScratch])) (empty 16 (by simp [actionScratch]))
    have branch:=branch_executes_false (w 11) (insertCurrent extra w) (emitCurrent extra w)
      (Function.update store (w 11) [false]) _ [] _ (by simp) (by rw [restore];exact emitting)
    have combined:=comparing.sequence branch
    refine ⟨Binary.preservingCompareCost index.bits i.bits+1+(1+(9*(i.bits.length+c.bits.length)+19)),by omega,?_⟩
    simpa only [compareCurrent,smaller,if_false,not_false_eq_true,decide_true] using combined
theorem processActive_executes (extra : Nat) (w : AddWorkspace extra) (store : Store (extra+18))
    (index count i c : Nat) (tail : List Bool)
    (query : store (w 1)=index.bits) (increment : store (w 2)=count.bits)
    (currentIndex : store (w 6)=i.bits) (currentCount : store (w 7)=c.bits)
    (flag : store (w 4)=true::tail) (empty : ∀ j∈actionScratch,store (w j)=[]) :
    ∃ time ≤ 100*(index.bits.length+count.bits.length+i.bits.length+c.bits.length)+150,
      Executes (processActive extra w) store time
        (emittedResult w store (Counting.DagUpdate.addCountStep index count true (i,c)).1
          (Counting.DagUpdate.addCountStep index count true (i,c)).2 tail) := by
  have comparing:=Compare.preservingEquality_executes (extra+14) w.comparison store
    (by simpa [AddWorkspace.comparison] using empty 8 (by simp [actionScratch]))
    (by simpa [AddWorkspace.comparison] using empty 9 (by simp [actionScratch]))
    (by simpa [AddWorkspace.comparison] using empty 10 (by simp [actionScratch]))
  have queryAt : store (w.comparison 0)=index.bits := query
  have indexAt : store (w.comparison 1)=i.bits := currentIndex
  have outputAt : store (w.comparison 2)=[] := empty 11 (by simp [actionScratch])
  rw [queryAt,indexAt,outputAt] at comparing
  simp only [bits_eq_iff] at comparing
  have restore (bit : Bool) : Function.update (Function.update store (w 11) [bit]) (w 11) []=store := by
    rw [Function.update_idem,←empty 11 (by simp [actionScratch]),Function.update_eq_self]
  have comparisonBound:=Compare.preservingCost_le index.bits i.bits
  by_cases equal : index=i
  · simp only [equal,decide_true] at comparing
    obtain ⟨time,bound,merging⟩:=mergeAndEmit_executes extra w store count i c true tail increment currentIndex currentCount flag (by
      intro j member
      apply empty
      simp only [List.mem_cons,List.not_mem_nil,or_false] at member
      simp only [actionScratch,List.mem_cons,List.not_mem_nil,or_false]
      tauto)
    have branch:=branch_executes_true (w 11) (mergeAndEmit extra w) (compareCurrent extra w)
      (Function.update store (w 11) [true]) _ [] _ (by simp) (by rw [restore];exact merging)
    have combined:=comparing.sequence branch
    refine ⟨Compare.preservingCost i.bits i.bits+1+(1+time),?_,?_⟩
    · rw [equal] at comparisonBound ⊢
      omega
    · simpa [processActive,Counting.DagUpdate.addCountStep,equal] using combined
  · simp only [equal,decide_false] at comparing
    obtain ⟨time,bound,processing⟩:=compareCurrent_executes extra w store index count i c tail
      query increment currentIndex currentCount flag equal empty
    have branch:=branch_executes_false (w 11) (mergeAndEmit extra w) (compareCurrent extra w)
      (Function.update store (w 11) [false]) _ [] _ (by simp) (by rw [restore];exact processing)
    have combined:=comparing.sequence branch
    refine ⟨Compare.preservingCost index.bits i.bits+1+(1+time),by omega,?_⟩
    by_cases smaller : index < i
    all_goals simpa [processActive,Counting.DagUpdate.addCountStep,equal,smaller] using combined
theorem processCurrent_executes (extra : Nat) (w : AddWorkspace extra) (store : Store (extra+18))
    (index count i c : Nat) (pending : Bool) (tail : List Bool)
    (query : store (w 1)=index.bits) (increment : store (w 2)=count.bits)
    (currentIndex : store (w 6)=i.bits) (currentCount : store (w 7)=c.bits)
    (flag : store (w 4)=pending::tail) (empty : ∀ j∈actionScratch,store (w j)=[]) :
    ∃ time ≤ 100*(index.bits.length+count.bits.length+i.bits.length+c.bits.length)+153,
      Executes (processCurrent extra w) store time
        (emittedResult w store (Counting.DagUpdate.addCountStep index count pending (i,c)).1
          (Counting.DagUpdate.addCountStep index count pending (i,c)).2 tail) := by
  cases pending
  · have emitting:=emitCurrent_result extra w store i c false tail currentIndex currentCount flag
      (empty 15 (by simp [actionScratch])) (empty 16 (by simp [actionScratch]))
    have branch:=branchRead_executes (w 4) (processActive extra w) (emitCurrent extra w)
      false tail store _ _ flag emitting
    exact ⟨_,by omega,branch⟩
  · obtain ⟨time,bound,processing⟩:=processActive_executes extra w store index count i c tail
      query increment currentIndex currentCount flag empty
    have branch:=branchRead_executes (w 4) (processActive extra w) (emitCurrent extra w)
      true tail store _ _ flag processing
    exact ⟨_,by omega,branch⟩
end Counting.StackMachine.DagUpdate
end


