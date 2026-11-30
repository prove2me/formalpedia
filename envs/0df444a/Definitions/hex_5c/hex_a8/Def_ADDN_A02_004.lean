-- Prove2me | Definitions.hex_5c.hex_a8.Def_ADDN_A02_004
-- name    : ADDN_A02_004
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:52:08.313584+00:00
-- url     : https://prove2.me/theorems/5ca86633-d20b-5847-8a78-057a398983f5
-- title:
--   ADDN library part A02_004
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.AuditPrefixLastMatch`, `Counting.TimingProtocolAudit`, `Counting.ExecutableRefinementAnchor`, `Counting.GaussianIntermediateElimination`, `Counting.GaussianIntermediateBounds`, `Counting.GaussianIntermediateRun`, `Counting.GaussianIntermediateActual`, `Counting.GaussianIntermediateArithmetic`, `Counting.RowDotHeight`, `Counting.MachineRationalNormalize`, `Counting.StackRationalInverse`, `Counting.StackRationalNegation`, `Counting.GaussianAnchorDomain`, `Counting.StackAuditPropagationAnchorLoop`, `Counting.StackRealizabilitySupplyFields` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A01_000`, `Definitions.Def_ADDN_A01_005`, `Definitions.Def_ADDN_A01_010`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_56.hex_e6.Def_ADDN_A01_000
import Definitions.hex_d4.hex_78.Def_ADDN_A01_005
import Definitions.hex_66.hex_48.Def_ADDN_A01_010

section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditPrefix
def lastMatch (predicate : Nat→Bool) (initial : Option Nat) (indices : List Nat) : Option Nat :=
  indices.foldl (fun found index=>if predicate index then some index else found) initial
theorem lastMatch_eq_reverse_find (predicate : Nat→Bool) (initial : Option Nat) (indices : List Nat) :
    lastMatch predicate initial indices=(indices.reverse.find? predicate).or initial := by
  induction indices generalizing initial with
  | nil=>rfl
  | cons index indices ih=>
    simp only [lastMatch,List.foldl_cons] at ih ⊢
    rw [ih]
    simp only [List.reverse_cons,List.find?_append,List.find?_singleton]
    cases indices.reverse.find? predicate <;> cases predicate index <;> rfl
theorem lastMatch_append (predicate : Nat→Bool) (initial : Option Nat) (first second : List Nat) :
    lastMatch predicate initial (first++second)=lastMatch predicate (lastMatch predicate initial first) second := by
  simp only [lastMatch,List.foldl_append]
theorem lastMatch_range_succ (predicate : Nat→Bool) (initial : Option Nat) (count : Nat) :
    lastMatch predicate initial (List.range (count+1))=
      if predicate count then some count else lastMatch predicate initial (List.range count) := by
  rw [List.range_succ,lastMatch_append]
  rfl
theorem lastMatch_range'_succ (predicate : Nat→Bool) (initial : Option Nat) (start count : Nat) :
    lastMatch predicate initial (List.range' start (count+1))=
      if predicate (start+count) then some (start+count) else lastMatch predicate initial (List.range' start count) := by
  rw [List.range'_concat,lastMatch_append]
  simp only [lastMatch,List.foldl_cons,List.foldl_nil,Nat.one_mul]
theorem flat_zero (vista : Executable.Vista) : Executable.flat vista 0=false := by
  simp [Executable.flat]
theorem lastFlat_eq (vista : Executable.Vista) (last : Nat) :
    lastMatch (Executable.flat vista) none (List.range' 1 last)=
      ((List.range (last+1)).reverse).find? (Executable.flat vista) := by
  have zero:=flat_zero vista
  have full:=lastMatch_eq_reverse_find (Executable.flat vista) none (List.range (last+1))
  simp only [Option.or_none] at full
  rw [List.range_eq_range',List.range'_succ] at full
  rw [List.range_eq_range',List.range'_succ]
  simpa only [lastMatch,List.foldl_cons,zero,Bool.false_eq_true,if_false,Nat.zero_add] using full
end Counting.StackMachine.AuditPrefix
end
section
namespace Counting.TimingProtocolLocal
open DirectedCounting PaperHistory
def AnchorSolution (ell r : ℕ) (visible : ∀ r, Finset (FullHistory r))
    (z : FullHistory (r + 1) → ℚ) : Prop :=
  (∀ u ∈ visible r,
    (∑ i ∈ visible (r + 1), (red r u i : ℚ) * z i) =
    ∑ i ∈ visible (r + 1), if parent r i = u then (degree r i : ℚ) * z i else 0) ∧
  (∑ i ∈ (visible (r + 1)).filter (fun c => input (r + 1) c = true), z i) = (ell : ℚ)
structure FullCertificate (ell m final r : ℕ) (visible : ∀ r, Finset (FullHistory r))
    (candidate : ∀ r, FullHistory r → ℕ)
    extends Certificate ell m final (r + 1) visible candidate where
  initial_leader : ∃ c ∈ visible 0, input 0 c = true
  node_bound : ∀ k, k ≤ final → (visible k).card ≤ m
  anchor_flat : ∀ u ∈ visible r, ((visible (r + 1)).filter (fun c => parent r c = u)).card = 1
  anchor_unique : ∀ z : FullHistory (r + 1) → ℚ, AnchorSolution ell r visible z →
    ∀ c ∈ visible (r + 1), z c = (candidate (r + 1) c : ℚ)
theorem FullCertificate.candidate_anchor_solution {ell m final r : ℕ}
    {visible : ∀ r, Finset (FullHistory r)} {candidate : ∀ r, FullHistory r → ℕ}
    (C : FullCertificate ell m final r visible candidate) :
    AnchorSolution ell r visible (fun c => (candidate (r + 1) c : ℚ)) := by
  constructor
  · intro u hu
    have flow := (C.candidate_flow r (Nat.lt_succ_self r) u hu).symm
    have rational := congrArg (fun n : ℕ => (n : ℚ)) flow
    simpa only [Nat.cast_sum, Nat.cast_mul, apply_ite, Nat.cast_zero] using rational
  · simpa only [Nat.cast_sum] using
      congrArg (fun n : ℕ => (n : ℚ)) C.anchor_leader_candidate
theorem FullCertificate.anchor_exists_unique_coordinates {ell m final r : ℕ}
    {visible : ∀ r, Finset (FullHistory r)} {candidate : ∀ r, FullHistory r → ℕ}
    (C : FullCertificate ell m final r visible candidate) :
    ∃ z, AnchorSolution ell r visible z ∧
      ∀ w, AnchorSolution ell r visible w → ∀ c ∈ visible (r + 1), w c = z c :=
  ⟨_, C.candidate_anchor_solution, C.anchor_unique⟩
def Pass (ell m final t : ℕ) (H : FullHistory t) : Prop :=
  ∃ r candidate, Nonempty (FullCertificate ell m final r (levels t H) candidate)
variable {V : Type} [Fintype V]
variable (G : ℕ → V → V → ℕ) (leader : V → Bool)
theorem fullCertificate_of_exhaustive {ell m final r t : ℕ} (observer : V)
    (valid : Admissible ell G leader)
    (population : m = Fintype.card V) (within : final ≤ t)
    (C : Concrete G leader m final (r + 1) (CoreTiming.levelsAt G leader t observer) (anonymity G leader))
    (exhaustive : ∀ k, k ≤ final → CoreTiming.levelsAt G leader t observer k = Finset.univ)
    (flat : FlatHistory.Flat G leader r) :
    FullCertificate ell m final r (levels t (history G leader t observer))
      (Concrete.extendCandidate (anonymity G leader)) := by
  classical
  letI : Nonempty V := ⟨observer⟩
  have count : FlatHistory.leaderCount leader = ell := valid.leaders
  have anchorBound := C.anchor_le_final
  have images : ∀ k, k ≤ final → levels t (history G leader t observer) k =
      Finset.univ.image (nodeHistory G leader k) := by
    intro k hk
    rw [levels_eq_image G leader t k (by omega) observer, exhaustive k hk]
  have localCert := C.toLocal count _ (fun k hk => levels_eq_image G leader t k (by omega) observer)
  refine { toCertificate := localCert, initial_leader := ?_, node_bound := ?_, anchor_flat := ?_, anchor_unique := ?_ }
  · obtain ⟨v, hv⟩ := Finset.card_pos.mp C.leader_positive
    have hleader : leader v = true := (Finset.mem_filter.mp hv).2
    refine ⟨nodeHistory G leader 0 (classOf G leader 0 v), ?_, ?_⟩
    · rw [images 0 (by omega)]
      exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
    · simpa only [nodeHistory_input, label_classOf] using hleader
  · intro k hk
    rw [images k hk, Finset.card_image_of_injective _ (nodeHistory_injective G leader k), Finset.card_univ, population]
    exact CoreCompleteness.card_level_le_population G leader k
  · intro H hH
    rw [images r (by omega)] at hH
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hH
    rw [images (r + 1) anchorBound, image_children,
      Finset.card_image_of_injective _ (nodeHistory_injective G leader (r + 1))]
    exact (CoreCompleteness.flat_iff_child_card_one G leader r).mp flat u
  · intro z ⟨flow, normalized⟩ H hH
    let actualZ : Node G leader (r + 1) → ℚ := fun c => z (nodeHistory G leader (r + 1) c)
    have actualFlow : FlatLevel.Flow (fun i j => (FlatHistory.weight G leader r i j : ℚ))
        (fun i => (outdegreeLabel G leader r i : ℚ)) actualZ := by
      intro i
      have hu : nodeHistory G leader r (PaperHistory.parent G leader r i) ∈
          levels t (history G leader t observer) r := by
        rw [images r (by omega)]
        exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
      have eq := flow _ hu
      rw [images (r + 1) anchorBound, sum_image_history, sum_image_history] at eq
      simpa only [nodeHistory_red, nodeHistory_parent, nodeHistory_degree,
        (nodeHistory_injective G leader r).eq_iff, flat.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        FlatLevel.Flow, FlatHistory.weight, actualZ]
        using eq
    have actualNormalized : (∑ i ∈ FlatHistory.leaders G leader r, actualZ i) =
        (FlatHistory.leaderCount leader : ℚ) := by
      rw [images (r + 1) anchorBound, image_leaders, Finset.univ_inter, sum_image_history] at normalized
      exact normalized.trans (congrArg (fun n : ℕ => (n : ℚ)) count.symm)
    have unique := FlatHistory.flat_level_anonymities_unique G leader r flat
      (valid.connected (r + 1) (by omega)) C.leader_positive actualZ actualFlow actualNormalized
    rw [images (r + 1) anchorBound] at hH
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hH
    rw [Concrete.extendCandidate_node]
    exact congrFun unique c
theorem core_pass_sound (ell m t : ℕ) (observer : V) (valid : Admissible ell G leader)
    (within : m ≤ t) :
    Pass ell m m t (history G leader t observer) → m = Fintype.card V := by
  rintro ⟨r, candidate, ⟨C⟩⟩
  have actual := C.toCertificate.toConcrete (G := G) (leader := leader) valid.leaders
    (fun k hk => levels_eq_image G leader t k (by omega) observer)
  exact actual.toCore.accepted_candidate_eq_population valid.connected
theorem true_core_pass (ell : ℕ) (observer : V) (valid : Admissible ell G leader) :
    Pass ell (Fintype.card V) (Fintype.card V) (2 * Fintype.card V - 1)
      (history G leader (2 * Fintype.card V - 1) observer) := by
  have count : FlatHistory.leaderCount leader = ell := valid.leaders
  obtain ⟨h, flat, ⟨C⟩⟩ := CoreCompleteness.exists_true_candidate_checks G leader
    (by rw [count]; exact valid.positive) _ (CoreTiming.core_prefix_exhaustive G leader valid.connected observer)
  cases h with
  | zero => have := C.anchor_positive; omega
  | succ r =>
    have positive : 0 < Fintype.card V := lt_of_lt_of_le valid.positive valid.leaderCount_le_card
    refine ⟨r, Concrete.extendCandidate (anonymity G leader), ⟨?_⟩⟩
    exact fullCertificate_of_exhaustive G leader observer valid rfl (by omega)
      (Concrete.ofCore C) (CoreTiming.core_prefix_exhaustive G leader valid.connected observer)
      (by simpa only [Nat.add_sub_cancel] using flat)
theorem false_short_pass (ell m : ℕ) (observer : V) (valid : Admissible ell G leader)
    (leaders : 2 ≤ ell) (larger : ell < m) (small : m < Fintype.card V) :
    ¬ Pass ell m (m - 1) (2 * m - 2) (history G leader (2 * m - 2) observer) := by
  rintro ⟨r, candidate, ⟨C⟩⟩
  have actual := C.toCertificate.toConcrete (G := G) (leader := leader) valid.leaders
    (fun k hk => levels_eq_image G leader (2 * m - 2) k (by omega) observer)
  exact actual.toShort.false_candidate_impossible small (by rw [show FlatHistory.leaderCount leader = ell from valid.leaders]; exact leaders)
    valid.connected
theorem true_short_pass (ell : ℕ) (observer : V) (valid : Admissible ell G leader)
    (nonleaders : ell < Fintype.card V) :
    Pass ell (Fintype.card V) (Fintype.card V - 1) (2 * Fintype.card V - 2)
      (history G leader (2 * Fintype.card V - 2) observer) := by
  have count : FlatHistory.leaderCount leader = ell := valid.leaders
  obtain ⟨h, flat, ⟨C⟩⟩ := ShortAudit.exists_true_short_checks G leader
    (by rw [count]; exact valid.positive) (by rwa [count]) _
    (ShortAudit.short_prefix_exhaustive G leader valid.connected observer)
  cases h with
  | zero => have := C.anchor_positive; omega
  | succ r =>
    refine ⟨r, Concrete.extendCandidate (anonymity G leader), ⟨?_⟩⟩
    exact fullCertificate_of_exhaustive G leader observer valid rfl (by omega)
      (Concrete.ofShort C) (ShortAudit.short_prefix_exhaustive G leader valid.connected observer)
      (by simpa only [Nat.add_sub_cancel] using flat)
end Counting.TimingProtocolLocal
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
open scoped BigOperators
def NodeAnchorSolution (vista : Vista) (anchor leaders : Nat) (z : Nat → ℚ) : Prop :=
  (∀ old ∈ levelNodes vista (anchor - 1),
    ((levelNodes vista anchor).map (fun i => (countFrom (vista.node i) old : ℚ) * z i)).sum =
      ((levelNodes vista anchor).map (fun i =>
        if (vista.node i).parent = some old then (vista.node i).degree * z i else 0)).sum) ∧
  ((levelNodes vista anchor).map (fun i => if (vista.node i).leader then z i else 0)).sum = leaders
theorem sum_list_coordinates {M : Type*} [AddCommMonoid M] (nodes : List Nat) (f : Nat → M) :
    (∑ j : Fin nodes.length, f nodes[j.val]) = (nodes.map f).sum := by
  have equality : List.ofFn (fun j : Fin nodes.length => f nodes[j.val]) = nodes.map f := by
    change List.ofFn (f ∘ nodes.get) = _
    rw [← List.map_ofFn, List.ofFn_get]
  rw [← List.sum_ofFn, equality]
theorem equation_coordinate_sum (nodes : List Nat) (coeff z : Nat → ℚ) :
    (∑ j : Fin nodes.length, ((nodes.map coeff).toArray[j.val]?.getD 0) * z nodes[j.val]) =
      (nodes.map (fun i => coeff i * z i)).sum := by
  rw [← sum_list_coordinates]
  apply Finset.sum_congr rfl
  intro j _
  simp only [List.getElem?_toArray, List.getElem?_map, List.getElem?_eq_getElem j.isLt,
    Option.map_some, Option.getD_some]
theorem list_sum_map_sub (nodes : List Nat) (f g : Nat → ℚ) :
    (nodes.map (fun i => f i - g i)).sum = (nodes.map f).sum - (nodes.map g).sum := by
  induction nodes with
  | nil => simp
  | cons i rest ih => simp only [List.map_cons, List.sum_cons, ih]; ring
theorem anchorRows_sized (vista : Vista) (anchor leaders : Nat) :
    RowsSized (levelNodes vista anchor).length (anchorRows vista anchor leaders) := by
  intro row present
  simp only [anchorRows, List.mem_append, List.mem_map, List.mem_singleton] at present
  rcases present with ⟨old, _, rfl⟩ | rfl <;> simp
theorem anchorRows_satisfied_iff (vista : Vista) (anchor leaders : Nat) (z : Nat → ℚ) :
    RowsSatisfied (levelNodes vista anchor).length (anchorRows vista anchor leaders)
      (fun j => z (levelNodes vista anchor)[j.val]) ↔ NodeAnchorSolution vista anchor leaders z := by
  constructor
  · intro rows
    constructor
    · intro old present
      have eq := rows _ (List.mem_append_left _ (List.mem_map.mpr ⟨old, present, rfl⟩))
      dsimp only at eq
      rw [equation_coordinate_sum] at eq
      simp only [beq_iff_eq, sub_mul, apply_ite (fun n : Nat => (n : ℚ)), Nat.cast_zero, ite_mul, zero_mul, list_sum_map_sub] at eq
      exact sub_eq_zero.mp eq
    · have eq := rows _ (List.mem_append_right _ (List.mem_singleton_self _))
      dsimp only at eq
      rw [equation_coordinate_sum] at eq
      simpa only [ite_mul, one_mul, zero_mul] using eq
  · intro solution row present
    simp only [anchorRows, List.mem_append, List.mem_map, List.mem_singleton] at present
    rcases present with ⟨old, present, rfl⟩ | rfl
    · rw [equation_coordinate_sum]
      simp only [beq_iff_eq, sub_mul, apply_ite (fun n : Nat => (n : ℚ)), Nat.cast_zero, ite_mul, zero_mul, list_sum_map_sub]
      exact sub_eq_zero.mpr (solution.1 old present)
    · rw [equation_coordinate_sum]
      simpa only [ite_mul, one_mul, zero_mul] using solution.2
theorem AuditExtracted.anchor_coordinate {vista : Vista} {leaders candidate last : Nat}
    {witness : AuditWitness} {values : Array ℚ} {natural : Array Nat}
    (evidence : AuditExtracted vista leaders candidate last witness values natural)
    (j : Fin (levelNodes vista witness.anchor).length) :
    (witness.weights[(levelNodes vista witness.anchor)[j.val]]?.getD 0 : ℚ) =
      arrayVector (levelNodes vista witness.anchor).length values j := by
  have dimensions := (solveLinear_sound _ _ _ evidence.solved).2.1
  have exactNatural := positiveNaturals_sound _ _ evidence.naturalExact
  have sizeNatural := exactNatural.1.trans dimensions
  rw [evidence.weights, propagateWeights_anchor vista witness.anchor natural sizeNatural]
  have hj : j.val < values.size := by omega
  have rational := (exactNatural.2 ⟨j.val, hj⟩).2
  simpa only [arrayVector, Array.getElem?_eq_getElem hj, Option.getD_some] using rational
theorem AuditExtracted.anchor_solution {vista : Vista} {leaders candidate last : Nat}
    {witness : AuditWitness} {values : Array ℚ} {natural : Array Nat}
    (evidence : AuditExtracted vista leaders candidate last witness values natural) :
    NodeAnchorSolution vista witness.anchor leaders (fun i => (witness.weights[i]?.getD 0 : ℚ)) := by
  apply (anchorRows_satisfied_iff _ _ _ _).mp
  have coordinate : (fun j : Fin (levelNodes vista witness.anchor).length =>
      (witness.weights[(levelNodes vista witness.anchor)[j.val]]?.getD 0 : ℚ)) =
      arrayVector (levelNodes vista witness.anchor).length values := by
    funext j
    exact evidence.anchor_coordinate j
  rw [coordinate]
  exact (solveLinear_sound _ _ _ evidence.solved).2.2
theorem AuditExtracted.anchor_unique {vista : Vista} {leaders candidate last : Nat}
    {witness : AuditWitness} {values : Array ℚ} {natural : Array Nat}
    (evidence : AuditExtracted vista leaders candidate last witness values natural)
    (z : Nat → ℚ) (solution : NodeAnchorSolution vista witness.anchor leaders z)
    (i : Nat) (present : i ∈ levelNodes vista witness.anchor) :
    z i = (witness.weights[i]?.getD 0 : ℚ) := by
  obtain ⟨j, equal⟩ := List.mem_iff_get.mp present
  have unique := solveLinear_unique _ _ _ evidence.solved
    (fun j => z (levelNodes vista witness.anchor)[j.val])
    ((anchorRows_satisfied_iff _ _ _ _).mpr solution)
  have same := congrFun unique j
  exact (congrArg z equal.symm).trans (same.trans (evidence.anchor_coordinate j).symm) |>.trans
    (congrArg (fun i => ((witness.weights[i]?.getD 0 : Nat) : ℚ)) equal)
theorem AuditExtracted.anchor_positive_weights {vista : Vista} {leaders candidate last : Nat}
    {witness : AuditWitness} {values : Array ℚ} {natural : Array Nat}
    (evidence : AuditExtracted vista leaders candidate last witness values natural)
    (i : Nat) (present : i ∈ levelNodes vista witness.anchor) :
    0 < witness.weights[i]?.getD 0 := by
  obtain ⟨j, equal⟩ := List.mem_iff_get.mp present
  have dimensions := (solveLinear_sound _ _ _ evidence.solved).2.1
  have exactNatural := positiveNaturals_sound _ _ evidence.naturalExact
  have hj : j.val < values.size := by omega
  rw [← equal, evidence.weights]
  change 0 < (propagateWeights vista witness.anchor natural)[(levelNodes vista witness.anchor)[j.val]]?.getD 0
  rw [propagateWeights_anchor vista witness.anchor natural (exactNatural.1.trans dimensions) j]
  exact (exactNatural.2 ⟨j.val, hj⟩).1
theorem array_sum_coordinates (values : Array Nat) (n : Nat) (size : values.size = n) :
    (∑ j : Fin n, values[j.val]?.getD 0) = values.toList.sum := by
  subst n
  have list : List.ofFn (fun j : Fin values.size => values[j.val]?.getD 0) = values.toList := by
    have equal := congrArg Array.toList (Array.ofFn_getElem (xs := values))
    rw [Array.toList_ofFn] at equal
    refine Eq.trans ?_ equal
    apply congrArg List.ofFn
    funext j
    rw [Array.getElem?_eq_getElem j.isLt, Option.getD_some]
  rw [← List.sum_ofFn, list]
theorem AuditExtracted.anchor_total_weights {vista : Vista} {leaders candidate last : Nat}
    {witness : AuditWitness} {values : Array ℚ} {natural : Array Nat}
    (evidence : AuditExtracted vista leaders candidate last witness values natural) :
    ((levelNodes vista witness.anchor).map (fun i => witness.weights[i]?.getD 0)).sum = candidate := by
  have size := (positiveNaturals_sound _ _ evidence.naturalExact).1.trans
    (solveLinear_sound _ _ _ evidence.solved).2.1
  rw [← sum_list_coordinates]
  calc
    _ = ∑ j : Fin (levelNodes vista witness.anchor).length, natural[j.val]?.getD 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [evidence.weights, propagateWeights_anchor vista witness.anchor natural size]
    _ = natural.toList.sum := array_sum_coordinates natural _ size
    _ = candidate := evidence.total
theorem list_sum_filter_map {M : Type*} [AddMonoid M] (nodes : List Nat) (p : Nat → Bool) (f : Nat → M) :
    ((nodes.filter p).map f).sum = (nodes.map (fun i => if p i then f i else 0)).sum := by
  induction nodes with
  | nil => rfl
  | cons i rest ih => cases hp : p i <;> simp [hp, ih]
theorem AuditExtracted.anchor_leader_weights {vista : Vista} {leaders candidate last : Nat}
    {witness : AuditWitness} {values : Array ℚ} {natural : Array Nat}
    (evidence : AuditExtracted vista leaders candidate last witness values natural) :
    ((levelNodes vista witness.anchor).map (fun i =>
      if (vista.node i).leader then witness.weights[i]?.getD 0 else 0)).sum = leaders := by
  have equation := evidence.anchor_solution.2
  apply Nat.cast_injective (R := ℚ)
  simpa only [Nat.cast_list_sum, List.map_map, Function.comp_def,
    apply_ite (fun n : Nat => (n : ℚ)), Nat.cast_zero] using equation
theorem AuditExtracted.anchor_flow {vista : Vista} {leaders candidate last : Nat}
    {witness : AuditWitness} {values : Array ℚ} {natural : Array Nat}
    (evidence : AuditExtracted vista leaders candidate last witness values natural)
    (old : Nat) (present : old ∈ levelNodes vista (witness.anchor - 1)) :
    ((levelNodes vista witness.anchor).map (fun i =>
      countFrom (vista.node i) old * witness.weights[i]?.getD 0)).sum =
    ((children vista old witness.anchor).map (fun i =>
      (vista.node i).degree * witness.weights[i]?.getD 0)).sum := by
  rw [children, list_sum_filter_map]
  simp only [beq_iff_eq]
  have equation := evidence.anchor_solution.1 old present
  apply Nat.cast_injective (R := ℚ)
  simpa only [Nat.cast_list_sum, List.map_map, Function.comp_def, Nat.cast_mul,
    apply_ite (fun n : Nat => (n : ℚ)), Nat.cast_zero] using equation
theorem AuditExtracted.all_flow {vista : Vista} {leaders candidate last : Nat}
    {witness : AuditWitness} {values : Array ℚ} {natural : Array Nat}
    (evidence : AuditExtracted vista leaders candidate last witness values natural)
    (r : Nat) (below : r < witness.anchor) (old : Nat) (present : old ∈ levelNodes vista r) :
    ((levelNodes vista (r + 1)).map (fun i =>
      countFrom (vista.node i) old * witness.weights[i]?.getD 0)).sum =
    ((children vista old (r + 1)).map (fun i =>
      (vista.node i).degree * witness.weights[i]?.getD 0)).sum := by
  by_cases anchor : r + 1 = witness.anchor
  · have h := evidence.anchor_flow old (by simpa only [← anchor, Nat.add_sub_cancel] using present)
    simpa only [← anchor] using h
  · have within : r + 1 < witness.anchor := by omega
    have h := List.all_eq_true.mp evidence.flowCheck (r + 1) (List.mem_range.mpr within)
    have hz : (r + 1 == 0) = false := by simp
    rw [hz, Bool.false_or] at h
    exact beq_iff_eq.mp (List.all_eq_true.mp h old (by simpa only [Nat.add_sub_cancel] using present))
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.GaussianBits
open DirectedCounting.VerifiedGaussianAnchorSolver
open RationalSystem
open DirectedCounting.GaussianGeneratorCompleteness
open scoped BigOperators Matrix
variable {q : Nat}
def cleared (matrix : Augmented q ℚ) (pivot : Fin q) (rows : List (Fin q)) : Augmented q ℚ :=
  fun row col => if row = pivot then matrix row col
    else if row ∈ rows then matrix row col - matrix row (some pivot) * matrix pivot col
    else matrix row col
theorem cleared_nil (matrix : Augmented q ℚ) (pivot : Fin q) : cleared matrix pivot [] = matrix := by
  ext row column
  simp [cleared]
theorem cleared_cons (matrix : Augmented q ℚ) (pivot target : Fin q) (rows : List (Fin q))
    (normalized : matrix pivot (some pivot) = 1) :
    cleared (cleared matrix pivot [target]) pivot rows = cleared matrix pivot (target :: rows) := by
  ext row column
  by_cases pivotRow : row = pivot
  · subst row
    simp [cleared]
  · by_cases targetRow : row = target
    · subst row
      by_cases present : target ∈ rows <;>
        simp [cleared, pivotRow, present, normalized]
    · by_cases present : row ∈ rows <;>
        simp [cleared, pivotRow, targetRow, present]
theorem augmented_eliminateOne (pivot target : Fin q) (state : GaussianState q)
    (ok : state.ok = true) :
    augmented (eliminateOne pivot state target).system = cleared (augmented state.system) pivot [target] := by
  ext row column
  by_cases same : target = pivot
  · subst target
    by_cases pivotRow : row = pivot <;> simp [eliminateOne, cleared, pivotRow]
  · simp only [eliminateOne, ok, if_true, same, if_false, GaussianState.emit]
    rw [congrFun (augmented_applyRowOp state.system (.add target pivot (-state.system.coeff target pivot)) column) row]
    simp only [RowOp.transform, cleared, List.mem_singleton]
    by_cases pivotRow : row = pivot
    · subst row
      simp [Ne.symm same]
    · by_cases targetRow : row = target
      · subst row
        simp only [if_neg same]
        change augmented state.system target column + -state.system.coeff target pivot * augmented state.system pivot column =
          augmented state.system target column - state.system.coeff target pivot * augmented state.system pivot column
        ring
      · simp only [pivotRow, targetRow, if_false]
theorem augmented_eliminateRows (pivot : Fin q) (rows : List (Fin q)) (state : GaussianState q)
    (ok : state.ok = true) (normalized : state.system.coeff pivot pivot = 1) :
    augmented (eliminateRows pivot rows state).system = cleared (augmented state.system) pivot rows := by
  induction rows generalizing state with
  | nil => exact (cleared_nil _ _).symm
  | cons row rows ih =>
      change augmented (eliminateRows pivot rows (eliminateOne pivot state row)).system = _
      rw [ih (eliminateOne pivot state row) (eliminateOne_ok pivot row state ok)
        ((eliminateOne_pivot_row pivot row pivot state).trans normalized),
        augmented_eliminateOne pivot row state ok]
      exact cleared_cons _ pivot row rows normalized
theorem normalized_augmented (system : RationalSystem q) (pivot row : Fin q) (column : Option (Fin q)) :
    augmented (system.applyRowOp (.scale pivot (system.coeff pivot pivot)⁻¹)) row column =
      if row = pivot then augmented system pivot column / system.coeff pivot pivot else augmented system row column := by
  rw [congrFun (augmented_applyRowOp system (.scale pivot (system.coeff pivot pivot)⁻¹) column) row]
  simp only [RowOp.transform, div_eq_mul_inv]
  split_ifs <;> ring
theorem actual_partial_pivot (state : GaussianState q) (pivot : Fin q) (rows : List (Fin q))
    (ok : state.ok = true) (nonzero : state.system.coeff pivot pivot ≠ 0)
    (row : Fin q) (column : Option (Fin q)) :
    augmented (eliminateRows pivot rows
      (state.emit (.scale pivot (state.system.coeff pivot pivot)⁻¹))).system row column =
      if row = pivot ∨ row ∈ rows then augmented (pivotResult state.system pivot) row column
      else augmented state.system row column := by
  have normalized : (state.emit (.scale pivot (state.system.coeff pivot pivot)⁻¹)).system.coeff pivot pivot = 1 := by
    simp [GaussianState.emit, applyRowOp, RowOp.transform, nonzero]
  have normalizedOk : (state.emit (.scale pivot (state.system.coeff pivot pivot)⁻¹)).ok = true := ok
  rw [augmented_eliminateRows pivot rows (state.emit (.scale pivot (state.system.coeff pivot pivot)⁻¹)) normalizedOk normalized]
  simp only [GaussianState.emit, cleared, normalized_augmented, augmented_pivotResult]
  by_cases pivotRow : row = pivot
  · subst row
    simp
  · by_cases present : row ∈ rows <;> simp [pivotRow, present, augmented]
theorem actual_full_pivot (state : GaussianState q) (pivot : Fin q)
    (ok : state.ok = true) (nonzero : state.system.coeff pivot pivot ≠ 0) :
    (eliminateRows pivot (List.finRange q)
      (state.emit (.scale pivot (state.system.coeff pivot pivot)⁻¹))).system = pivotResult state.system pivot := by
  have coefficients : (eliminateRows pivot (List.finRange q)
      (state.emit (.scale pivot (state.system.coeff pivot pivot)⁻¹))).system.coeff =
      (pivotResult state.system pivot).coeff := by
    ext row column
    have equal := actual_partial_pivot state pivot (List.finRange q) ok nonzero row (some column)
    simpa only [List.mem_finRange, or_true, if_true, augmented] using equal
  have rhs : (eliminateRows pivot (List.finRange q)
      (state.emit (.scale pivot (state.system.coeff pivot pivot)⁻¹))).system.rhs =
      (pivotResult state.system pivot).rhs := by
    ext row
    have equal := actual_partial_pivot state pivot (List.finRange q) ok nonzero row none
    simpa only [List.mem_finRange, or_true, if_true, augmented] using equal
  exact congrArg₂ RationalSystem.mk coefficients rhs
end Counting.GaussianBits
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.GaussianBits
open DirectedCounting.VerifiedGaussianAnchorSolver
open RationalSystem
open DirectedCounting.GaussianGeneratorCompleteness
open scoped BigOperators Matrix
variable {q : Nat}
def rationalBits (value : ℚ) : Nat := value.num.natAbs.size + value.den.size
def intermediateBound (q M : Nat) : Nat := 2 * (q * (q.size + (max M 1).size) + 1)
def SystemBound (bound : Nat) (system : RationalSystem q) : Prop :=
  ∀ row column, rationalBits (augmented system row column) ≤ bound
theorem BasisInvariant.system_bound (original : Augmented q ℤ) (permutation : Fin q → Fin q)
    (frontier : Nat) (system : RationalSystem q) (invariant : BasisInvariant original permutation frontier system)
    (M : Nat) (bounded : ∀ i c, (original i c).natAbs ≤ M) : SystemBound (intermediateBound q M) system :=
  fun row column => invariant.entry_bits original permutation frontier system M bounded row column
theorem rationalBits_neg (value : ℚ) : rationalBits (-value) = rationalBits value := by
  simp only [rationalBits, Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den, Int.natAbs_neg]
theorem rationalBits_inv (value : ℚ) (nonzero : value ≠ 0) : rationalBits value⁻¹ = rationalBits value := by
  rw [rationalBits, Rat.den_inv_of_ne_zero nonzero, Rat.num_inv]
  have numerator : value.num ≠ 0 := Rat.num_ne_zero.mpr nonzero
  have sign : value.num.sign.natAbs = 1 := Int.natAbs_sign_of_ne_zero numerator
  simp only [Int.natAbs_mul, sign, Nat.one_mul, Int.natAbs_natCast]
  exact Nat.add_comm _ _
theorem actual_partial_pivot_bound (original : Augmented q ℤ) (permutation : Fin q → Fin q)
    (state : GaussianState q) (pivot : Fin q) (rows : List (Fin q))
    (invariant : BasisInvariant original permutation pivot.val state.system)
    (ok : state.ok = true) (nonzero : state.system.coeff pivot pivot ≠ 0)
    (M : Nat) (bounded : ∀ i c, (original i c).natAbs ≤ M) :
    SystemBound (intermediateBound q M) (eliminateRows pivot rows
      (state.emit (.scale pivot (state.system.coeff pivot pivot)⁻¹))).system := by
  intro row column
  rw [actual_partial_pivot state pivot rows ok nonzero row column]
  split
  · exact (invariant.pivot original permutation state.system pivot nonzero).system_bound
      original permutation (pivot.val+1) (pivotResult state.system pivot) M bounded row column
  · exact invariant.system_bound original permutation pivot.val state.system M bounded row column
def OperationBound (bound : Nat) : RowOp q → Prop
  | .swap _ _ => True
  | .scale _ value | .add _ _ value => rationalBits value ≤ bound
structure SafeState (initial : RationalSystem q) (bound : Nat) (state : GaussianState q) : Prop where
  current : SystemBound bound state.system
  replay_eq : replay initial state.opsRev.reverse = state.system
  prefixes : ∀ length, SystemBound bound (replay initial (state.opsRev.reverse.take length))
  operations : ∀ op ∈ state.opsRev, OperationBound bound op
theorem SafeState.initial (system : RationalSystem q) (bound : Nat) (bounded : SystemBound bound system) :
    SafeState system bound ⟨system, [], true⟩ := by
  exact ⟨bounded, rfl, fun length => by simpa [replay] using bounded, by simp⟩
theorem SafeState.fail (initial : RationalSystem q) (bound : Nat) (state : GaussianState q)
    (safe : SafeState initial bound state) : SafeState initial bound state.fail :=
  ⟨safe.current, safe.replay_eq, safe.prefixes, safe.operations⟩
theorem SafeState.emit (initial : RationalSystem q) (bound : Nat) (state : GaussianState q) (op : RowOp q)
    (safe : SafeState initial bound state) (operation : OperationBound bound op)
    (bounded : SystemBound bound (state.system.applyRowOp op)) :
    SafeState initial bound (state.emit op) := by
  have replayFull : replay initial (state.emit op).opsRev.reverse = (state.emit op).system := by
    simp only [GaussianState.emit, List.reverse_cons, replay_append, safe.replay_eq, replay]
  refine ⟨bounded, replayFull, ?_, ?_⟩
  · intro length
    by_cases before : length ≤ state.opsRev.length
    · simp only [GaussianState.emit, List.reverse_cons]
      rw [List.take_append_of_le_length (by simpa only [List.length_reverse] using before)]
      exact safe.prefixes length
    · have full : (state.emit op).opsRev.reverse.length ≤ length := by
        simp only [GaussianState.emit, List.length_reverse, List.length_cons]
        omega
      rw [List.take_of_length_le full, replayFull]
      exact bounded
  · intro other present
    rcases List.mem_cons.mp present with rfl | present
    · exact operation
    · exact safe.operations other present
theorem eliminateOne_safe (initial : RationalSystem q) (bound : Nat) (state : GaussianState q)
    (pivot target : Fin q) (safe : SafeState initial bound state)
    (bounded : SystemBound bound (eliminateOne pivot state target).system) :
    SafeState initial bound (eliminateOne pivot state target) := by
  by_cases ok : state.ok = true
  · by_cases same : target = pivot
    · simpa only [eliminateOne, ok, if_true, same] using safe
    · simp only [eliminateOne, ok, if_true, same, if_false] at bounded ⊢
      apply safe.emit initial bound state _ _ bounded
      change rationalBits (-state.system.coeff target pivot) ≤ bound
      rw [rationalBits_neg]
      exact safe.current target (some pivot)
  · simpa only [eliminateOne, ok, Bool.false_eq_true, if_false] using safe
theorem eliminateRows_safe (initial : RationalSystem q) (bound : Nat) (state : GaussianState q)
    (pivot : Fin q) (rows : List (Fin q)) (safe : SafeState initial bound state)
    (bounded : ∀ processed : List (Fin q), SystemBound bound (eliminateRows pivot processed state).system) :
    SafeState initial bound (eliminateRows pivot rows state) := by
  induction rows generalizing state with
  | nil => exact safe
  | cons target rest ih =>
      change SafeState initial bound (eliminateRows pivot rest (eliminateOne pivot state target))
      apply ih (eliminateOne pivot state target)
        (eliminateOne_safe initial bound state pivot target safe (bounded [target]))
      intro processed
      exact bounded (target :: processed)
end Counting.GaussianBits
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.GaussianBits
open DirectedCounting.VerifiedGaussianAnchorSolver
open RationalSystem
open DirectedCounting.GaussianGeneratorCompleteness
open scoped BigOperators Matrix
variable {q : Nat}
structure RunInvariant (original : Augmented q ℤ) (M frontier : Nat) (state : GaussianState q) : Prop where
  safe : SafeState (integralSystem original) (intermediateBound q M) state
  active_basis : state.ok = true → ∃ permutation,
    BasisInvariant original permutation frontier state.system
theorem runInvariant_initial (original : Augmented q ℤ) (M : Nat)
    (bounded : ∀ i c, (original i c).natAbs ≤ M) :
    RunInvariant original M 0 ⟨integralSystem original, [], true⟩ :=
  ⟨SafeState.initial _ _ ((basis_initial original).system_bound original id 0 _ M bounded),
    fun _ => ⟨id, basis_initial original⟩⟩
theorem pivotStep_runInvariant (original : Augmented q ℤ) (M : Nat)
    (bounded : ∀ i c, (original i c).natAbs ≤ M) (state : GaussianState q) (pivot : Fin q)
    (invariant : RunInvariant original M pivot.val state) :
    RunInvariant original M (pivot.val+1) (pivotStep state pivot) := by
  by_cases ok : state.ok = true
  · obtain ⟨permutation, basis⟩ := invariant.active_basis ok
    cases found : findPivot? state.system pivot with
    | none =>
        simp only [pivotStep, ok, if_true, found]
        exact ⟨invariant.safe.fail _ _ _, by simp [GaussianState.fail]⟩
    | some row =>
        obtain ⟨after, nonzero⟩ := findPivot?_some_property state.system pivot row found
        let swapped := state.emit (.swap pivot row)
        let nextPermutation := permutation ∘ Equiv.swap pivot row
        have swappedBasis : BasisInvariant original nextPermutation pivot.val swapped.system :=
          basis.swap original permutation pivot.val state.system pivot row (Nat.le_refl _) after
        have swappedSafe : SafeState (integralSystem original) (intermediateBound q M) swapped :=
          invariant.safe.emit _ _ _ (.swap pivot row) trivial
            (swappedBasis.system_bound original nextPermutation pivot.val swapped.system M bounded)
        have value : swapped.system.coeff pivot pivot = state.system.coeff row pivot := by
          simp [swapped, GaussianState.emit, applyRowOp, RowOp.transform]
        have pivotNonzero : swapped.system.coeff pivot pivot ≠ 0 := by rw [value]; exact nonzero
        have swappedOk : swapped.ok = true := ok
        let normalized := swapped.emit (.scale pivot (swapped.system.coeff pivot pivot)⁻¹)
        have normalizedSafe : SafeState (integralSystem original) (intermediateBound q M) normalized := by
          apply swappedSafe.emit _ _ _ (.scale pivot (swapped.system.coeff pivot pivot)⁻¹)
          · change rationalBits (swapped.system.coeff pivot pivot)⁻¹ ≤ intermediateBound q M
            rw [rationalBits_inv _ pivotNonzero]
            exact swappedSafe.current pivot (some pivot)
          · exact actual_partial_pivot_bound original nextPermutation swapped pivot [] swappedBasis
              swappedOk pivotNonzero M bounded
        let finished := eliminateRows pivot (List.finRange q) normalized
        have finishedSafe : SafeState (integralSystem original) (intermediateBound q M) finished :=
          eliminateRows_safe _ _ normalized pivot (List.finRange q) normalizedSafe
            (fun rows => actual_partial_pivot_bound original nextPermutation swapped pivot rows swappedBasis
              swappedOk pivotNonzero M bounded)
        have finishedBasis : BasisInvariant original nextPermutation (pivot.val+1) finished.system := by
          rw [show finished.system = pivotResult swapped.system pivot from actual_full_pivot swapped pivot swappedOk pivotNonzero]
          exact swappedBasis.pivot original nextPermutation swapped.system pivot pivotNonzero
        have actual : pivotStep state pivot = finished := by
          simp only [pivotStep, ok, if_true, found]
          change (if swapped.system.coeff pivot pivot = 0 then swapped.fail else finished) = finished
          exact if_neg pivotNonzero
        rw [actual]
        exact ⟨finishedSafe, fun _ => ⟨nextPermutation, finishedBasis⟩⟩
  · simp only [pivotStep, ok]
    exact ⟨invariant.safe, fun active => False.elim (ok active)⟩
theorem foldl_runInvariant (original : Augmented q ℤ) (M : Nat)
    (bounded : ∀ i c, (original i c).natAbs ≤ M) (pivots : List (Fin q)) (frontier : Nat)
    (consecutive : ConsecutiveFrom frontier pivots) (state : GaussianState q)
    (invariant : RunInvariant original M frontier state) :
    RunInvariant original M (frontier+pivots.length) (pivots.foldl pivotStep state) := by
  induction pivots generalizing frontier state with
  | nil => simpa only [List.length_nil, Nat.add_zero, List.foldl_nil] using invariant
  | cons pivot pivots ih =>
      obtain ⟨value, consecutiveTail⟩ := consecutiveFrom_cons consecutive
      have atPivot : RunInvariant original M pivot.val state := value.symm ▸ invariant
      have next := pivotStep_runInvariant original M bounded state pivot atPivot
      rw [value] at next
      have tail := ih (frontier+1) consecutiveTail (pivotStep state pivot) next
      simpa only [List.length_cons, List.foldl_cons, Nat.add_assoc, Nat.add_comm 1] using tail
theorem runGaussian_safe (original : Augmented q ℤ) (M : Nat)
    (bounded : ∀ i c, (original i c).natAbs ≤ M) :
    SafeState (integralSystem original) (intermediateBound q M) (runGaussian (integralSystem original)) :=
  (foldl_runInvariant original M bounded (List.finRange q) 0 consecutiveFrom_finRange _
    (runInvariant_initial original M bounded)).safe
theorem storedGaussian_replay_prefix_bits (original : Augmented q ℤ) (M : Nat)
    (bounded : ∀ i c, (original i c).natAbs ≤ M) (length : Nat) (row : Fin q) (column : Option (Fin q)) :
    rationalBits (augmented (StoredGaussian.replay (integralSystem original)
      ((StoredGaussian.runGaussian (integralSystem original)).opsRev.reverse.take length)) row column) ≤
        intermediateBound q M := by
  rw [StoredGaussian.runGaussian_eq, StoredGaussian.replay_eq]
  exact (runGaussian_safe original M bounded).prefixes length row column
theorem storedGaussian_operation_bits (original : Augmented q ℤ) (M : Nat)
    (bounded : ∀ i c, (original i c).natAbs ≤ M) (op : RowOp q)
    (emitted : op ∈ (StoredGaussian.runGaussian (integralSystem original)).opsRev) :
    OperationBound (intermediateBound q M) op := by
  rw [StoredGaussian.runGaussian_eq] at emitted
  exact (runGaussian_safe original M bounded).operations op emitted
end Counting.GaussianBits
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.GaussianBits
open DirectedCounting.VerifiedGaussianAnchorSolver
open RationalSystem Counting.Executable
variable {q : Nat}
def integerEntries (system : RationalSystem q) : Augmented q ℤ :=
  fun row column => (augmented system row column).num
theorem integralSystem_integerEntries (system : RationalSystem q)
    (integral : ∀ row column, (augmented system row column).den = 1) :
    integralSystem (integerEntries system) = system := by
  have coefficients : (integralSystem (integerEntries system)).coeff = system.coeff := by
    ext row col
    exact Rat.coe_int_num_of_den_eq_one (integral row (some col))
  have rhs : (integralSystem (integerEntries system)).rhs = system.rhs := by
    ext row
    exact Rat.coe_int_num_of_den_eq_one (integral row none)
  exact congrArg₂ RationalSystem.mk coefficients rhs
theorem storedGaussian_integral_prefix_bits (system : RationalSystem q) (M : Nat)
    (integral : ∀ row column, (augmented system row column).den = 1)
    (bounded : ∀ row column, (augmented system row column).num.natAbs ≤ M)
    (length : Nat) (row : Fin q) (column : Option (Fin q)) :
    rationalBits (augmented (StoredGaussian.replay system
      ((StoredGaussian.runGaussian system).opsRev.reverse.take length)) row column) ≤ intermediateBound q M := by
  have result := storedGaussian_replay_prefix_bits (integerEntries system) M bounded length row column
  simpa only [integralSystem_integerEntries system integral] using result
theorem storedGaussian_integral_operation_bits (system : RationalSystem q) (M : Nat)
    (integral : ∀ row column, (augmented system row column).den = 1)
    (bounded : ∀ row column, (augmented system row column).num.natAbs ≤ M) (op : RowOp q)
    (emitted : op ∈ (StoredGaussian.runGaussian system).opsRev) :
    OperationBound (intermediateBound q M) op := by
  have same := integralSystem_integerEntries system integral
  have result := storedGaussian_operation_bits (integerEntries system) M bounded op
  rw [same] at result
  exact result emitted
theorem normalSystem_augmented_integral_bounded (width : Nat) (rows : List Equation) (M : Nat)
    (coeffIntegral : ∀ r i, (rowMatrix width rows r i).den = 1)
    (rhsIntegral : ∀ r, (rowRhs rows r).den = 1)
    (coeffBound : ∀ r i, (rowMatrix width rows r i).num.natAbs ≤ M)
    (rhsBound : ∀ r, (rowRhs rows r).num.natAbs ≤ M) :
    (∀ row column, (augmented (normalSystem width rows) row column).den = 1) ∧
    (∀ row column, (augmented (normalSystem width rows) row column).num.natAbs ≤ rows.length*M^2) := by
  obtain ⟨coeff, rhs⟩ := integer_normal_bounds width rows M coeffBound rhsBound
  have coefficients := normal_coeff_cast width rows coeffIntegral
  have vector := normal_rhs_cast width rows coeffIntegral rhsIntegral
  constructor
  · intro row column
    cases column <;> simp only [augmented, coefficients, vector, Matrix.map_apply, Rat.den_intCast]
  · intro row column
    cases column with
    | none => simpa only [augmented, vector, Rat.num_intCast] using rhs row
    | some col => simpa only [augmented, coefficients, Matrix.map_apply, Rat.num_intCast] using coeff row col
theorem normalSystem_all_intermediate_bits (width : Nat) (rows : List Equation) (M : Nat)
    (coeff : ∀ r i, (rowMatrix width rows r i).den = 1 ∧ (rowMatrix width rows r i).num.natAbs ≤ M)
    (rhs : ∀ r, (rowRhs rows r).den = 1 ∧ (rowRhs rows r).num.natAbs ≤ M)
    (length : Nat) (row : Fin width) (column : Option (Fin width)) :
    rationalBits (augmented (StoredGaussian.replay (normalSystem width rows)
      ((StoredGaussian.runGaussian (normalSystem width rows)).opsRev.reverse.take length)) row column) ≤
      intermediateBound width (rows.length*M^2) := by
  obtain ⟨integral, bounded⟩ := normalSystem_augmented_integral_bounded width rows M
    (fun r i => (coeff r i).1) (fun r => (rhs r).1) (fun r i => (coeff r i).2) (fun r => (rhs r).2)
  exact storedGaussian_integral_prefix_bits _ _ integral bounded length row column
theorem normalSystem_all_operation_bits (width : Nat) (rows : List Equation) (M : Nat)
    (coeff : ∀ r i, (rowMatrix width rows r i).den = 1 ∧ (rowMatrix width rows r i).num.natAbs ≤ M)
    (rhs : ∀ r, (rowRhs rows r).den = 1 ∧ (rowRhs rows r).num.natAbs ≤ M)
    (op : RowOp width) (emitted : op ∈ (StoredGaussian.runGaussian (normalSystem width rows)).opsRev) :
    OperationBound (intermediateBound width (rows.length*M^2)) op := by
  obtain ⟨integral, bounded⟩ := normalSystem_augmented_integral_bounded width rows M
    (fun r i => (coeff r i).1) (fun r => (rhs r).1) (fun r i => (coeff r i).2) (fun r => (rhs r).2)
  exact storedGaussian_integral_operation_bits _ _ integral bounded op emitted
end Counting.GaussianBits
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.GaussianBits
theorem nat_product_bits (a b : Nat) : (a*b).size ≤ a.size+b.size+1 := by
  have envelope : a*b ≤ 2^(a.size+b.size) := by
    rw [pow_add]
    exact Nat.mul_le_mul (Nat.lt_size_self a).le (Nat.lt_size_self b).le
  simpa only [Nat.size_pow] using Nat.size_le_size envelope
theorem nat_sum_bits (a b : Nat) : (a+b).size ≤ max a.size b.size+1 := by
  apply Nat.size_le.mpr
  have first : a < 2^(max a.size b.size) :=
    (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have second : b < 2^(max a.size b.size) :=
    (Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  rw [pow_succ]
  omega
theorem rational_mul_components (a b : ℚ) :
    (a*b).num.natAbs ≤ a.num.natAbs*b.num.natAbs ∧ (a*b).den ≤ a.den*b.den := by
  have nonzero : (a.den : ℤ) * b.den ≠ 0 := mul_ne_zero (by exact_mod_cast a.den_ne_zero) (by exact_mod_cast b.den_ne_zero)
  have fraction : a*b = (((a.num*b.num : ℤ) : ℚ) / ((a.den : ℤ)*b.den : ℤ)) := by
    push_cast
    rw [mul_div_mul_comm, Rat.num_div_den, Rat.num_div_den]
  have bounded := fraction_components (a.num*b.num) ((a.den : ℤ)*b.den) nonzero
  rw [← fraction] at bounded
  simpa only [Int.natAbs_mul, Int.natAbs_natCast] using bounded
theorem rationalBits_mul (a b : ℚ) : rationalBits (a*b) ≤ rationalBits a+rationalBits b+2 := by
  obtain ⟨num, den⟩ := rational_mul_components a b
  have numerator := (Nat.size_le_size num).trans (nat_product_bits _ _)
  have denominator := (Nat.size_le_size den).trans (nat_product_bits _ _)
  unfold rationalBits
  omega
theorem rational_add_components (a b : ℚ) :
    (a+b).num.natAbs ≤ a.num.natAbs*b.den+b.num.natAbs*a.den ∧ (a+b).den ≤ a.den*b.den := by
  have nonzero : (a.den : ℤ) * b.den ≠ 0 := mul_ne_zero (by exact_mod_cast a.den_ne_zero) (by exact_mod_cast b.den_ne_zero)
  have fraction : a+b = (((a.num*b.den+b.num*a.den : ℤ) : ℚ) / ((a.den : ℤ)*b.den : ℤ)) := by
    push_cast
    rw [add_div, mul_div_mul_right _ _ (by exact_mod_cast b.den_ne_zero),
      mul_comm (a.den : ℚ), mul_div_mul_right _ _ (by exact_mod_cast a.den_ne_zero),
      Rat.num_div_den, Rat.num_div_den]
  have bounded := fraction_components (a.num*b.den+b.num*a.den) ((a.den : ℤ)*b.den) nonzero
  rw [← fraction] at bounded
  have sumBound := Int.natAbs_add_le (a.num*b.den) (b.num*a.den)
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at sumBound bounded
  exact ⟨bounded.1.trans sumBound, bounded.2⟩
theorem rationalBits_add (a b : ℚ) : rationalBits (a+b) ≤ 2*(rationalBits a+rationalBits b)+3 := by
  obtain ⟨num, den⟩ := rational_add_components a b
  have first := nat_product_bits a.num.natAbs b.den
  have second := nat_product_bits b.num.natAbs a.den
  have numerator := (Nat.size_le_size num).trans (nat_sum_bits _ _)
  have denominator := (Nat.size_le_size den).trans (nat_product_bits _ _)
  have maxBound : max (a.num.natAbs*b.den).size (b.num.natAbs*a.den).size ≤ rationalBits a+rationalBits b+1 := by
    apply max_le <;> unfold rationalBits <;> omega
  unfold rationalBits at *
  omega
theorem row_add_temporary_bits (old factor source : ℚ) (bound : Nat)
    (oldBound : rationalBits old ≤ bound) (factorBound : rationalBits factor ≤ bound)
    (sourceBound : rationalBits source ≤ bound) :
    rationalBits (factor*source) ≤ 2*bound+2 ∧
      rationalBits (old+factor*source) ≤ 6*bound+7 := by
  have product := rationalBits_mul factor source
  have total := rationalBits_add old (factor*source)
  omega
theorem raw_product_bits (a b : ℚ) (bound : Nat)
    (left : rationalBits a ≤ bound) (right : rationalBits b ≤ bound) :
    (a.num*b.num).natAbs.size ≤ 2*bound+1 ∧ (a.den*b.den).size ≤ 2*bound+1 := by
  rw [Int.natAbs_mul]
  have numerator := nat_product_bits a.num.natAbs b.num.natAbs
  have denominator := nat_product_bits a.den b.den
  unfold rationalBits at *
  omega
theorem raw_addition_bits (a b : ℚ) (bound : Nat)
    (left : rationalBits a ≤ bound) (right : rationalBits b ≤ bound) :
    (a.num*b.den+b.num*a.den : ℤ).natAbs.size ≤ 2*bound+2 ∧
      (a.den*b.den).size ≤ 2*bound+1 := by
  have first := nat_product_bits a.num.natAbs b.den
  have second := nat_product_bits b.num.natAbs a.den
  have sumBound := Int.natAbs_add_le (a.num*b.den) (b.num*a.den)
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at sumBound
  have numerator := (Nat.size_le_size sumBound).trans (nat_sum_bits _ _)
  have denominator := nat_product_bits a.den b.den
  have maxBound : max (a.num.natAbs*b.den).size (b.num.natAbs*a.den).size ≤ 2*bound+1 := by
    apply max_le <;> unfold rationalBits at * <;> omega
  unfold rationalBits at *
  omega
end Counting.GaussianBits
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.GaussianBits
def rationalHeight (value : Rat) : Nat := max value.num.natAbs.size value.den.size
theorem rationalHeight_le_encoded (value : Rat) :
    rationalHeight value ≤ (Encoding.rational.encode value).length := by
  rw [Encoding.rational_length]
  unfold rationalHeight
  omega
theorem encoded_le_rationalHeight (value : Rat) :
    (Encoding.rational.encode value).length ≤ 4*rationalHeight value+3 := by
  rw [Encoding.rational_length]
  unfold rationalHeight
  omega
@[simp] theorem rationalHeight_zero : rationalHeight 0=1 := by decide
theorem rationalHeight_mul (first second : Rat) :
    rationalHeight (first*second) ≤ rationalHeight first+rationalHeight second+1 := by
  obtain ⟨num,den⟩ := rational_mul_components first second
  have numerator := (Nat.size_le_size num).trans (nat_product_bits _ _)
  have denominator := (Nat.size_le_size den).trans (nat_product_bits _ _)
  unfold rationalHeight
  apply max_le <;> omega
theorem rationalHeight_add (first second : Rat) :
    rationalHeight (first+second) ≤ rationalHeight first+rationalHeight second+2 := by
  obtain ⟨num,den⟩ := rational_add_components first second
  have numerator := (Nat.size_le_size num).trans (nat_sum_bits _ _)
  have denominator := (Nat.size_le_size den).trans (nat_product_bits _ _)
  have left := nat_product_bits first.num.natAbs second.den
  have right := nat_product_bits second.num.natAbs first.den
  unfold rationalHeight
  apply max_le <;> omega
def dotAcc (pairs : List (Rat×Rat)) (accumulator : Rat) : Rat :=
  pairs.foldl (fun value pair => value+pair.1*pair.2) accumulator
@[simp] theorem dotAcc_nil (accumulator : Rat) : dotAcc [] accumulator=accumulator := rfl
@[simp] theorem dotAcc_cons (pair : Rat×Rat) (pairs : List (Rat×Rat)) (accumulator : Rat) :
    dotAcc (pair::pairs) accumulator=dotAcc pairs (accumulator+pair.1*pair.2) := rfl
theorem dotAcc_height (pairs : List (Rat×Rat)) (accumulator : Rat) :
    rationalHeight (dotAcc pairs accumulator) ≤ rationalHeight accumulator+
      (pairs.map (fun pair => rationalHeight pair.1+rationalHeight pair.2+3)).sum := by
  induction pairs generalizing accumulator with
  | nil => simp
  | cons pair rest ih =>
    have product := rationalHeight_mul pair.1 pair.2
    have added := rationalHeight_add accumulator (pair.1*pair.2)
    have tailBound := ih (accumulator+pair.1*pair.2)
    simp only [dotAcc_cons,List.map_cons,List.sum_cons]
    omega
theorem dotAcc_eq_sum (pairs : List (Rat×Rat)) (accumulator : Rat) :
    dotAcc pairs accumulator=accumulator+(pairs.map (fun pair => pair.1*pair.2)).sum := by
  induction pairs generalizing accumulator with
  | nil => simp
  | cons pair rest ih =>
    simp only [dotAcc_cons,ih,List.map_cons,List.sum_cons]
    ring
def dotEnvelope (pairs : List (Rat×Rat)) (accumulator : Rat) : Nat :=
  rationalHeight accumulator+
    (pairs.map (fun pair => rationalHeight pair.1+rationalHeight pair.2+3)).sum
theorem dotEnvelope_step (pair : Rat×Rat) (pairs : List (Rat×Rat)) (accumulator : Rat) :
    dotEnvelope pairs (accumulator+pair.1*pair.2) ≤ dotEnvelope (pair::pairs) accumulator := by
  have product := rationalHeight_mul pair.1 pair.2
  have added := rationalHeight_add accumulator (pair.1*pair.2)
  simp only [dotEnvelope,List.map_cons,List.sum_cons]
  omega
theorem dotEnvelope_head (pair : Rat×Rat) (pairs : List (Rat×Rat)) (accumulator : Rat) :
    rationalHeight accumulator+rationalHeight pair.1+rationalHeight pair.2+3 ≤
      dotEnvelope (pair::pairs) accumulator := by
  simp only [dotEnvelope,List.map_cons,List.sum_cons]
  omega
end Counting.GaussianBits
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RationalArithmetic
open Routine
abbrev completeNormalization : Routine 14 := sequence rationalParser
  (sequence normalizationRoutine formatNormalized)
theorem normalization_computes : ComputesIn completeNormalization.program
    normalizationFunction (Complexity.polynomial 1500000 3) := by
  intro input
  obtain ⟨parseTime,parseBound,parsedRun⟩ := rationalParser_executes input
  let num := (parsed input).first
  let den := (parsed input).second
  let sign := parsedSign input
  let common := Nat.gcd (Encoding.value num) (Encoding.value den)
  let magnitude := reducedMagnitude (Encoding.value num) (Encoding.value den)
  let divisor := reducedDenominator (Encoding.value num) (Encoding.value den)
  obtain ⟨normalizeTime,normalizeBound,normalized⟩ := normalization_executes num den [sign]
  obtain ⟨formatTime,formatBound,formatted⟩ := formatNormalized_executes num den common.bits magnitude divisor sign
  obtain ⟨finish,ran,halted,stored⟩ := parsedRun.sequence (normalized.sequence formatted)
  refine ⟨parseTime+1+(normalizeTime+1+formatTime),finish,?_,⟨?_,halted⟩,?_⟩
  · have lengths := parsed_lengths input
    change num.length+den.length ≤ input.length at lengths
    have numBits := EncodingPrograms.normalize_length_le num
    have denBits := EncodingPrograms.normalize_length_le den
    rw [Arithmetic.normalize_eq_bits,Encoding.bits_length] at numBits denBits
    have magnitudeSize := reducedMagnitude_size (Encoding.value num) (Encoding.value den)
    have divisorSize := reducedDenominator_size (Encoding.value num) (Encoding.value den)
    change magnitude.size ≤ (Encoding.value num).size at magnitudeSize
    change divisor.size ≤ (Encoding.value den).size+1 at divisorSize
    rw [Encoding.bits_length,Encoding.bits_length] at formatBound
    have normalizedBound := Nat.pow_le_pow_left
      (show num.length+den.length+1 ≤ input.length+1 by omega) 3
    have linear : input.length+1 ≤ (input.length+1)^3 := by
      have square := Nat.one_le_pow' 2 input.length
      have product := Nat.mul_le_mul_left (input.length+1) square
      nlinarith
    change parseTime+1+(normalizeTime+1+formatTime) ≤ 1500000*(input.length+1)^3
    omega
  · have start : initial completeNormalization.program input =
        ⟨0,file input [] [] [] [] []⟩ := by
      apply congrArg (Config.mk _)
      funext r; fin_cases r <;> rfl
    rw [start]
    exact ran
  · rw [stored]
    change Encoding.integer.encode (Encoding.signedValue sign magnitude)++Encoding.natural.encode divisor = _
    exact (rational_encode_reduced sign (Encoding.value num) (Encoding.value den)).symm
end Counting.StackMachine.RationalArithmetic
namespace Counting.Machine
open StackMachine.RationalArithmetic
def rationalNormalizationProgram : Program := StackMachine.Compiler.compile completeNormalization.program
theorem rationalNormalization_computesCleanIn : Complexity.ComputesCleanIn rationalNormalizationProgram
    normalizationFunction (Complexity.polynomial (20*(1500000+14+5)^2) 6) := by
  have compiled := StackMachine.Compiler.computesCleanIn normalization_computes
  intro input
  obtain ⟨time,output,bounded,halted,tape⟩ := compiled input
  refine ⟨time,output,bounded.trans ?_,halted,tape⟩
  change 20*(input.length+14+1500000*(input.length+1)^3+4)^2 ≤
    (20*(1500000+14+5)^2)*(input.length+1)^6
  have linear : input.length+1 ≤ (input.length+1)^3 := by
    have square := Nat.one_le_pow' 2 input.length
    have product := Nat.mul_le_mul_left (input.length+1) square
    nlinarith
  have positive := Nat.one_le_pow' 3 input.length
  have base : input.length+14+1500000*(input.length+1)^3+4 ≤
      (1500000+14+5)*(input.length+1)^3 := by omega
  calc
    _ ≤ 20*((1500000+14+5)*(input.length+1)^3)^2 :=
      Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left base 2)
    _ = _ := by ring
theorem rationalNormalization_rational_clean (value : Rat) :
    ∃ time output,
      time ≤ (20*(1500000+14+5)^2)*(2*(value.num.natAbs.size+value.den.size)+4)^6 ∧
      HaltsAt rationalNormalizationProgram (Encoding.rational.encode value) time output ∧
      output.tape.denotes = Turing.Tape.mk₁ ((Encoding.rational.encode value).map bitSymbol) := by
  obtain ⟨time,output,bounded,halted,tape⟩ := rationalNormalization_computesCleanIn (Encoding.rational.encode value)
  refine ⟨time,output,?_,halted,?_⟩
  · simpa only [Complexity.polynomial,Encoding.rational_length,Nat.add_assoc] using bounded
  · rw [normalizationFunction_rational] at tape
    exact tape
theorem rationalNormalization_raw_clean (sign : Bool) (numerator denominator : Nat) (suffix : List Bool) :
    ∃ time output,
      time ≤ (20*(1500000+14+5)^2)*(2*numerator.size+2*denominator.size+suffix.length+4)^6 ∧
      HaltsAt rationalNormalizationProgram
        (sign::(Encoding.natural.encode numerator++Encoding.natural.encode denominator++suffix)) time output ∧
      output.tape.denotes = Turing.Tape.mk₁
        ((Encoding.rational.encode (mkRat (Encoding.signedValue sign numerator) denominator)).map bitSymbol) := by
  obtain ⟨time,output,bounded,halted,tape⟩ := rationalNormalization_computesCleanIn
    (sign::(Encoding.natural.encode numerator++Encoding.natural.encode denominator++suffix))
  refine ⟨time,output,?_,halted,?_⟩
  · simpa only [Complexity.polynomial,List.length_cons,List.length_append,Encoding.natural_length,
      show 2*numerator.size+1+(2*denominator.size+1)+suffix.length+1+1 =
        2*numerator.size+2*denominator.size+suffix.length+4 by omega] using bounded
  · rw [normalizationFunction_raw] at tape
    exact tape
end Counting.Machine
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RationalArithmetic
open Routine
abbrev swapOperands : Routine 14 := sequence (move 13 0 6 7)
  (sequence (move 13 1 0 7) (move 13 6 1 7))
theorem swapOperands_executes (numerator denominator sign : List Bool) :
    Executes swapOperands (file numerator denominator [] [] [] sign)
      (12*numerator.length+6*denominator.length+14)
      (file denominator numerator [] [] [] sign) := by
  let middle : Fin 16 → List Bool := ![[],denominator,[],[],[],sign,numerator,[],[],[],[],[],[],[],[],[]]
  let beforeLast : Fin 16 → List Bool := ![denominator,[],[],[],[],sign,numerator,[],[],[],[],[],[],[],[],[]]
  have first := move_executes 13 0 6 7 (by decide) (by decide) (by decide)
    (file numerator denominator [] [] [] sign) rfl
  change Executes (move 13 0 6 7) _ (6*numerator.length+4)
    (Function.update (Function.update (file numerator denominator [] [] [] sign) 6 (numerator++[])) 0 []) at first
  have firstStore : Function.update (Function.update (file numerator denominator [] [] [] sign) 6 (numerator++[])) 0 [] = middle := by
    funext r; fin_cases r <;> simp [middle,file]
  rw [firstStore] at first
  have second := move_executes 13 1 0 7 (by decide) (by decide) (by decide) middle rfl
  change Executes (move 13 1 0 7) middle (6*denominator.length+4)
    (Function.update (Function.update middle 0 (denominator++[])) 1 []) at second
  have secondStore : Function.update (Function.update middle 0 (denominator++[])) 1 [] = beforeLast := by
    funext r; fin_cases r <;> simp [middle,beforeLast]
  rw [secondStore] at second
  have third := move_executes 13 6 1 7 (by decide) (by decide) (by decide) beforeLast rfl
  change Executes (move 13 6 1 7) beforeLast (6*numerator.length+4)
    (Function.update (Function.update beforeLast 1 (numerator++[])) 6 []) at third
  have thirdStore : Function.update (Function.update beforeLast 1 (numerator++[])) 6 [] =
      file denominator numerator [] [] [] sign := by
    funext r; fin_cases r <;> simp [beforeLast,file]
  rw [thirdStore] at third
  convert first.sequence (second.sequence third) using 1
  omega
theorem inverse_raw_value (sign : Bool) (numerator denominator : Nat) :
    mkRat (Encoding.signedValue sign denominator) numerator =
      (mkRat (Encoding.signedValue sign numerator) denominator)⁻¹ := by
  cases sign <;> simp [Encoding.signedValue,Rat.mkRat_eq_div,inv_div,neg_div,inv_neg]
def inverseFunction (input : List Bool) : List Bool :=
  Encoding.rational.encode (mkRat
    (Encoding.signedValue (parsedSign input) (Encoding.value (parsed input).second))
    (Encoding.value (parsed input).first))
abbrev inverseRoutine : Routine 14 := sequence rationalParser
  (sequence swapOperands (sequence normalizationRoutine formatNormalized))
theorem inverse_computes : ComputesIn inverseRoutine.program inverseFunction
    (Complexity.polynomial 1500000 3) := by
  intro input
  obtain ⟨parseTime,parseBound,parsedRun⟩ := rationalParser_executes input
  let num := (parsed input).first
  let den := (parsed input).second
  let sign := parsedSign input
  let common := Nat.gcd (Encoding.value den) (Encoding.value num)
  let magnitude := reducedMagnitude (Encoding.value den) (Encoding.value num)
  let divisor := reducedDenominator (Encoding.value den) (Encoding.value num)
  have swapped := swapOperands_executes num den [sign]
  obtain ⟨normalizeTime,normalizeBound,normalized⟩ := normalization_executes den num [sign]
  obtain ⟨formatTime,formatBound,formatted⟩ := formatNormalized_executes den num common.bits magnitude divisor sign
  obtain ⟨finish,ran,halted,stored⟩ := parsedRun.sequence (swapped.sequence (normalized.sequence formatted))
  refine ⟨parseTime+1+(12*num.length+6*den.length+14+1+(normalizeTime+1+formatTime)),finish,?_,⟨?_,halted⟩,?_⟩
  · have lengths := parsed_lengths input
    change num.length+den.length ≤ input.length at lengths
    have numBits := EncodingPrograms.normalize_length_le num
    have denBits := EncodingPrograms.normalize_length_le den
    rw [Arithmetic.normalize_eq_bits,Encoding.bits_length] at numBits denBits
    have magnitudeSize := reducedMagnitude_size (Encoding.value den) (Encoding.value num)
    have divisorSize := reducedDenominator_size (Encoding.value den) (Encoding.value num)
    change magnitude.size ≤ (Encoding.value den).size at magnitudeSize
    change divisor.size ≤ (Encoding.value num).size+1 at divisorSize
    rw [Encoding.bits_length,Encoding.bits_length] at formatBound
    have normalizedBound := Nat.pow_le_pow_left
      (show den.length+num.length+1 ≤ input.length+1 by omega) 3
    have linear : input.length+1 ≤ (input.length+1)^3 := by
      have square := Nat.one_le_pow' 2 input.length
      have product := Nat.mul_le_mul_left (input.length+1) square
      nlinarith
    change _ ≤ 1500000*(input.length+1)^3
    omega
  · have start : initial inverseRoutine.program input = ⟨0,file input [] [] [] [] []⟩ := by
      apply congrArg (Config.mk _)
      funext r; fin_cases r <;> rfl
    rw [start]
    exact ran
  · rw [stored]
    exact (rational_encode_reduced sign (Encoding.value den) (Encoding.value num)).symm
theorem inverseFunction_raw (sign : Bool) (numerator denominator : Nat) (suffix : List Bool) :
    inverseFunction (sign::(Encoding.natural.encode numerator++Encoding.natural.encode denominator++suffix)) =
      Encoding.rational.encode ((mkRat (Encoding.signedValue sign numerator) denominator)⁻¹) := by
  simp only [inverseFunction,parsedSign,List.headD_cons,parsed,List.tail_cons,
    Encoding.natural,EncodingPrograms.parsePair_frames,Encoding.value_bits]
  exact congrArg Encoding.rational.encode (inverse_raw_value sign numerator denominator)
theorem inverseFunction_rational (value : Rat) :
    inverseFunction (Encoding.rational.encode value) = Encoding.rational.encode value⁻¹ := by
  rw [Encoding.rational_encode,Encoding.integer_encode,List.cons_append]
  have raw := inverseFunction_raw (Encoding.negative value.num) value.num.natAbs value.den []
  simp only [List.append_nil,Encoding.signedValue_negative_natAbs,Rat.mkRat_self] at raw
  exact raw
end Counting.StackMachine.RationalArithmetic
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RationalArithmetic
open Routine
abbrev negateSign : Routine 14 := EncodingPrograms.branchRoutine 5 (pushBit 5 false) (pushBit 5 true)
theorem negateSign_executes (numerator denominator : List Bool) (sign : Bool) :
    Executes negateSign (file numerator denominator [] [] [] [sign]) 2
      (file numerator denominator [] [] [] [!sign]) := by
  have reset : Function.update (file numerator denominator [] [] [] [sign]) 5 [] =
      file numerator denominator [] [] [] [] := by
    funext r; fin_cases r <;> simp [file]
  have emitted (bit : Bool) : Executes (pushBit (registers := 14) 5 bit)
      (file numerator denominator [] [] [] []) 1 (file numerator denominator [] [] [] [bit]) := by
    have pushed := pushBit_executes (registers := 14) 5 bit (file numerator denominator [] [] [] [])
    have result : Function.update (file numerator denominator [] [] [] []) 5 [bit] =
        file numerator denominator [] [] [] [bit] := by
      funext r; fin_cases r <;> simp [file]
    change Executes _ _ 1 (Function.update (file numerator denominator [] [] [] []) 5 [bit]) at pushed
    rw [result] at pushed
    exact pushed
  apply Signed.branch_bit 5 (pushBit 5 false) (pushBit 5 true) _ _ sign 1 rfl
  rw [reset]
  cases sign <;> exact emitted _
theorem negation_raw_value (sign : Bool) (numerator denominator : Nat) :
    mkRat (Encoding.signedValue (!sign) numerator) denominator =
      -(mkRat (Encoding.signedValue sign numerator) denominator) := by
  cases sign <;> simp [Encoding.signedValue,Rat.mkRat_eq_div,neg_div]
def negationFunction (input : List Bool) : List Bool :=
  Encoding.rational.encode (mkRat
    (Encoding.signedValue (!(parsedSign input)) (Encoding.value (parsed input).first))
    (Encoding.value (parsed input).second))
abbrev negationRoutine : Routine 14 := sequence rationalParser
  (sequence negateSign (sequence normalizationRoutine formatNormalized))
theorem negation_computes : ComputesIn negationRoutine.program negationFunction
    (Complexity.polynomial 1500000 3) := by
  intro input
  obtain ⟨parseTime,parseBound,parsedRun⟩ := rationalParser_executes input
  let num := (parsed input).first
  let den := (parsed input).second
  let sign := !(parsedSign input)
  let common := Nat.gcd (Encoding.value num) (Encoding.value den)
  let magnitude := reducedMagnitude (Encoding.value num) (Encoding.value den)
  let divisor := reducedDenominator (Encoding.value num) (Encoding.value den)
  have negated := negateSign_executes num den (parsedSign input)
  obtain ⟨normalizeTime,normalizeBound,normalized⟩ := normalization_executes num den [sign]
  obtain ⟨formatTime,formatBound,formatted⟩ := formatNormalized_executes num den common.bits magnitude divisor sign
  obtain ⟨finish,ran,halted,stored⟩ := parsedRun.sequence (negated.sequence (normalized.sequence formatted))
  refine ⟨parseTime+1+(2+1+(normalizeTime+1+formatTime)),finish,?_,⟨?_,halted⟩,?_⟩
  · have lengths := parsed_lengths input
    change num.length+den.length ≤ input.length at lengths
    have numBits := EncodingPrograms.normalize_length_le num
    have denBits := EncodingPrograms.normalize_length_le den
    rw [Arithmetic.normalize_eq_bits,Encoding.bits_length] at numBits denBits
    have magnitudeSize := reducedMagnitude_size (Encoding.value num) (Encoding.value den)
    have divisorSize := reducedDenominator_size (Encoding.value num) (Encoding.value den)
    change magnitude.size ≤ (Encoding.value num).size at magnitudeSize
    change divisor.size ≤ (Encoding.value den).size+1 at divisorSize
    rw [Encoding.bits_length,Encoding.bits_length] at formatBound
    have normalizedBound := Nat.pow_le_pow_left
      (show num.length+den.length+1 ≤ input.length+1 by omega) 3
    have linear : input.length+1 ≤ (input.length+1)^3 := by
      have square := Nat.one_le_pow' 2 input.length
      have product := Nat.mul_le_mul_left (input.length+1) square
      nlinarith
    change _ ≤ 1500000*(input.length+1)^3
    omega
  · have start : initial negationRoutine.program input = ⟨0,file input [] [] [] [] []⟩ := by
      apply congrArg (Config.mk _)
      funext r; fin_cases r <;> rfl
    rw [start]
    exact ran
  · rw [stored]
    exact (rational_encode_reduced sign (Encoding.value num) (Encoding.value den)).symm
theorem negationFunction_raw (sign : Bool) (numerator denominator : Nat) (suffix : List Bool) :
    negationFunction (sign::(Encoding.natural.encode numerator++Encoding.natural.encode denominator++suffix)) =
      Encoding.rational.encode (-(mkRat (Encoding.signedValue sign numerator) denominator)) := by
  simp only [negationFunction,parsedSign,List.headD_cons,parsed,List.tail_cons,
    Encoding.natural,EncodingPrograms.parsePair_frames,Encoding.value_bits]
  exact congrArg Encoding.rational.encode (negation_raw_value sign numerator denominator)
theorem negationFunction_rational (value : Rat) :
    negationFunction (Encoding.rational.encode value) = Encoding.rational.encode (-value) := by
  rw [Encoding.rational_encode,Encoding.integer_encode,List.cons_append]
  have raw := negationFunction_raw (Encoding.negative value.num) value.num.natAbs value.den []
  simp only [List.append_nil,Encoding.signedValue_negative_natAbs,Rat.mkRat_self] at raw
  exact raw
end Counting.StackMachine.RationalArithmetic
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
theorem anchorRows_integral_coefficient (vista : Vista) (anchor leaders : Nat)
    (row : Equation) (member : row∈anchorRows vista anchor leaders)
    (coefficient : Rat) (present : coefficient∈row.1.toList) : coefficient.den=1 := by
  unfold anchorRows at member
  rcases List.mem_append.mp member with flow | normalize
  · obtain ⟨old,_,rfl⟩ := List.mem_map.mp flow
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp present
    exact (rational_difference_labels (countFrom (vista.node i) old)
      (if (vista.node i).parent==some old then (vista.node i).degree else 0)).1
  · have equal : row=((levelNodes vista anchor |>.map
        (fun i=>if (vista.node i).leader then (1:Rat) else 0)).toArray,(leaders:Rat)) := by
      simpa only [List.mem_singleton] using normalize
    rw [equal] at present
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp present
    cases (vista.node i).leader <;> simp
theorem anchorRows_integral (vista : Vista) (anchor leaders width : Nat) :
    (∀ r i,(rowMatrix width (anchorRows vista anchor leaders) r i).den=1) ∧
    (∀ r,(rowRhs (anchorRows vista anchor leaders) r).den=1) := by
  constructor
  · intro r i
    unfold rowMatrix
    cases found : ((anchorRows vista anchor leaders).get r).1[i.val]? with
    | none => simp
    | some value =>
      simp only [Option.getD_some]
      exact anchorRows_integral_coefficient vista anchor leaders _ (List.get_mem _ r) value
        (Array.mem_toList_iff.mpr (Array.mem_of_getElem? found))
  · intro r
    exact (anchorRows_rhs vista anchor leaders _ (List.get_mem _ r)).1
end Counting.Executable
end
section
namespace Counting.StackMachine.AuditPropagation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
abbrev anchorLoop : Routine 35 := forEach 32 anchorItem
def anchorLoopStore (store : Store 35) (anchor start : Nat) (remaining : List Executable.Node)
    (values : List Nat) (weights : Array Nat) : Store 35 :=
  Function.update (Function.update (Function.update (Function.update store 32 []) 18
    (List.replicate (start+remaining.length) true)) 36
      (Encoding.sequence Encoding.natural (remainingValues anchor remaining values))) 35
        ((Encoding.array Encoding.natural).encode (assignScan anchor start remaining values weights))
theorem anchorLoop_executes (store : Store 35) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 37,r.val<17 → r≠1 → store r=[])
    (e19 : store 19=[]) (e21 : store 21=[]) (e31 : store 31=[])
    (nodes remaining : List Executable.Node) (start : Nat)
    (inside : start+remaining.length ≤ nodes.length)
    (matched : ∀ i (h : i<remaining.length),remaining[i]=nodes[start+i]'(by omega))
    (suffix : List Bool) (input : store 17=Encoding.sequence Encoding.node nodes++suffix)
    (indexCounter : store 18=List.replicate start true)
    (anchor : Nat) (query : store 30=anchor.bits)
    (weights : Array Nat) (sized : weights.size=nodes.length)
    (array : store 35=(Encoding.array Encoding.natural).encode weights)
    (values : List Nat) (source : store 36=Encoding.sequence Encoding.natural values)
    (bits : List Bool) (counter : store 32=bits) (countEq : bits.length=remaining.length) :
    ∃ time ≤ remaining.length*(9000*((store 17).length+(store 35).length+(store 36).length+
        anchor.size+start+remaining.length+1)^4+2)+1,
      Executes anchorLoop store time (anchorLoopStore store anchor start remaining values weights) := by
  induction remaining generalizing store start values weights bits with
  | nil =>
    have bitsEmpty : bits=[] := List.length_eq_zero_iff.mp countEq
    have empty : store 32=[] := counter.trans bitsEmpty
    obtain ⟨ran,halted⟩ := repeat_empty (32:Fin 37) anchorItem store empty
    have finish : anchorLoopStore store anchor start [] values weights=store := by
      simp only [anchorLoopStore,List.length_nil,Nat.add_zero,remainingValues,assignScan]
      rw [←source,←array,←indexCounter,←empty]
      simp only [Function.update_eq_self]
    exact ⟨1,by simp,⟨1,store⟩,ran,halted,finish.symm⟩
  | cons node remaining ih =>
    cases bits with
    | nil => simp at countEq
    | cons bit bits =>
      have indexBound : start<nodes.length := by simp only [List.length_cons] at inside;omega
      let index : Fin nodes.length := ⟨start,indexBound⟩
      have first : node=nodes[index] := by
        exact matched 0 (by simp)
      have restInside : start+1+remaining.length ≤ nodes.length := by
        simp only [List.length_cons] at inside;omega
      have restMatched (i : Nat) (h : i<remaining.length) :
          remaining[i]=nodes[start+1+i]'(by omega) := by
        have found := matched (i+1) (by simp only [List.length_cons];omega)
        simpa only [List.getElem_cons_succ,show start+(i+1)=start+1+i by omega] using found
      let consumed := Function.update store 32 bits
      have consumedWork (r : Fin 37) (small : r.val<17) (different : r≠1) : consumed r=[] := by
        have n32 : r≠32 := by intro same;subst r;norm_num at small
        simp [consumed,n32,work r small different]
      obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalt,bodyStore⟩ := anchorItem_executes consumed accepted tail
        (by simp [consumed,status]) consumedWork (by simp [consumed,e19]) (by simp [consumed,e21])
        (by simp [consumed,e31]) nodes index suffix (by simp [consumed,input])
        (by simp [consumed,index,indexCounter]) anchor (by simp [consumed,query]) weights
        (by rw [sized];exact indexBound) (by simp [consumed,array]) values (by simp [consumed,source])
      let nextValues := chosenValues node anchor values
      let nextWeights := chosenWeights node anchor weights start values
      let middle := Function.update (choiceStore consumed node anchor weights start values) 18
        (List.replicate (start+1) true)
      have bodyResult : finishBody.store=middle := by simpa only [index,←first] using bodyStore
      have middleWork (r : Fin 37) (small : r.val<17) (different : r≠1) : middle r=[] := by
        have n18 : r≠18 := by intro same;subst r;norm_num at small
        have n35 : r≠35 := by intro same;subst r;norm_num at small
        have n36 : r≠36 := by intro same;subst r;norm_num at small
        simp [middle,choiceStore,n18,n35,n36,consumedWork r small different]
      have tableSame : middle 17=store 17 := by simp [middle,choiceStore,consumed]
      have weightAt : middle 35=(Encoding.array Encoding.natural).encode nextWeights := by simp [middle,choiceStore,nextWeights]
      have valueAt : middle 36=Encoding.sequence Encoding.natural nextValues := by simp [middle,choiceStore,nextValues]
      obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalt,tailStore⟩ := ih middle
        (by simp [middle,choiceStore,consumed,status]) middleWork
        (by simp [middle,choiceStore,consumed,e19]) (by simp [middle,choiceStore,consumed,e21])
        (by simp [middle,choiceStore,consumed,e31]) (start+1) restInside restMatched
        (tableSame.trans input) (by simp [middle]) (by simp [middle,choiceStore,consumed,query])
        nextWeights (by simp [nextWeights,sized]) weightAt nextValues valueAt bits
        (by simp [middle,choiceStore,consumed]) (by simpa using countEq)
      have firstRun := repeat_iteration (32:Fin 37) anchorItem store bit bits counter bodyTime finishBody bodyRun bodyHalt
      have final : anchorLoopStore middle anchor (start+1) remaining nextValues nextWeights=
          anchorLoopStore store anchor start (node::remaining) values weights := by
        funext r
        by_cases r18 : r=18 <;> by_cases r32 : r=32 <;> by_cases r35 : r=35 <;> by_cases r36 : r=36 <;>
          simp [anchorLoopStore,middle,choiceStore,consumed,nextValues,nextWeights,
            remainingValues,assignScan_cons,r18,r32,r35,r36,Nat.add_comm,Nat.add_left_comm]
      refine ⟨bodyTime+2+tailTime,?_,finishTail,?_,tailHalt,tailStore.trans final⟩
      · have bodySource : consumed 17=store 17 := by simp [consumed]
        have bodyWeights : consumed 35=store 35 := by simp [consumed]
        have bodyValues : consumed 36=store 36 := by simp [consumed]
        rw [bodySource,bodyWeights,bodyValues] at bodyBound
        rw [tableSame] at tailBound
        have potential : (middle 35).length+(middle 36).length ≤ (store 35).length+(store 36).length := by
          rw [weightAt,valueAt,array,source]
          exact chosen_potential node anchor weights start values
        let size := (store 17).length+(store 35).length+(store 36).length+
          anchor.size+start+(node::remaining).length+1
        have bodyLimit : bodyTime ≤ 9000*size^4 := by
          apply bodyBound.trans
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [size,index];omega) 4)
        have tailLimit : tailTime ≤ remaining.length*(9000*size^4+2)+1 := by
          apply tailBound.trans
          apply Nat.add_le_add_right
          apply Nat.mul_le_mul_left
          apply Nat.add_le_add_right
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [size];simp only [List.length_cons];omega) 4)
        change bodyTime+2+tailTime ≤ (node::remaining).length*(9000*size^4+2)+1
        simp only [List.length_cons]
        nlinarith
      · rw [Machine.run_add,firstRun,Option.bind_some,bodyResult]
        exact tailRun
end Counting.StackMachine.AuditPropagation
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def supplyProductRoles : Fin 22 ↪ Fin 30:=
  ⟨![24,27,28,4,5,6,7,8,9,10,11,12,13,26,0,22,2,25,29,14,15,16],by decide⟩
def supplyFieldsSum : Routine 28:=mapRegisters supplyProductRoles selectedProduct
def supplyContribution (node : Executable.Node) (target old value : Nat) : Nat:=
  if node.level=target ∧ node.parent=some old then value*node.degree else 0
theorem supplyFieldsSum_executes (store : Store 28) (node : Executable.Node)
    (target old value total : Nat)
    (level : store 0=node.level.bits) (parent : store 2=(DagValidation.parentCode node).bits)
    (targetInput : store 22=target.bits) (oldInput : store 25=(old+1).bits)
    (weight : store 24=value.bits) (degree : store 27=node.degree.bits) (accumulator : store 26=total.bits)
    (work : ∀ r : Fin 30,4 ≤ r.val → r.val<17 → store r=[])
    (e28 : store 28=[]) (e29 : store 29=[]) :
    ∃ time ≤ 84000*(value.size+node.degree.size+total.size+node.level.size+target.size+
        (DagValidation.parentCode node).size+(old+1).size+1)^3,
      Executes supplyFieldsSum store time
        (Function.update store 26 (total+supplyContribution node target old value).bits):=by
  let original : Store 20:=store ∘ supplyProductRoles
  have empty (r : Fin 22) (member : (2 ≤ r.val ∧ r.val<13) ∨ 18 ≤ r.val) : original r=[]:=by
    fin_cases r
    all_goals try norm_num at member
    all_goals simp [original,supplyProductRoles,work,e28,e29]
  obtain ⟨time,bound,ran⟩:=selectedProduct_executes original empty
  have first : original 0=value.bits:=by simp [original,supplyProductRoles,weight]
  have second : original 1=node.degree.bits:=by simp [original,supplyProductRoles,degree]
  have totalAt : original 13=total.bits:=by simp [original,supplyProductRoles,accumulator]
  have levelAt : original 14=node.level.bits:=by simp [original,supplyProductRoles,level]
  have targetAt : original 15=target.bits:=by simp [original,supplyProductRoles,targetInput]
  have parentAt : original 16=(DagValidation.parentCode node).bits:=by simp [original,supplyProductRoles,parent]
  have oldAt : original 17=(old+1).bits:=by simp [original,supplyProductRoles,oldInput]
  rw [first,second,totalAt,levelAt,targetAt,parentAt,oldAt] at bound
  simp only [Encoding.bits_length] at bound
  have condition : selectedProductCondition original=decide (node.level=target ∧ node.parent=some old):=by
    apply Bool.eq_iff_iff.mpr
    simp only [selectedProductCondition,levelAt,targetAt,parentAt,oldAt,Encoding.bits_injective.eq_iff,
      Bool.and_eq_true,decide_eq_true_eq,parentCode_succ_iff]
  rw [condition,first,second,totalAt,Encoding.value_bits,Encoding.value_bits,Encoding.value_bits] at ran
  have final : (if decide (node.level=target ∧ node.parent=some old) then
      Function.update original 13 (total+value*node.degree).bits else original)=
      Function.update original 13 (total+supplyContribution node target old value).bits:=by
    by_cases selected : node.level=target ∧ node.parent=some old
    · simp [selected,supplyContribution]
    · simp [selected,supplyContribution,←totalAt]
  rw [final] at ran
  refine ⟨time,bound,?_⟩
  apply relocate_executes_frame selectedProduct supplyProductRoles store _ original
    (Function.update original 13 (total+supplyContribution node target old value).bits) time rfl _ _ ran
  · intro r
    fin_cases r <;> simp [original,supplyProductRoles]
  · intro r outside
    have n26 : r≠26:=by intro same;subst r;exact outside 13 rfl
    simp [n26]
end Counting.StackMachine.RealizabilityCheck
end


