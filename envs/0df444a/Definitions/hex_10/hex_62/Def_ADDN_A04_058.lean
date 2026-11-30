-- Prove2me | Definitions.hex_10.hex_62.Def_ADDN_A04_058
-- name    : ADDN_A04_058
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:09:37.330791+00:00
-- url     : https://prove2.me/theorems/10627831-53db-5e72-b2ce-e3574e43fffd
-- title:
--   ADDN library part A04_058
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.ExecutableRefinementCorrectness`, `Counting.ExecutableRefinementPhysical`, `Counting.MachineCountingRuntimeInput`, `Counting.ExecutableRefinementCoreCorrectness`, `Counting.ExecutableRefinementCorePhysical`, `Counting.MachineCountingRuntimeRuns`, `Counting.MachineCountingRuntimeSemantics`, `Counting.NetworkVistaSenderItem`, `Counting.NetworkVistaSenderStore`, `Counting.NetworkVistaSenderLoop`, `Counting.NetworkVistaSenderBounds`, `Counting.NetworkVistaCollect`, `Counting.NetworkVistaCollectHeader`, `Counting.NetworkVistaCollectArrays`, `Counting.NetworkVistaCollectPreserving`, `Counting.NetworkVistaCollectActual`, `Counting.NetworkVistaReceiverBounds` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A03_033`, `Definitions.Def_ADDN_A03_043`, `Definitions.Def_ADDN_A03_054`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_22.hex_bd.Def_ADDN_A03_033
import Definitions.hex_f3.hex_17.Def_ADDN_A03_043
import Definitions.hex_43.hex_a5.Def_ADDN_A03_054

section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
open Counting.TimingProtocol
variable {V : Type} [Fintype V]
variable (G : Nat → V → V → Nat) (leader : V → Bool)
theorem executable_before (ell : Nat) (network : Counting.Admissible ell G leader) :
    ∀ depth, depth < optimizedTime (Fintype.card V) ell → ∀ receiver,
      ∃ state, StateRep ell depth (Counting.history G leader depth receiver) state ∧
        state.output = none ∧ executableProtocol.trace ell G leader depth receiver = .active state := by
  intro depth
  induction depth with
  | zero =>
      intro _ receiver
      exact ⟨initialState ell (leader receiver), initialState_rep ell (leader receiver), rfl, rfl⟩
  | succ depth ih =>
      intro before receiver
      have previous := ih (by omega)
      choose states represented active trace using previous
      obtain ⟨next, rep, output, step⟩ := executable_trace_step G leader ell depth network.positive
        states represented active trace receiver
      have none := optimizedDecision_before G leader ell (depth + 1) receiver network before
      rw [none] at output
      exact ⟨next, rep, output, by simpa only [output] using step⟩
theorem executable_at_stop (ell : Nat) (network : Counting.Admissible ell G leader) (receiver : V) :
    ∃ state, StateRep ell (optimizedTime (Fintype.card V) ell)
        (Counting.history G leader (optimizedTime (Fintype.card V) ell) receiver) state ∧
      state.output = some (Fintype.card V) ∧
      executableProtocol.trace ell G leader (optimizedTime (Fintype.card V) ell) receiver =
        .halted state (Fintype.card V) := by
  have positive := optimizedTime_positive G leader ell network
  obtain ⟨depth, stop⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  have previous := executable_before G leader ell network depth (by omega)
  choose states represented active trace using previous
  obtain ⟨next, rep, output, step⟩ := executable_trace_step G leader ell depth network.positive
    states represented active trace receiver
  have atStop := optimizedDecision_at G leader ell receiver network
  rw [stop] at atStop
  rw [atStop] at output
  rw [stop]
  exact ⟨next, rep, output, by simpa only [output] using step⟩
theorem executable_simultaneous (ell : Nat) (network : Counting.Admissible ell G leader) :
    (∀ depth, depth < optimizedTime (Fintype.card V) ell → ∀ receiver,
      ∃ state, StateRep ell depth (Counting.history G leader depth receiver) state ∧
        state.output = none ∧ executableProtocol.trace ell G leader depth receiver = .active state) ∧
    (∀ receiver, ∃ state,
      StateRep ell (optimizedTime (Fintype.card V) ell)
        (Counting.history G leader (optimizedTime (Fintype.card V) ell) receiver) state ∧
      state.output = some (Fintype.card V) ∧
      executableProtocol.trace ell G leader (optimizedTime (Fintype.card V) ell) receiver =
        .halted state (Fintype.card V)) :=
  ⟨executable_before G leader ell network, executable_at_stop G leader ell network⟩
theorem executable_halted_silent_forever (ell : Nat) (network : Counting.Admissible ell G leader)
    (delay : Nat) (receiver : V) :
    ∃ state,
      executableProtocol.trace ell G leader (optimizedTime (Fintype.card V) ell + delay) receiver =
        .halted state (Fintype.card V) ∧
      (executableProtocol.trace ell G leader (optimizedTime (Fintype.card V) ell + delay) receiver).message = none := by
  obtain ⟨state, _, _, stopped⟩ := executable_at_stop G leader ell network receiver
  have forever := executableProtocol.halted_forever ell G leader _ receiver state _ stopped delay
  exact ⟨state, forever, by rw [forever]; rfl⟩
theorem executable_solves_counting : executableProtocol.SolvesCounting := by
  intro W _ ell graphs labels network
  refine ⟨?_, ⟨optimizedTime (Fintype.card W) ell, ?_⟩⟩
  · intro depth receiver state output halted
    by_cases before : depth < optimizedTime (Fintype.card W) ell
    · obtain ⟨_, _, _, active⟩ := executable_before graphs labels ell network depth before receiver
      rw [active] at halted
      cases halted
    · obtain ⟨delay, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt before)
      obtain ⟨_, forever, _⟩ := executable_halted_silent_forever graphs labels ell network delay receiver
      rw [forever] at halted
      cases halted
      rfl
  · intro receiver
    obtain ⟨state, _, _, stopped⟩ := executable_at_stop graphs labels ell network receiver
    exact ⟨state, stopped⟩
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
open scoped BigOperators
theorem binary_update_physical {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell depth : Nat) (positive : 0 < ell)
    (states : V → LocalState)
    (represented : ∀ x, StateRep ell depth (Counting.history G leader depth x) (states x))
    (active : ∀ x, (states x).output = none) (receiver : V) :
    ∃ next, advance? (states receiver)
        (physicalBundles (G (depth + 1)) (fun sender => (states sender).vista) receiver)
        (∑ sender, G (depth + 1) receiver sender) = some next ∧
      StateRep ell (depth + 1) (Counting.history G leader (depth + 1) receiver) next ∧
      next.output = Counting.TimingProtocol.optimizedDecision ell (depth + 1)
        (Counting.history G leader (depth + 1) receiver) := by
  obtain ⟨vista, updated, vistaValid, level, history⟩ := physical_vista_update G leader depth
    (fun sender => (states sender).vista) (fun sender => (represented sender).valid)
    (fun sender => (represented sender).level) (fun sender => (represented sender).history) receiver
  have output := scheduledOutput_history ell positive vista vistaValid (depth + 1)
    (Counting.history G leader (depth + 1) receiver) level history
  let next : LocalState := { (states receiver) with
    vista := vista
    output := Counting.TimingProtocol.optimizedDecision ell (depth + 1)
      (Counting.history G leader (depth + 1) receiver) }
  refine ⟨next, ?_, ⟨(represented receiver).leaderCount, vistaValid, level, history⟩, rfl⟩
  rw [advance_active_of_update _ _ _ vista (active receiver)
    (by rw [(represented receiver).leaderCount]; exact positive) updated,
    (represented receiver).leaderCount, output]
  simp only [next, (represented receiver).leaderCount]
noncomputable def activePhysicalBundles {V : Type} [Fintype V] (edge : V → V → Nat)
    (states : V → LocalState) (receiver : V) : List (Vista × Nat) :=
  senderBundles (Finset.univ.toList.filter (fun sender => (states sender).output.isNone))
    edge (fun sender => (states sender).vista) receiver
theorem activePhysicalBundles_of_active {V : Type} [Fintype V] (edge : V → V → Nat)
    (states : V → LocalState) (active : ∀ sender, (states sender).output = none) (receiver : V) :
    activePhysicalBundles edge states receiver = physicalBundles edge (fun sender => (states sender).vista) receiver := by
  simp [activePhysicalBundles, physicalBundles, active]
noncomputable def binaryNetworkRun {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell : Nat) : Nat → V → LocalState
  | 0, receiver => initialState ell (leader receiver)
  | depth + 1, receiver =>
      let previous := binaryNetworkRun G leader ell depth
      (advance? (previous receiver) (activePhysicalBundles (G (depth + 1)) previous receiver)
        (∑ sender, G (depth + 1) receiver sender)).getD (previous receiver)
theorem binary_network_before {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell : Nat)
    (network : Counting.Admissible ell G leader) (depth : Nat)
    (before : depth < Counting.TimingProtocol.optimizedTime (Fintype.card V) ell) (receiver : V) :
    StateRep ell depth (Counting.history G leader depth receiver) (binaryNetworkRun G leader ell depth receiver) ∧
      (binaryNetworkRun G leader ell depth receiver).output = none := by
  induction depth generalizing receiver with
  | zero => exact ⟨initialState_rep ell (leader receiver), rfl⟩
  | succ depth ih =>
      have earlier : depth < Counting.TimingProtocol.optimizedTime (Fintype.card V) ell := by omega
      have represented := fun sender => (ih earlier sender).1
      have active := fun sender => (ih earlier sender).2
      obtain ⟨next, updated, rep, output⟩ := binary_update_physical G leader ell depth network.positive
        (binaryNetworkRun G leader ell depth) represented active receiver
      rw [Counting.TimingProtocol.optimizedDecision_before G leader ell (depth + 1) receiver network before] at output
      simpa only [binaryNetworkRun, activePhysicalBundles_of_active _ _ active, updated, Option.getD_some]
        using And.intro rep output
theorem binary_network_at_stop {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell : Nat)
    (network : Counting.Admissible ell G leader) (receiver : V) :
    StateRep ell (Counting.TimingProtocol.optimizedTime (Fintype.card V) ell)
        (Counting.history G leader (Counting.TimingProtocol.optimizedTime (Fintype.card V) ell) receiver)
        (binaryNetworkRun G leader ell (Counting.TimingProtocol.optimizedTime (Fintype.card V) ell) receiver) ∧
      (binaryNetworkRun G leader ell (Counting.TimingProtocol.optimizedTime (Fintype.card V) ell) receiver).output =
        some (Fintype.card V) := by
  have positive := Counting.TimingProtocol.optimizedTime_positive G leader ell network
  obtain ⟨depth, stop⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  have previous := binary_network_before G leader ell network depth (by omega)
  have represented := fun sender => (previous sender).1
  have active := fun sender => (previous sender).2
  obtain ⟨next, updated, rep, output⟩ := binary_update_physical G leader ell depth network.positive
    (binaryNetworkRun G leader ell depth) represented active receiver
  have atStop := Counting.TimingProtocol.optimizedDecision_at G leader ell receiver network
  rw [stop] at atStop
  rw [atStop] at output
  rw [stop]
  simpa only [binaryNetworkRun, activePhysicalBundles_of_active _ _ active, updated, Option.getD_some]
    using And.intro rep output
theorem binary_network_frozen {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell : Nat)
    (network : Counting.Admissible ell G leader) (delay : Nat) (receiver : V) :
    binaryNetworkRun G leader ell (Counting.TimingProtocol.optimizedTime (Fintype.card V) ell + delay) receiver =
      binaryNetworkRun G leader ell (Counting.TimingProtocol.optimizedTime (Fintype.card V) ell) receiver := by
  induction delay with
  | zero => rfl
  | succ delay ih =>
      rw [Nat.add_succ, binaryNetworkRun, ih]
      have halted := (binary_network_at_stop G leader ell network receiver).2
      rw [advance_halted _ _ _ (by simp [halted]), Option.getD_some]
theorem binary_network_step_total {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell : Nat)
    (network : Counting.Admissible ell G leader) (depth : Nat) (receiver : V) :
    ∃ next, advance? (binaryNetworkRun G leader ell depth receiver)
      (activePhysicalBundles (G (depth + 1)) (binaryNetworkRun G leader ell depth) receiver)
      (∑ sender, G (depth + 1) receiver sender) = some next := by
  by_cases before : depth < Counting.TimingProtocol.optimizedTime (Fintype.card V) ell
  · have previous := binary_network_before G leader ell network depth before
    have active := fun sender => (previous sender).2
    obtain ⟨next, updated, _, _⟩ := binary_update_physical G leader ell depth network.positive
      (binaryNetworkRun G leader ell depth) (fun sender => (previous sender).1) active receiver
    exact ⟨next, by simpa only [activePhysicalBundles_of_active _ _ active] using updated⟩
  · obtain ⟨delay, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt before)
    refine ⟨_, advance_halted _ _ _ ?_⟩
    rw [binary_network_frozen G leader ell network delay receiver,
      (binary_network_at_stop G leader ell network receiver).2]
    rfl
theorem binary_network_silent_after {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell : Nat)
    (network : Counting.Admissible ell G leader) (delay : Nat) (receiver : V) :
    activePhysicalBundles (G (Counting.TimingProtocol.optimizedTime (Fintype.card V) ell + delay + 1))
      (binaryNetworkRun G leader ell (Counting.TimingProtocol.optimizedTime (Fintype.card V) ell + delay)) receiver = [] := by
  have halted : ∀ sender,
      (binaryNetworkRun G leader ell (Counting.TimingProtocol.optimizedTime (Fintype.card V) ell + delay) sender).output =
        some (Fintype.card V) := by
    intro sender
    rw [binary_network_frozen G leader ell network delay sender]
    exact (binary_network_at_stop G leader ell network sender).2
  simp only [activePhysicalBundles, halted, Option.isNone_some, List.filter_false, senderBundles, List.filterMap_nil]
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.ProtocolAdvance
open Executable
open scoped BigOperators
set_option maxHeartbeats 2400000
theorem vistaBudget_horizon (n depth bits : Nat) (horizon : depth ≤ 2*n) :
    ((depth+1)*n)*(8*(depth+(depth+1)*n+bits+n+1)+9+
      n*(4*(depth+(depth+1)*n+bits+n+1)+2))+2 ≤ 400*(n+bits+1)^5 := by
  let N := n+bits+1
  have positive : 1 ≤ N := by dsimp [N];omega
  have pop : n ≤ N := by dsimp [N];omega
  have labels : bits ≤ N := by dsimp [N];omega
  have time : depth ≤ 2*N := by omega
  have linear2 : N ≤ N^2 := Nat.le_self_pow (by decide) _
  have one2 : 1 ≤ N^2 := one_le_pow₀ positive
  have count : (depth+1)*n ≤ 3*N^2 := by
    have a : depth+1 ≤ 3*N := by omega
    have product := Nat.mul_le_mul a pop
    nlinarith only [product]
  have fields : depth+(depth+1)*n+bits+n+1 ≤ 8*N^2 := by omega
  have factor : 4*(depth+(depth+1)*n+bits+n+1)+2 ≤ 34*N^2 := by omega
  have scale := Nat.mul_le_mul pop factor
  have scale' : n*(4*(depth+(depth+1)*n+bits+n+1)+2) ≤ 34*N^3 := by
    convert scale using 1; ring
  have two3 : N^2 ≤ N^3 := Nat.pow_le_pow_right positive (by decide)
  have one3 : 1 ≤ N^3 := one_le_pow₀ positive
  have inner : 8*(depth+(depth+1)*n+bits+n+1)+9+
      n*(4*(depth+(depth+1)*n+bits+n+1)+2) ≤ 107*N^3 := by omega
  have total := Nat.mul_le_mul count inner
  have total' : ((depth+1)*n)*(8*(depth+(depth+1)*n+bits+n+1)+9+
      n*(4*(depth+(depth+1)*n+bits+n+1)+2)) ≤ 321*N^5 := by
    convert total using 1; ring
  have one5 : 1 ≤ N^5 := one_le_pow₀ positive
  change _ ≤ 400*N^5
  omega
theorem physical_vista_horizon {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell depth M : Nat)
    (states : V → LocalState)
    (represented : ∀ x,StateRep ell depth (Counting.history G leader depth x) (states x))
    (horizon : depth ≤ 2*Fintype.card V)
    (mass : ∀ r,0 < r → r ≤ depth → arcMass G r ≤ M) (observer : V) :
    (Encoding.vista.encode (states observer).vista).length ≤ 400*(Fintype.card V+M.size+1)^5 := by
  have size := Encoding.physical_vista_encoding_length G leader depth observer (states observer).vista
    (represented observer).valid (represented observer).level (represented observer).history M mass
  exact size.trans (vistaBudget_horizon _ _ _ horizon)
theorem physicalBundles_length_le {V : Type} [Fintype V] (edge : V → V → Nat)
    (views : V → Vista) (receiver : V) :
    (physicalBundles edge views receiver).length ≤ Fintype.card V := by
  unfold physicalBundles senderBundles
  exact (List.length_filterMap_le _ _).trans_eq (by simp)
theorem bundle_count_le_arcMass {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (round : Nat) (sender receiver : V) :
    G round sender receiver ≤ arcMass G round := by
  have one : G round sender receiver ≤ ∑ other,G round sender other :=
    Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_univ receiver)
  exact one.trans (outgoing_le_arcMass G round sender)
theorem physical_messages_horizon {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell depth M : Nat)
    (states : V → LocalState)
    (represented : ∀ x,StateRep ell depth (Counting.history G leader depth x) (states x))
    (horizon : depth ≤ 2*Fintype.card V)
    (mass : ∀ r,0 < r → r ≤ depth+1 → arcMass G r ≤ M) (receiver : V) :
    (messagesCodec.encode (physicalBundles (G (depth+1)) (fun x=>(states x).vista) receiver)).length ≤
      406*(Fintype.card V+M.size+1)^6 := by
  let N := Fintype.card V+M.size+1
  let messages := physicalBundles (G (depth+1)) (fun x=>(states x).vista) receiver
  have positive : 1 ≤ N := by dsimp [N];omega
  have nBound : Fintype.card V ≤ N := by dsimp [N];omega
  have bitsBound : M.size ≤ N := by dsimp [N];omega
  have count : messages.length ≤ N := (physicalBundles_length_le _ _ _).trans nBound
  have countBits : messages.length.size ≤ N := (Nat.size_le.mpr Nat.lt_two_pow_self).trans count
  have linear : N ≤ N^5 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ N^5 := one_le_pow₀ positive
  have each (message : Vista×Nat) (member : message∈messages) :
      ((Encoding.product Encoding.vista Encoding.natural).encode message).length ≤ 403*N^5 := by
    obtain ⟨sender,_,_,same⟩ := mem_senderBundles _ _ _ _ message member
    subst message
    have view := physical_vista_horizon G leader ell depth M states represented horizon
      (fun r pos within=>mass r pos (by omega)) sender
    have countBound := (bundle_count_le_arcMass G (depth+1) sender receiver).trans
      (mass (depth+1) (by omega) le_rfl)
    have size := Nat.size_le_size countBound
    simp only [Encoding.product,List.length_append,Encoding.natural_length]
    change (Encoding.vista.encode (states sender).vista).length ≤ 400*N^5 at view
    omega
  have payload := List.sum_le_sum (l:=messages)
    (f:=fun message=>((Encoding.product Encoding.vista Encoding.natural).encode message).length)
    (g:=fun _=>403*N^5) each
  simp only [List.map_const',List.sum_replicate,smul_eq_mul] at payload
  have scaled := Nat.mul_le_mul_right (403*N^5) count
  have power : N*(403*N^5)=403*N^6 := by ring
  rw [power] at scaled
  have linear6 : N ≤ N^6 := Nat.le_self_pow (by decide) _
  have one6 : 1 ≤ N^6 := one_le_pow₀ positive
  change ((Encoding.list (Encoding.product Encoding.vista Encoding.natural)).encode messages).length ≤ 406*N^6
  rw [Encoding.list_length]
  omega
theorem physical_inputWord_horizon {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell depth M : Nat)
    (states : V → LocalState)
    (represented : ∀ x,StateRep ell depth (Counting.history G leader depth x) (states x))
    (receiver : V) (active : (states receiver).output=none)
    (leaderBound : ell ≤ Fintype.card V) (horizon : depth ≤ 2*Fintype.card V)
    (mass : ∀ r,0 < r → r ≤ depth+1 → arcMass G r ≤ M) :
    (inputWord (states receiver)
      (physicalBundles (G (depth+1)) (fun x=>(states x).vista) receiver)
      (∑ sender,G (depth+1) receiver sender)).length+1 ≤
      4000*(Fintype.card V+M.size+1)^6 := by
  let N := Fintype.card V+M.size+1
  have positive : 1 ≤ N := by dsimp [N];omega
  have nBound : Fintype.card V ≤ N := by dsimp [N];omega
  have bitsBound : M.size ≤ N := by dsimp [N];omega
  have view := physical_vista_horizon G leader ell depth M states represented horizon
    (fun r pos within=>mass r pos (by omega)) receiver
  have messages := physical_messages_horizon G leader ell depth M states represented horizon mass receiver
  have degree := Nat.size_le_size ((outgoing_le_arcMass G (depth+1) receiver).trans (mass (depth+1) (by omega) le_rfl))
  have leaders : (states receiver).leaders.size ≤ N := by
    rw [(represented receiver).leaderCount]
    exact (Nat.size_le.mpr Nat.lt_two_pow_self).trans (leaderBound.trans nBound)
  have linear : N ≤ N^6 := Nat.le_self_pow (by decide) _
  have p5 : N^5 ≤ N^6 := Nat.pow_le_pow_right positive (by decide)
  have one : 1 ≤ N^6 := one_le_pow₀ positive
  rw [inputWord_fields,active]
  simp only [List.length_append,Encoding.frame_length,Encoding.natural_length,Encoding.optional,
    List.length_singleton]
  change (Encoding.vista.encode (states receiver).vista).length ≤ 400*N^5 at view
  change (messagesCodec.encode _).length ≤ 406*N^6 at messages
  change _ ≤ 4000*N^6
  have lifted := view.trans (Nat.mul_le_mul_left 400 p5)
  omega
end Counting.StackMachine.ProtocolAdvance
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
open Counting.TimingProtocol
variable {V : Type} [Fintype V]
variable (G : Nat → V → V → Nat) (leader : V → Bool)
theorem executableCore_before (ell : Nat) (network : Counting.Admissible ell G leader) :
    ∀ depth, depth < (2 * Fintype.card V - 1) → ∀ receiver,
      ∃ state, StateRep ell depth (Counting.history G leader depth receiver) state ∧
        state.output = none ∧ executableCoreProtocol.trace ell G leader depth receiver = .active state := by
  intro depth
  induction depth with
  | zero =>
      intro _ receiver
      exact ⟨initialState ell (leader receiver), initialState_rep ell (leader receiver), rfl, rfl⟩
  | succ depth ih =>
      intro before receiver
      have previous := ih (by omega)
      choose states represented active trace using previous
      obtain ⟨next, rep, output, step⟩ := core_trace_step G leader ell depth network.positive
        states represented active trace receiver
      have none := coreDecision_before G leader ell (depth + 1) receiver network before
      rw [none] at output
      exact ⟨next, rep, output, by simpa only [output] using step⟩
theorem executableCore_at_stop (ell : Nat) (network : Counting.Admissible ell G leader) (receiver : V) :
    ∃ state, StateRep ell ((2 * Fintype.card V - 1))
        (Counting.history G leader ((2 * Fintype.card V - 1)) receiver) state ∧
      state.output = some (Fintype.card V) ∧
      executableCoreProtocol.trace ell G leader ((2 * Fintype.card V - 1)) receiver =
        .halted state (Fintype.card V) := by
  have population : 0 < Fintype.card V := lt_of_lt_of_le network.positive network.leaderCount_le_card
  have positive : 0 < 2 * Fintype.card V - 1 := by omega
  obtain ⟨depth, stop⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  have previous := executableCore_before G leader ell network depth (by omega)
  choose states represented active trace using previous
  obtain ⟨next, rep, output, step⟩ := core_trace_step G leader ell depth network.positive
    states represented active trace receiver
  have atStop := coreDecision_at G leader ell receiver network
  rw [stop] at atStop
  rw [atStop] at output
  rw [stop]
  exact ⟨next, rep, output, by simpa only [output] using step⟩
theorem executableCore_simultaneous (ell : Nat) (network : Counting.Admissible ell G leader) :
    (∀ depth, depth < (2 * Fintype.card V - 1) → ∀ receiver,
      ∃ state, StateRep ell depth (Counting.history G leader depth receiver) state ∧
        state.output = none ∧ executableCoreProtocol.trace ell G leader depth receiver = .active state) ∧
    (∀ receiver, ∃ state,
      StateRep ell ((2 * Fintype.card V - 1))
        (Counting.history G leader ((2 * Fintype.card V - 1)) receiver) state ∧
      state.output = some (Fintype.card V) ∧
      executableCoreProtocol.trace ell G leader ((2 * Fintype.card V - 1)) receiver =
        .halted state (Fintype.card V)) :=
  ⟨executableCore_before G leader ell network, executableCore_at_stop G leader ell network⟩
theorem executableCore_halted_silent_forever (ell : Nat) (network : Counting.Admissible ell G leader)
    (delay : Nat) (receiver : V) :
    ∃ state,
      executableCoreProtocol.trace ell G leader ((2 * Fintype.card V - 1) + delay) receiver =
        .halted state (Fintype.card V) ∧
      (executableCoreProtocol.trace ell G leader ((2 * Fintype.card V - 1) + delay) receiver).message = none := by
  obtain ⟨state, _, _, stopped⟩ := executableCore_at_stop G leader ell network receiver
  have forever := executableCoreProtocol.halted_forever ell G leader _ receiver state _ stopped delay
  exact ⟨state, forever, by rw [forever]; rfl⟩
theorem executableCore_solves_counting : executableCoreProtocol.SolvesCounting := by
  intro W _ ell graphs labels network
  refine ⟨?_, ⟨(2 * Fintype.card W - 1), ?_⟩⟩
  · intro depth receiver state output halted
    by_cases before : depth < (2 * Fintype.card W - 1)
    · obtain ⟨_, _, _, active⟩ := executableCore_before graphs labels ell network depth before receiver
      rw [active] at halted
      cases halted
    · obtain ⟨delay, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt before)
      obtain ⟨_, forever, _⟩ := executableCore_halted_silent_forever graphs labels ell network delay receiver
      rw [forever] at halted
      cases halted
      rfl
  · intro receiver
    obtain ⟨state, _, _, stopped⟩ := executableCore_at_stop graphs labels ell network receiver
    exact ⟨state, stopped⟩
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
open scoped BigOperators
theorem binary_core_update_physical {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell depth : Nat) (positive : 0 < ell)
    (states : V → LocalState)
    (represented : ∀ x, StateRep ell depth (Counting.history G leader depth x) (states x))
    (active : ∀ x, (states x).output = none) (receiver : V) :
    ∃ next, advanceCore? (states receiver)
        (physicalBundles (G (depth + 1)) (fun sender => (states sender).vista) receiver)
        (∑ sender, G (depth + 1) receiver sender) = some next ∧
      StateRep ell (depth + 1) (Counting.history G leader (depth + 1) receiver) next ∧
      next.output = Counting.TimingProtocol.coreDecision ell (depth + 1)
        (Counting.history G leader (depth + 1) receiver) := by
  obtain ⟨vista, updated, vistaValid, level, history⟩ := physical_vista_update G leader depth
    (fun sender => (states sender).vista) (fun sender => (represented sender).valid)
    (fun sender => (represented sender).level) (fun sender => (represented sender).history) receiver
  have output := coreScheduledOutput_history ell vista vistaValid (depth + 1)
    (Counting.history G leader (depth + 1) receiver) level history
  let next : LocalState := { (states receiver) with
    vista := vista
    output := Counting.TimingProtocol.coreDecision ell (depth + 1)
      (Counting.history G leader (depth + 1) receiver) }
  refine ⟨next, ?_, ⟨(represented receiver).leaderCount, vistaValid, level, history⟩, rfl⟩
  rw [advanceCore_active_of_update _ _ _ vista (active receiver)
    (by rw [(represented receiver).leaderCount]; exact positive) updated,
    (represented receiver).leaderCount, output]
  simp only [next, (represented receiver).leaderCount]
noncomputable def binaryCoreNetworkRun {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell : Nat) : Nat → V → LocalState
  | 0, receiver => initialState ell (leader receiver)
  | depth + 1, receiver =>
      let previous := binaryCoreNetworkRun G leader ell depth
      (advanceCore? (previous receiver) (activePhysicalBundles (G (depth + 1)) previous receiver)
        (∑ sender, G (depth + 1) receiver sender)).getD (previous receiver)
theorem binary_core_network_before {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell : Nat)
    (network : Counting.Admissible ell G leader) (depth : Nat)
    (before : depth < (2 * Fintype.card V - 1)) (receiver : V) :
    StateRep ell depth (Counting.history G leader depth receiver) (binaryCoreNetworkRun G leader ell depth receiver) ∧
      (binaryCoreNetworkRun G leader ell depth receiver).output = none := by
  induction depth generalizing receiver with
  | zero => exact ⟨initialState_rep ell (leader receiver), rfl⟩
  | succ depth ih =>
      have earlier : depth < (2 * Fintype.card V - 1) := by omega
      have represented := fun sender => (ih earlier sender).1
      have active := fun sender => (ih earlier sender).2
      obtain ⟨next, updated, rep, output⟩ := binary_core_update_physical G leader ell depth network.positive
        (binaryCoreNetworkRun G leader ell depth) represented active receiver
      rw [Counting.TimingProtocol.coreDecision_before G leader ell (depth + 1) receiver network before] at output
      simpa only [binaryCoreNetworkRun, activePhysicalBundles_of_active _ _ active, updated, Option.getD_some]
        using And.intro rep output
theorem binary_core_network_at_stop {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell : Nat)
    (network : Counting.Admissible ell G leader) (receiver : V) :
    StateRep ell ((2 * Fintype.card V - 1))
        (Counting.history G leader ((2 * Fintype.card V - 1)) receiver)
        (binaryCoreNetworkRun G leader ell ((2 * Fintype.card V - 1)) receiver) ∧
      (binaryCoreNetworkRun G leader ell ((2 * Fintype.card V - 1)) receiver).output =
        some (Fintype.card V) := by
  have population : 0 < Fintype.card V := lt_of_lt_of_le network.positive network.leaderCount_le_card
  have positive : 0 < 2 * Fintype.card V - 1 := by omega
  obtain ⟨depth, stop⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt positive)
  have previous := binary_core_network_before G leader ell network depth (by omega)
  have represented := fun sender => (previous sender).1
  have active := fun sender => (previous sender).2
  obtain ⟨next, updated, rep, output⟩ := binary_core_update_physical G leader ell depth network.positive
    (binaryCoreNetworkRun G leader ell depth) represented active receiver
  have atStop := Counting.TimingProtocol.coreDecision_at G leader ell receiver network
  rw [stop] at atStop
  rw [atStop] at output
  rw [stop]
  simpa only [binaryCoreNetworkRun, activePhysicalBundles_of_active _ _ active, updated, Option.getD_some]
    using And.intro rep output
theorem binary_core_network_frozen {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell : Nat)
    (network : Counting.Admissible ell G leader) (delay : Nat) (receiver : V) :
    binaryCoreNetworkRun G leader ell ((2 * Fintype.card V - 1) + delay) receiver =
      binaryCoreNetworkRun G leader ell ((2 * Fintype.card V - 1)) receiver := by
  induction delay with
  | zero => rfl
  | succ delay ih =>
      rw [Nat.add_succ, binaryCoreNetworkRun, ih]
      have halted := (binary_core_network_at_stop G leader ell network receiver).2
      rw [advanceCore_halted _ _ _ (by simp [halted]), Option.getD_some]
theorem binary_core_network_step_total {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell : Nat)
    (network : Counting.Admissible ell G leader) (depth : Nat) (receiver : V) :
    ∃ next, advanceCore? (binaryCoreNetworkRun G leader ell depth receiver)
      (activePhysicalBundles (G (depth + 1)) (binaryCoreNetworkRun G leader ell depth) receiver)
      (∑ sender, G (depth + 1) receiver sender) = some next := by
  by_cases before : depth < (2 * Fintype.card V - 1)
  · have previous := binary_core_network_before G leader ell network depth before
    have active := fun sender => (previous sender).2
    obtain ⟨next, updated, _, _⟩ := binary_core_update_physical G leader ell depth network.positive
      (binaryCoreNetworkRun G leader ell depth) (fun sender => (previous sender).1) active receiver
    exact ⟨next, by simpa only [activePhysicalBundles_of_active _ _ active] using updated⟩
  · obtain ⟨delay, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt before)
    refine ⟨_, advanceCore_halted _ _ _ ?_⟩
    rw [binary_core_network_frozen G leader ell network delay receiver,
      (binary_core_network_at_stop G leader ell network receiver).2]
    rfl
theorem binary_core_network_silent_after {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell : Nat)
    (network : Counting.Admissible ell G leader) (delay : Nat) (receiver : V) :
    activePhysicalBundles (G ((2 * Fintype.card V - 1) + delay + 1))
      (binaryCoreNetworkRun G leader ell ((2 * Fintype.card V - 1) + delay)) receiver = [] := by
  have halted : ∀ sender,
      (binaryCoreNetworkRun G leader ell ((2 * Fintype.card V - 1) + delay) sender).output =
        some (Fintype.card V) := by
    intro sender
    rw [binary_core_network_frozen G leader ell network delay sender]
    exact (binary_core_network_at_stop G leader ell network sender).2
  simp only [activePhysicalBundles, halted, Option.isNone_some, List.filter_false, senderBundles, List.filterMap_nil]
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.ProtocolAdvance
open Executable
open scoped BigOperators
private theorem optimizedTime_le_twice (population leaders : Nat) :
    Counting.TimingProtocol.optimizedTime population leaders ≤ 2*population := by
  unfold Counting.TimingProtocol.optimizedTime
  split
  · omega
  · split <;> omega
theorem binary_network_input_bound {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell M : Nat)
    (network : Counting.Admissible ell G leader) (depth : Nat)
    (before : depth < Counting.TimingProtocol.optimizedTime (Fintype.card V) ell)
    (mass : ∀ r,0 < r → r ≤ 2*Fintype.card V → arcMass G r ≤ M) (receiver : V) :
    (inputWord (binaryNetworkRun G leader ell depth receiver)
      (activePhysicalBundles (G (depth+1)) (binaryNetworkRun G leader ell depth) receiver)
      (∑ sender,G (depth+1) receiver sender)).length+1 ≤
      4000*(Fintype.card V+M.size+1)^6 := by
  have previous := binary_network_before G leader ell network depth before
  have active := fun sender=>(previous sender).2
  have horizon := optimizedTime_le_twice (Fintype.card V) ell
  rw [activePhysicalBundles_of_active _ _ active]
  apply physical_inputWord_horizon G leader ell depth M (binaryNetworkRun G leader ell depth)
    (fun sender=>(previous sender).1) receiver (active receiver) network.leaderCount_le_card (by omega)
  intro r pos within
  exact mass r pos (by omega)
theorem binary_core_network_input_bound {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell M : Nat)
    (network : Counting.Admissible ell G leader) (depth : Nat)
    (before : depth < 2*Fintype.card V-1)
    (mass : ∀ r,0 < r → r ≤ 2*Fintype.card V → arcMass G r ≤ M) (receiver : V) :
    (inputWord (binaryCoreNetworkRun G leader ell depth receiver)
      (activePhysicalBundles (G (depth+1)) (binaryCoreNetworkRun G leader ell depth) receiver)
      (∑ sender,G (depth+1) receiver sender)).length+1 ≤
      4000*(Fintype.card V+M.size+1)^6 := by
  have previous := binary_core_network_before G leader ell network depth before
  have active := fun sender=>(previous sender).2
  rw [activePhysicalBundles_of_active _ _ active]
  apply physical_inputWord_horizon G leader ell depth M (binaryCoreNetworkRun G leader ell depth)
    (fun sender=>(previous sender).1) receiver (active receiver) network.leaderCount_le_card (by omega)
  intro r pos within
  exact mass r pos (by omega)
end Counting.StackMachine.ProtocolAdvance
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Machine.CountingRuntime
open Executable StackMachine.ProtocolAdvance
open scoped BigOperators
noncomputable def runState {V : Type} [Fintype V] (core : Bool)
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell : Nat) : Nat → V → LocalState :=
  if core then binaryCoreNetworkRun G leader ell else binaryNetworkRun G leader ell
def stoppingTime (core : Bool) (population leaders : Nat) : Nat :=
  if core then 2*population-1 else Counting.TimingProtocol.optimizedTime population leaders
noncomputable def messagesAt {V : Type} [Fintype V] (core : Bool)
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell depth : Nat) (receiver : V) : List (Vista×Nat) :=
  activePhysicalBundles (G (depth+1)) (runState core G leader ell depth) receiver
noncomputable def roundInput {V : Type} [Fintype V] (core : Bool)
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell depth : Nat) (receiver : V) : List Bool :=
  inputWord (runState core G leader ell depth receiver) (messagesAt core G leader ell depth receiver)
    (∑ sender,G (depth+1) receiver sender)
theorem stoppingTime_le_twice (core : Bool) (population leaders : Nat) :
    stoppingTime core population leaders ≤ 2*population := by
  cases core <;> simp only [stoppingTime,Bool.false_eq_true,if_false,if_true]
  · unfold Counting.TimingProtocol.optimizedTime
    split
    · omega
    · split <;> omega
  · omega
theorem runState_initial {V : Type} [Fintype V] (core : Bool)
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell : Nat) (receiver : V) :
    runState core G leader ell 0 receiver=initialState ell (leader receiver) := by
  cases core <;> rfl
theorem runState_before {V : Type} [Fintype V] (core : Bool)
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell : Nat)
    (network : Counting.Admissible ell G leader) (depth : Nat)
    (before : depth < stoppingTime core (Fintype.card V) ell) (receiver : V) :
    StateRep ell depth (Counting.history G leader depth receiver) (runState core G leader ell depth receiver) ∧
      (runState core G leader ell depth receiver).output=none := by
  cases core with
  | false => exact binary_network_before G leader ell network depth before receiver
  | true => exact binary_core_network_before G leader ell network depth before receiver
theorem runState_next {V : Type} [Fintype V] (core : Bool)
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell : Nat)
    (network : Counting.Admissible ell G leader) (depth : Nat) (receiver : V) :
    (if core then advanceCore? (runState core G leader ell depth receiver)
      (messagesAt core G leader ell depth receiver) (∑ sender,G (depth+1) receiver sender)
     else advance? (runState core G leader ell depth receiver)
      (messagesAt core G leader ell depth receiver) (∑ sender,G (depth+1) receiver sender))=
        some (runState core G leader ell (depth+1) receiver) := by
  cases core with
  | false =>
    obtain ⟨next,updated⟩ := binary_network_step_total G leader ell network depth receiver
    simp [runState,messagesAt,binaryNetworkRun,updated]
  | true =>
    obtain ⟨next,updated⟩ := binary_core_network_step_total G leader ell network depth receiver
    simp [runState,messagesAt,binaryCoreNetworkRun,updated]
theorem live_messages_valid {V : Type} [Fintype V] (core : Bool)
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell : Nat)
    (network : Counting.Admissible ell G leader) (depth : Nat)
    (before : depth < stoppingTime core (Fintype.card V) ell) (receiver : V) :
    ∀ message∈messagesAt core G leader ell depth receiver,
      message.1.valid=true ∧ 0 < message.2 ∧
        (message.1.node message.1.bottom).level=
          ((runState core G leader ell depth receiver).vista.node
            (runState core G leader ell depth receiver).vista.bottom).level := by
  have previous := runState_before core G leader ell network depth before
  have active := fun sender=>(previous sender).2
  unfold messagesAt
  rw [activePhysicalBundles_of_active _ _ active]
  exact physicalBundles_valid (G (depth+1)) (fun sender=>(runState core G leader ell depth sender).vista) depth
    (fun sender=>(previous sender).1.valid) (fun sender=>(previous sender).1.level) receiver
theorem live_input_bound {V : Type} [Fintype V] (core : Bool)
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell M : Nat)
    (network : Counting.Admissible ell G leader) (depth : Nat)
    (before : depth < stoppingTime core (Fintype.card V) ell)
    (mass : ∀ r,0 < r → r ≤ 2*Fintype.card V → arcMass G r ≤ M) (receiver : V) :
    (roundInput core G leader ell depth receiver).length+1 ≤ 4000*(Fintype.card V+M.size+1)^6 := by
  cases core with
  | false => exact binary_network_input_bound G leader ell M network depth before mass receiver
  | true => exact binary_core_network_input_bound G leader ell M network depth before mass receiver
end Counting.Machine.CountingRuntime
end
section
namespace Counting.StackMachine.NetworkVista
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
theorem senderItem_executes (store:Store 38) (accepted:Bool) (tail:List Bool)
    (status:store 1=accepted::tail) (empty:SenderEmpty store)
    (vista:Executable.Vista) (row:Array Nat) (index:Fin row.size)
    (viewSuffix rowSuffix:List Bool)
    (viewInput:store 21=Encoding.vista.encode vista++viewSuffix)
    (rowInput:store 22=(Encoding.array Encoding.natural).encode row++rowSuffix)
    (position:(store 23).length=index.val) :
    ∃time ≤ 3*Complexity.polynomial DagParser.vista.coefficient DagParser.vista.exponent (store 21).length+
        3*Complexity.polynomial NetworkRecognition.row.coefficient NetworkRecognition.row.exponent (store 22).length+
        100*((store 21).length+(store 22).length+(store 23).length+1),
      Executes senderItem store time (senderItemStore store vista row[index.val] viewSuffix rowSuffix) := by
  let viewLocal:=store ∘ senderViewRoles
  obtain ⟨viewTime,viewBound,viewRun⟩:=Forward.parseForward_canonical DagParser.vista viewLocal accepted tail
    status (senderView_work store empty)
    (empty.1 2 (by decide) (by decide)) (empty.2 27 (by decide) (by decide)) vista viewSuffix viewInput
  let viewed:=Function.update (Function.update store 21 viewSuffix) 27 (Encoding.vista.encode vista)
  have viewing:Executes (relocate (Forward.parseForward DagParser.vista) senderViewRoles) store viewTime viewed:=by
    apply relocate_executes_frame (Forward.parseForward DagParser.vista) senderViewRoles store viewed viewLocal
      (Function.update (Function.update viewLocal 17 viewSuffix) 19 (Encoding.vista.encode vista)) viewTime rfl
    · intro r
      fin_cases r <;> simp [viewed,viewLocal,senderViewRoles]
    · intro r outside
      have n21:r≠21:=by simpa [senderViewRoles] using (outside 17).symm
      have n27:r≠27:=by simpa [senderViewRoles] using (outside 19).symm
      simp [viewed,n21,n27]
    · exact viewRun
  let rowLocal:=viewed ∘ senderRowRoles
  have rowWork (r:Fin 20) (member:r∈(Forward.wideParser NetworkRecognition.row).work):rowLocal r=[]:=by
    have old:=senderRow_work store empty r member
    obtain ⟨small,_⟩:=Forward.work_small NetworkRecognition.row r member
    fin_cases r
    all_goals first | omega | simpa [rowLocal,viewed,senderRowRoles] using old
  obtain ⟨rowTime,rowBound,rowRun⟩:=Forward.parseForward_canonical NetworkRecognition.row rowLocal accepted tail
    (by simp [rowLocal,viewed,senderRowRoles,status]) rowWork
    (by simpa [rowLocal,viewed,senderRowRoles] using empty.1 2 (by decide) (by decide))
    (by simpa [rowLocal,viewed,senderRowRoles] using empty.2 28 (by decide) (by decide)) row rowSuffix
    (by simpa [rowLocal,viewed,senderRowRoles] using rowInput)
  let decoded:=Function.update (Function.update viewed 22 rowSuffix) 28 ((Encoding.array Encoding.natural).encode row)
  have rowReading:Executes (relocate (Forward.parseForward NetworkRecognition.row) senderRowRoles) viewed rowTime decoded:=by
    apply relocate_executes_frame (Forward.parseForward NetworkRecognition.row) senderRowRoles viewed decoded rowLocal
      (Function.update (Function.update rowLocal 17 rowSuffix) 19 ((Encoding.array Encoding.natural).encode row)) rowTime rfl
    · intro r
      fin_cases r <;> simp [decoded,rowLocal,senderRowRoles]
    · intro r outside
      have n22:r≠22:=by simpa [senderRowRoles] using (outside 17).symm
      have n28:r≠28:=by simpa [senderRowRoles] using (outside 19).symm
      simp [decoded,n22,n28]
    · exact rowRun
  let bundleLocal:=decoded ∘ senderBundleRoles
  have bundleEmpty (r:Fin 16) (member:r∈({5,6,7,8,9,10,11,12}:Finset (Fin 16))):bundleLocal r=[]:=by
    fin_cases r
    all_goals simp only [Finset.mem_insert,Finset.mem_singleton] at member
    all_goals first | contradiction | simp [bundleLocal,decoded,viewed,senderBundleRoles,empty.2]
  obtain ⟨bundleTime,bundleBound,bundleRun⟩:=appendReceivedBundle_executes bundleLocal vista row index
    (by simp [bundleLocal,decoded,viewed,senderBundleRoles])
    (by simp [bundleLocal,decoded,senderBundleRoles])
    (by simpa [bundleLocal,decoded,viewed,senderBundleRoles] using position) bundleEmpty
  let sent:=if row[index.val]=0 then decoded else
    Function.update (Function.update decoded 24
      (((Encoding.product Encoding.vista Encoding.natural).encode (vista,row[index.val])).reverse++store 24))
      25 (true::store 25)
  have sending:Executes (relocate appendReceivedBundle senderBundleRoles) decoded bundleTime sent:=by
    apply relocate_executes_frame appendReceivedBundle senderBundleRoles decoded sent bundleLocal
      (receivedBundleStore bundleLocal vista row[index.val]) bundleTime rfl
    · intro r
      fin_cases r <;> simp [sent,receivedBundleStore,ite_apply,bundleLocal,senderBundleRoles,decoded,viewed]
    · intro r outside
      have n24:r≠24:=by simpa [senderBundleRoles] using (outside 3).symm
      have n25:r≠25:=by simpa [senderBundleRoles] using (outside 4).symm
      simp [sent,ite_apply,n24,n25]
    · exact bundleRun
  have viewClear:=clear_executes (27:Fin 40) sent
  have viewAt:sent 27=Encoding.vista.encode vista:=by simp [sent,ite_apply,decoded,viewed]
  rw [viewAt] at viewClear
  have rowClear:=clear_executes (28:Fin 40) (Function.update sent 27 [])
  have rowAt:Function.update sent 27 [] 28=(Encoding.array Encoding.natural).encode row:=by simp [sent,ite_apply,decoded,viewed]
  rw [rowAt] at rowClear
  have final:Function.update (Function.update sent 27 []) 28 []=senderItemStore store vista row[index.val] viewSuffix rowSuffix:=by
    funext r
    have e27:=empty.2 27 (by decide) (by decide)
    have e28:=empty.2 28 (by decide) (by decide)
    by_cases zero:row[index.val]=0
    · simp only [senderItemStore,sent,decoded,viewed,if_pos zero]
      by_cases r27:r=27
      · subst r27;simp [e27]
      by_cases r28:r=28
      · subst r28;simp [e28]
      simp only [Function.update_apply,r27,r28,if_false]
    · simp only [senderItemStore,sent,decoded,viewed,if_neg zero]
      by_cases r27:r=27
      · subst r27;simp [e27]
      by_cases r28:r=28
      · subst r28;simp [e28]
      simp only [Function.update_apply,r27,r28,if_false]
  rw [final] at rowClear
  have viewLength:(Encoding.vista.encode vista).length≤(store 21).length:=by rw [viewInput,List.length_append];omega
  have rowLength:((Encoding.array Encoding.natural).encode row).length≤(store 22).length:=by rw [rowInput,List.length_append];omega
  change viewTime≤3*Complexity.polynomial DagParser.vista.coefficient DagParser.vista.exponent (store 21).length+2 at viewBound
  have rowSource:rowLocal 17=store 22:=by simp [rowLocal,viewed,senderRowRoles]
  rw [rowSource] at rowBound
  have v:bundleLocal 0=Encoding.vista.encode vista:=by simp [bundleLocal,decoded,viewed,senderBundleRoles]
  have r:bundleLocal 1=(Encoding.array Encoding.natural).encode row:=by simp [bundleLocal,decoded,senderBundleRoles]
  have i:bundleLocal 2=store 23:=by simp [bundleLocal,decoded,viewed,senderBundleRoles]
  rw [v,r,i] at bundleBound
  refine ⟨_,?_,viewing.sequence (rowReading.sequence (sending.sequence (viewClear.sequence rowClear)))⟩
  omega
end Counting.StackMachine.NetworkVista
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.NetworkVista
open Routine
theorem bundleReplicatePush (n:Nat) (rest:List Bool) :
    List.replicate n true++true::rest=true::(List.replicate n true++rest) := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp only [List.replicate_succ,List.cons_append,ih]
theorem senderItemStore_other (store:Store 38) (vista:Executable.Vista) (amount:Nat)
    (viewSuffix rowSuffix:List Bool) (r:Fin 40)
    (n21:r≠21) (n22:r≠22) (n24:r≠24) (n25:r≠25) :
    senderItemStore store vista amount viewSuffix rowSuffix r=store r := by
  simp [senderItemStore,ite_apply,n21,n22,n24,n25]
theorem senderItemStore_empty (store:Store 38) (vista:Executable.Vista) (amount:Nat)
    (viewSuffix rowSuffix:List Bool) (empty:SenderEmpty store) :
    SenderEmpty (senderItemStore store vista amount viewSuffix rowSuffix) := by
  constructor
  · intro r small n1
    rw [senderItemStore_other]
    · exact empty.1 r small n1
    all_goals intro same;subst r;norm_num at small
  · intro r low high
    rw [senderItemStore_other]
    · exact empty.2 r low high
    all_goals intro same;subst r;norm_num at low
theorem senderItemStore_viewSuffix (store:Store 38) (vista:Executable.Vista) (amount:Nat)
    (viewSuffix rowSuffix:List Bool) :
    senderItemStore store vista amount viewSuffix rowSuffix 21=viewSuffix := by simp [senderItemStore,ite_apply]
theorem senderItemStore_rowSuffix (store:Store 38) (vista:Executable.Vista) (amount:Nat)
    (viewSuffix rowSuffix:List Bool) :
    senderItemStore store vista amount viewSuffix rowSuffix 22=rowSuffix := by simp [senderItemStore,ite_apply]
end Counting.StackMachine.NetworkVista
end
section
namespace Counting.StackMachine.NetworkVista
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
def senderLoopStore (store:Store 38) (receiver:Nat) (pairs:List (Executable.Vista×Array Nat))
    (viewSuffix rowSuffix:List Bool) : Store 38 :=
  Function.update (Function.update (Function.update (Function.update (Function.update store
    21 viewSuffix) 22 rowSuffix) 26 [])
    24 ((Encoding.sequence (Encoding.product Encoding.vista Encoding.natural) (receivedPairs receiver pairs)).reverse++store 24))
    25 (List.replicate (receivedPairs receiver pairs).length true++store 25)
theorem senderLoop_executes (store:Store 38) (accepted:Bool) (tail:List Bool)
    (status:store 1=accepted::tail) (empty:SenderEmpty store)
    (receiver:Nat) (pairs:List (Executable.Vista×Array Nat))
    (inside:∀pair∈pairs,receiver < pair.2.size)
    (viewSuffix rowSuffix:List Bool)
    (viewInput:store 21=Encoding.sequence Encoding.vista (pairs.map Prod.fst)++viewSuffix)
    (rowInput:store 22=Encoding.sequence (Encoding.array Encoding.natural) (pairs.map Prod.snd)++rowSuffix)
    (position:(store 23).length=receiver)
    (counter:store 26=List.replicate pairs.length true) :
    ∃time ≤ pairs.length*(3*Complexity.polynomial DagParser.vista.coefficient DagParser.vista.exponent (store 21).length+
        3*Complexity.polynomial NetworkRecognition.row.coefficient NetworkRecognition.row.exponent (store 22).length+
        100*((store 21).length+(store 22).length+(store 23).length+1)+2)+1,
      Executes (forEach 26 senderItem) store time (senderLoopStore store receiver pairs viewSuffix rowSuffix) := by
  induction pairs generalizing store with
  | nil=>
    have countEmpty:store 26=[]:=by simpa using counter
    have viewEmpty:store 21=viewSuffix:=by simpa [Encoding.sequence] using viewInput
    have rowEmpty:store 22=rowSuffix:=by simpa [Encoding.sequence] using rowInput
    obtain ⟨ran,halted⟩:=repeat_empty (26:Fin 40) senderItem store countEmpty
    have final:senderLoopStore store receiver [] viewSuffix rowSuffix=store:=by
      funext r
      fin_cases r <;> simp [senderLoopStore,receivedPairs,Encoding.sequence,viewEmpty,rowEmpty,countEmpty]
    exact ⟨1,by simp,⟨1,store⟩,ran,halted,final.symm⟩
  | cons pair pairs ih=>
    obtain ⟨vista,row⟩:=pair
    let restViews:=Encoding.sequence Encoding.vista (pairs.map Prod.fst)++viewSuffix
    let restRows:=Encoding.sequence (Encoding.array Encoding.natural) (pairs.map Prod.snd)++rowSuffix
    let consumed:=Function.update store 26 (List.replicate pairs.length true)
    have consumedEmpty:SenderEmpty consumed:=by
      constructor
      · intro r small n1
        have n26:r≠26:=by intro same;subst r;norm_num at small
        simpa [consumed,n26] using empty.1 r small n1
      · intro r low high
        have n26:r≠26:=by intro same;subst r;norm_num at low
        simpa [consumed,n26] using empty.2 r low high
    have inRange:receiver < row.size:=inside (vista,row) (by simp)
    let index:Fin row.size:=⟨receiver,inRange⟩
    obtain ⟨bodyTime,bodyBound,body,bodyRun,bodyHalted,bodyStore⟩:=senderItem_executes consumed accepted tail
      (by simp [consumed,status]) consumedEmpty vista row index restViews restRows
      (by simpa [consumed,restViews,Encoding.sequence,List.append_assoc] using viewInput)
      (by simpa [consumed,restRows,Encoding.sequence,List.append_assoc] using rowInput)
      (by simpa [consumed] using position)
    let middle:=senderItemStore consumed vista row[receiver] restViews restRows
    have middleStatus:middle 1=accepted::tail:=by simp [middle,senderItemStore,ite_apply,consumed,status]
    have middleEmpty:SenderEmpty middle:=senderItemStore_empty _ _ _ _ _ consumedEmpty
    have middlePosition:(middle 23).length=receiver:=by simpa [middle,senderItemStore,ite_apply,consumed] using position
    have middleCounter:middle 26=List.replicate pairs.length true:=by simp [middle,senderItemStore,ite_apply,consumed]
    obtain ⟨tailTime,tailBound,finish,tailRun,tailHalted,tailStore⟩:=ih middle middleStatus middleEmpty
      (by intro pair present;exact inside pair (by simp [present]))
      (by simp [middle,senderItemStore,ite_apply,restViews]) (by simp [middle,senderItemStore,ite_apply,restRows]) middlePosition middleCounter
    have firstRun:=repeat_iteration (26:Fin 40) senderItem store true (List.replicate pairs.length true)
      (by simpa only [List.length_cons,List.replicate_succ] using counter) bodyTime body bodyRun bodyHalted
    have selected:(row[receiver]?).getD 0=row[receiver]:=by
      simp only [Array.getElem?_eq_getElem inRange,Option.getD_some]
    have final:senderLoopStore middle receiver pairs viewSuffix rowSuffix=
        senderLoopStore store receiver ((vista,row)::pairs) viewSuffix rowSuffix:=by
      funext r
      by_cases zero:row[receiver]=0
      all_goals by_cases n21:r=21 <;> by_cases n22:r=22 <;> by_cases n24:r=24 <;>
        by_cases n25:r=25 <;> by_cases n26:r=26 <;>
        simp [senderLoopStore,receivedPairs,middle,senderItemStore,consumed,selected,zero,
          n21,n22,n24,n25,n26,Encoding.sequence,List.reverse_append,List.append_assoc,List.replicate_succ,bundleReplicatePush]
    have viewShorter:(middle 21).length≤(store 21).length:=by
      simp only [middle,senderItemStore_viewSuffix]
      rw [viewInput]
      simp only [List.map_cons,Encoding.sequence,List.length_append,restViews]
      omega
    have rowShorter:(middle 22).length≤(store 22).length:=by
      simp only [middle,senderItemStore_rowSuffix]
      rw [rowInput]
      simp only [List.map_cons,Encoding.sequence,List.length_append,restRows]
      omega
    have sameIndex:middle 23=store 23:=by simp [middle,senderItemStore,ite_apply,consumed]
    rw [sameIndex] at tailBound
    have tailLimit:tailTime≤ pairs.length*(3*Complexity.polynomial DagParser.vista.coefficient DagParser.vista.exponent (store 21).length+
        3*Complexity.polynomial NetworkRecognition.row.coefficient NetworkRecognition.row.exponent (store 22).length+
        100*((store 21).length+(store 22).length+(store 23).length+1)+2)+1:=by
      apply tailBound.trans
      unfold Complexity.polynomial
      gcongr
    simp only [consumed,Function.update_of_ne (by decide : (21:Fin 40)≠26),
      Function.update_of_ne (by decide : (22:Fin 40)≠26),
      Function.update_of_ne (by decide : (23:Fin 40)≠26)] at bodyBound
    refine ⟨bodyTime+2+tailTime,?_,finish,?_,tailHalted,tailStore.trans final⟩
    · simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
      exact tailRun
end Counting.StackMachine.NetworkVista
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.NetworkVista
open Routine EncodingPrograms
theorem rowParser_coefficient : NetworkRecognition.row.coefficient=1860 := rfl
theorem rowParser_exponent : NetworkRecognition.row.exponent=3 := rfl
theorem senderLoop_executes_polynomial (store:Store 38) (accepted:Bool) (tail:List Bool)
    (status:store 1=accepted::tail) (empty:SenderEmpty store)
    (receiver:Nat) (pairs:List (Executable.Vista×Array Nat))
    (inside:∀pair∈pairs,receiver < pair.2.size)
    (viewSuffix rowSuffix:List Bool)
    (viewInput:store 21=Encoding.sequence Encoding.vista (pairs.map Prod.fst)++viewSuffix)
    (rowInput:store 22=Encoding.sequence (Encoding.array Encoding.natural) (pairs.map Prod.snd)++rowSuffix)
    (position:(store 23).length=receiver)
    (counter:store 26=List.replicate pairs.length true) :
    ∃time ≤ Complexity.polynomial 18000 5
        ((store 21).length+(store 22).length+(store 23).length+pairs.length),
      Executes (forEach 26 senderItem) store time (senderLoopStore store receiver pairs viewSuffix rowSuffix) := by
  obtain ⟨time,bound,run⟩:=senderLoop_executes store accepted tail status empty receiver pairs inside
    viewSuffix rowSuffix viewInput rowInput position counter
  simp only [DagParser.vista_coefficient,DagParser.vista_exponent,rowParser_coefficient,rowParser_exponent,
    Complexity.polynomial] at bound
  let S:=(store 21).length+(store 22).length+(store 23).length+pairs.length+1
  have positive:1≤ S:=by dsimp [S];omega
  have v:((store 21).length+1)^4≤ S^4:=by dsimp [S];gcongr;omega
  have r:((store 22).length+1)^3≤ S^4:=by
    calc
      _≤ S^3:=by dsimp [S];gcongr;omega
      _≤ S^4:=Nat.pow_le_pow_right positive (by decide)
  have linear:(store 21).length+(store 22).length+(store 23).length+1≤ S^4:=by
    apply le_trans _ (Nat.le_self_pow (by decide : 4 ≠ 0) S)
    dsimp [S];omega
  have one:1≤ S^4:=Nat.one_le_pow _ _ positive
  have body:3*(3890*((store 21).length+1)^4)+3*(1860*((store 22).length+1)^3)+
      100*((store 21).length+(store 22).length+(store 23).length+1)+2≤17352*S^4:=by omega
  have number:pairs.length≤ S:=by dsimp [S];omega
  have total:time≤ S*(17352*S^4)+1:=by
    apply bound.trans
    gcongr
  have expression:S*(17352*S^4)=17352*S^5:=by ring
  rw [expression] at total
  have last:1≤ S^5:=Nat.one_le_pow _ _ positive
  refine ⟨time,?_,run⟩
  change time≤18000*S^5
  omega
end Counting.StackMachine.NetworkVista
end
section
namespace Counting.StackMachine.NetworkVista
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
def collectBundles : Routine 38 := sequence (forEach 26 senderItem) finishBundles
def collectBundlesStore (store:Store 38) (receiver:Nat) (pairs:List (Executable.Vista×Array Nat))
    (viewSuffix rowSuffix:List Bool) : Store 38 :=
  Function.update (Function.update (Function.update (Function.update store 21 viewSuffix) 22 rowSuffix) 26 [])
    27 ((Encoding.list (Encoding.product Encoding.vista Encoding.natural)).encode (receivedPairs receiver pairs))
theorem collectBundles_executes (store:Store 38) (accepted:Bool) (tail:List Bool)
    (status:store 1=accepted::tail) (empty:SenderEmpty store)
    (e24:store 24=[]) (e25:store 25=[])
    (receiver:Nat) (pairs:List (Executable.Vista×Array Nat))
    (inside:∀pair∈pairs,receiver < pair.2.size)
    (viewSuffix rowSuffix:List Bool)
    (viewInput:store 21=Encoding.sequence Encoding.vista (pairs.map Prod.fst)++viewSuffix)
    (rowInput:store 22=Encoding.sequence (Encoding.array Encoding.natural) (pairs.map Prod.snd)++rowSuffix)
    (position:(store 23).length=receiver)
    (counter:store 26=List.replicate pairs.length true) :
    ∃time ≤ Complexity.polynomial 20000 5
        ((store 21).length+(store 22).length+(store 23).length+pairs.length),
      Executes collectBundles store time (collectBundlesStore store receiver pairs viewSuffix rowSuffix) := by
  obtain ⟨loopTime,loopBound,loopRun⟩:=senderLoop_executes_polynomial store accepted tail status empty
    receiver pairs inside viewSuffix rowSuffix viewInput rowInput position counter
  let scanned:=senderLoopStore store receiver pairs viewSuffix rowSuffix
  let messages:=receivedPairs receiver pairs
  have stream:scanned 24=(Encoding.sequence (Encoding.product Encoding.vista Encoding.natural) messages).reverse:=by
    simp [scanned,senderLoopStore,messages,e24]
  have count:scanned 25=List.replicate messages.length true:=by simp [scanned,senderLoopStore,messages,e25]
  have clean (r:Fin 40) (member:r∈({27,28,29,30}:Finset (Fin 40))):scanned r=[]:=by
    fin_cases r
    all_goals simp only [Finset.mem_insert,Finset.mem_singleton] at member
    all_goals first | contradiction | simp [scanned,senderLoopStore,empty.2]
  obtain ⟨finishTime,finishBound,finishRun⟩:=finishBundles_executes scanned messages stream count clean
  have final:Function.update (Function.update (Function.update scanned 24 []) 25 [])
      27 ((Encoding.list (Encoding.product Encoding.vista Encoding.natural)).encode messages)=
        collectBundlesStore store receiver pairs viewSuffix rowSuffix:=by
    funext r
    fin_cases r <;> simp [scanned,senderLoopStore,collectBundlesStore,messages,e24,e25]
  rw [final] at finishRun
  let S:=(store 21).length+(store 22).length+(store 23).length+pairs.length+1
  have positive:1≤ S:=by dsimp [S];omega
  have codeBound:(Encoding.sequence (Encoding.product Encoding.vista Encoding.natural) messages).length≤
      (store 21).length+(store 22).length:=by
    apply (receivedPairs_code_length_le receiver pairs).trans
    rw [viewInput,rowInput,List.length_append,List.length_append]
    omega
  have countBound:messages.length≤ pairs.length:=receivedPairs_length_le receiver pairs
  rw [stream,count,List.length_reverse,List.length_replicate] at finishBound
  have finishLimit:finishTime≤30*S^2:=by
    apply finishBound.trans
    gcongr
    dsimp [S]
    omega
  have square:S^2≤ S^5:=Nat.pow_le_pow_right positive (by decide)
  have one:1≤ S^5:=Nat.one_le_pow _ _ positive
  change loopTime≤18000*S^5 at loopBound
  refine ⟨loopTime+1+finishTime,?_,loopRun.sequence finishRun⟩
  change loopTime+1+finishTime≤20000*S^5
  omega
end Counting.StackMachine.NetworkVista
end
section
namespace Counting.StackMachine.NetworkVista
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
def collectViewHeaderRoles : FullListWorkspace 23 :=
  ⟨![21,1,2,3,26,5,6,7,8,9,10,11,12,13,14,15,16],by decide⟩
def collectRowHeaderRoles : FullListWorkspace 23 :=
  ⟨![22,1,2,3,27,5,6,7,8,9,10,11,12,13,14,15,16],by decide⟩
def collectViewHeader : Routine 38 := readListHeader 23 collectViewHeaderRoles
def collectRowHeader : Routine 38 := sequence (readListHeader 23 collectRowHeaderRoles) (clear 27)
theorem collectViewHeader_executes (store:Store 38) (accepted:Bool) (tail:List Bool)
    (status:store 1=accepted::tail) (empty:SenderEmpty store) (e26:store 26=[])
    (views:List Executable.Vista) (suffix:List Bool)
    (input:store 21=(Encoding.list Encoding.vista).encode views++suffix) :
    ∃time ≤1820*((store 21).length+1)^3,
      Executes collectViewHeader store time
        (Function.update (Function.update store 21 (Encoding.sequence Encoding.vista views++suffix))
          26 (List.replicate views.length true)) := by
  have work (i:Fin 17) (member:i∈({2,3,4,5,8,11,12,13,14,15,16}:Finset (Fin 17))):
      store (collectViewHeaderRoles i)=[]:=by
    fin_cases i
    all_goals simp only [Finset.mem_insert,Finset.mem_singleton] at member
    all_goals first | contradiction | simp [collectViewHeaderRoles,empty.1,e26]
  exact readListHeader_canonical 23 collectViewHeaderRoles store accepted tail status work
    Encoding.vista (by intro value;rw [Encoding.vista_length];omega) views suffix input
theorem collectRowHeader_executes (store:Store 38) (accepted:Bool) (tail:List Bool)
    (status:store 1=accepted::tail) (empty:SenderEmpty store)
    (rows:List (Array Nat)) (suffix:List Bool)
    (input:store 22=(Encoding.list (Encoding.array Encoding.natural)).encode rows++suffix) :
    ∃time ≤1830*((store 22).length+1)^3,
      Executes collectRowHeader store time
        (Function.update store 22 (Encoding.sequence (Encoding.array Encoding.natural) rows++suffix)) := by
  have work (i:Fin 17) (member:i∈({2,3,4,5,8,11,12,13,14,15,16}:Finset (Fin 17))):
      store (collectRowHeaderRoles i)=[]:=by
    fin_cases i
    all_goals simp only [Finset.mem_insert,Finset.mem_singleton] at member
    all_goals first | contradiction | simp [collectRowHeaderRoles,empty.1,empty.2]
  obtain ⟨headerTime,headerBound,headerRun⟩:=readListHeader_canonical 23 collectRowHeaderRoles
    store accepted tail status work (Encoding.array Encoding.natural)
    (Encoding.array_length_positive _) rows suffix input
  let parsed:=Function.update (Function.update store 22
    (Encoding.sequence (Encoding.array Encoding.natural) rows++suffix)) 27 (List.replicate rows.length true)
  have clearing:=clear_executes 27 parsed
  have count:parsed 27=List.replicate rows.length true:=by simp [parsed]
  rw [count,List.length_replicate] at clearing
  have final:Function.update parsed 27 []=Function.update store 22
      (Encoding.sequence (Encoding.array Encoding.natural) rows++suffix):=by
    simp [parsed,Function.update_idem,
      empty.2 27 (by decide) (by decide)]
  rw [final] at clearing
  have rowBound:rows.length≤(store 22).length:=by
    have bound:=VerifiedParser.sequence_count_le (Encoding.array_length_positive Encoding.natural) rows
    rw [input]
    change rows.length≤((Encoding.frame rows.length.bits++
      Encoding.sequence (Encoding.array Encoding.natural) rows)++suffix).length
    simp only [List.length_append]
    omega
  have linear:(store 22).length+1≤((store 22).length+1)^3:=Nat.le_self_pow (by decide) _
  change headerTime≤1820*((store 22).length+1)^3 at headerBound
  exact ⟨headerTime+1+(rows.length+1),by omega,headerRun.sequence clearing⟩
end Counting.StackMachine.NetworkVista
end
section
namespace Counting.StackMachine.NetworkVista
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def collectArrayBundles : Routine 38 := sequence collectViewHeader
  (sequence collectRowHeader collectBundles)
theorem collectArrayBundles_executes (store:Store 38) (accepted:Bool) (tail:List Bool)
    (status:store 1=accepted::tail) (empty:SenderEmpty store)
    (e24:store 24=[]) (e25:store 25=[]) (e26:store 26=[])
    (receiver:Nat) (pairs:List (Executable.Vista×Array Nat))
    (inside:∀pair∈pairs,receiver < pair.2.size)
    (viewSuffix rowSuffix:List Bool)
    (viewInput:store 21=(Encoding.list Encoding.vista).encode (pairs.map Prod.fst)++viewSuffix)
    (rowInput:store 22=(Encoding.list (Encoding.array Encoding.natural)).encode (pairs.map Prod.snd)++rowSuffix)
    (position:(store 23).length=receiver) :
    ∃time ≤ Complexity.polynomial 25000 5
        ((store 21).length+(store 22).length+(store 23).length+pairs.length),
      Executes collectArrayBundles store time (collectBundlesStore store receiver pairs viewSuffix rowSuffix) := by
  obtain ⟨viewTime,viewBound,viewRun⟩:=collectViewHeader_executes store accepted tail status empty e26
    (pairs.map Prod.fst) viewSuffix viewInput
  let viewed:=Function.update (Function.update store 21
    (Encoding.sequence Encoding.vista (pairs.map Prod.fst)++viewSuffix)) 26 (List.replicate pairs.length true)
  have viewedRun:Executes collectViewHeader store viewTime viewed:=by
    simpa only [List.length_map] using viewRun
  have viewedStatus:viewed 1=accepted::tail:=by simp [viewed,status]
  have viewedEmpty:SenderEmpty viewed:=by
    constructor
    · intro r small n1
      have n21:r≠21:=by intro same;subst r;norm_num at small
      have n26:r≠26:=by intro same;subst r;norm_num at small
      simpa [viewed,n21,n26] using empty.1 r small n1
    · intro r low high
      have n21:r≠21:=by intro same;subst r;norm_num at low
      have n26:r≠26:=by intro same;subst r;norm_num at low
      simpa [viewed,n21,n26] using empty.2 r low high
  have viewedRows:viewed 22=(Encoding.list (Encoding.array Encoding.natural)).encode
      (pairs.map Prod.snd)++rowSuffix:=by simp [viewed,rowInput]
  obtain ⟨rowTime,rowBound,rowRun⟩:=collectRowHeader_executes viewed accepted tail viewedStatus viewedEmpty
    (pairs.map Prod.snd) rowSuffix viewedRows
  let prepared:=Function.update viewed 22
    (Encoding.sequence (Encoding.array Encoding.natural) (pairs.map Prod.snd)++rowSuffix)
  have preparedEmpty:SenderEmpty prepared:=by
    constructor
    · intro r small n1
      have n22:r≠22:=by intro same;subst r;norm_num at small
      simpa [prepared,n22] using viewedEmpty.1 r small n1
    · intro r low high
      have n22:r≠22:=by intro same;subst r;norm_num at low
      simpa [prepared,n22] using viewedEmpty.2 r low high
  obtain ⟨collectTime,collectBound,collectRun⟩:=collectBundles_executes prepared accepted tail
    (by simp [prepared,viewed,status]) preparedEmpty
    (by simp [prepared,viewed,e24]) (by simp [prepared,viewed,e25]) receiver pairs inside viewSuffix rowSuffix
    (by simp [prepared,viewed]) (by simp [prepared]) (by simp [prepared,viewed,position])
    (by simp [prepared,viewed])
  have final:collectBundlesStore prepared receiver pairs viewSuffix rowSuffix=
      collectBundlesStore store receiver pairs viewSuffix rowSuffix:=by
    funext r
    fin_cases r <;> simp [collectBundlesStore,prepared,viewed]
  rw [final] at collectRun
  have viewSize:(prepared 21).length≤(store 21).length:=by
    simp only [prepared,viewed,Function.update_of_ne (by decide : (21:Fin 40)≠22),
      Function.update_of_ne (by decide : (21:Fin 40)≠26),Function.update_self]
    rw [viewInput]
    change _≤((Encoding.frame (pairs.map Prod.fst).length.bits++
      Encoding.sequence Encoding.vista (pairs.map Prod.fst))++viewSuffix).length
    simp only [List.length_append];omega
  have rowSize:(prepared 22).length≤(store 22).length:=by
    simp only [prepared,Function.update_self]
    rw [rowInput]
    change _≤((Encoding.frame (pairs.map Prod.snd).length.bits++
      Encoding.sequence (Encoding.array Encoding.natural) (pairs.map Prod.snd))++rowSuffix).length
    simp only [List.length_append];omega
  have positionSize:(prepared 23).length=(store 23).length:=by simp [prepared,viewed]
  have rowSource:(viewed 22).length=(store 22).length:=by simp [viewed]
  rw [rowSource] at rowBound
  let S:=(store 21).length+(store 22).length+(store 23).length+pairs.length+1
  have positive:1≤ S:=by dsimp [S];omega
  have cubic:S^3≤ S^5:=Nat.pow_le_pow_right positive (by decide)
  have viewLimit:viewTime≤1820*S^5:=by
    apply viewBound.trans
    apply Nat.mul_le_mul_left
    apply le_trans _ cubic
    dsimp [S];gcongr;omega
  have rowLimit:rowTime≤1830*S^5:=by
    apply rowBound.trans
    apply Nat.mul_le_mul_left
    apply le_trans _ cubic
    dsimp [S];gcongr;omega
  have collectLimit:collectTime≤20000*S^5:=by
    apply collectBound.trans
    simp only [Complexity.polynomial,positionSize]
    dsimp [S]
    gcongr
  have one:1≤ S^5:=Nat.one_le_pow _ _ positive
  refine ⟨viewTime+1+(rowTime+1+collectTime),?_,viewedRun.sequence (rowRun.sequence collectRun)⟩
  change viewTime+1+(rowTime+1+collectTime)≤25000*S^5
  omega
end Counting.StackMachine.NetworkVista
end
section
namespace Counting.StackMachine.NetworkVista
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def collectPreserving : Routine 38 :=
  sequence (ofProgram (ListPrograms.copyProgram 37 37 21 0))
    (sequence (ofProgram (ListPrograms.copyProgram 37 38 22 0)) collectArrayBundles)
theorem collectPreserving_executes (store:Store 38) (accepted:Bool) (tail:List Bool)
    (status:store 1=accepted::tail) (empty:SenderEmpty store)
    (e21:store 21=[]) (e22:store 22=[]) (e24:store 24=[]) (e25:store 25=[]) (e26:store 26=[])
    (receiver:Nat) (pairs:List (Executable.Vista×Array Nat))
    (inside:∀pair∈pairs,receiver < pair.2.size)
    (viewInput:store 37=(Encoding.list Encoding.vista).encode (pairs.map Prod.fst))
    (rowInput:store 38=(Encoding.list (Encoding.array Encoding.natural)).encode (pairs.map Prod.snd))
    (position:(store 23).length=receiver) :
    ∃time ≤ Complexity.polynomial 26000 5
        ((store 37).length+(store 38).length+(store 23).length+pairs.length),
      Executes collectPreserving store time
        (Function.update store 27
          ((Encoding.list (Encoding.product Encoding.vista Encoding.natural)).encode (receivedPairs receiver pairs))) := by
  have zero:store 0=[]:=empty.1 0 (by decide) (by decide)
  have copyViews:=copy_executes 37 37 21 0 (by decide) (by decide) (by decide) store zero
  rw [e21,List.append_nil] at copyViews
  let copiedViews:=Function.update store 21 (store 37)
  have copyRows:=copy_executes 37 38 22 0 (by decide) (by decide) (by decide) copiedViews
    (by simp [copiedViews,zero])
  have source:copiedViews 38=store 38:=by simp [copiedViews]
  have target:copiedViews 22=[]:=by simp [copiedViews,e22]
  rw [source,target,List.append_nil] at copyRows
  let copied:=Function.update copiedViews 22 (store 38)
  have copiedEmpty:SenderEmpty copied:=by
    constructor
    · intro r small n1
      have n21:r≠21:=by intro same;subst r;norm_num at small
      have n22:r≠22:=by intro same;subst r;norm_num at small
      simpa [copied,copiedViews,n21,n22] using empty.1 r small n1
    · intro r low high
      have n21:r≠21:=by intro same;subst r;norm_num at low
      have n22:r≠22:=by intro same;subst r;norm_num at low
      simpa [copied,copiedViews,n21,n22] using empty.2 r low high
  obtain ⟨collectTime,collectBound,collectRun⟩:=collectArrayBundles_executes copied accepted tail
    (by simp [copied,copiedViews,status]) copiedEmpty
    (by simp [copied,copiedViews,e24]) (by simp [copied,copiedViews,e25])
    (by simp [copied,copiedViews,e26]) receiver pairs inside [] []
    (by simp [copied,copiedViews,viewInput]) (by simp [copied,rowInput])
    (by simp [copied,copiedViews,position])
  have final:collectBundlesStore copied receiver pairs [] []=
      Function.update store 27 ((Encoding.list (Encoding.product Encoding.vista Encoding.natural)).encode
        (receivedPairs receiver pairs)):=by
    funext r
    fin_cases r <;> simp [collectBundlesStore,copied,copiedViews,e21,e22,e26]
  rw [final] at collectRun
  have size21:(copied 21).length=(store 37).length:=by simp [copied,copiedViews]
  have size22:(copied 22).length=(store 38).length:=by simp [copied]
  have size23:(copied 23).length=(store 23).length:=by simp [copied,copiedViews]
  rw [size21,size22,size23] at collectBound
  let S:=(store 37).length+(store 38).length+(store 23).length+pairs.length+1
  have linear:S≤ S^5:=Nat.le_self_pow (by decide) _
  have overhead:5*(store 37).length+5*(store 38).length+6≤6*S^5:=by
    calc
      _≤6*S:=by dsimp [S];omega
      _≤6*S^5:=Nat.mul_le_mul_left _ linear
  change collectTime≤25000*S^5 at collectBound
  refine ⟨5*(store 37).length+2+1+(5*(store 38).length+2+1+collectTime),?_,
    copyViews.sequence (copyRows.sequence collectRun)⟩
  change _≤26000*S^5
  omega
end Counting.StackMachine.NetworkVista
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.NetworkVista
open Routine EncodingPrograms
def physicalSenderPairs (n:Nat) (graph:Simulation.RoundGraph) (views:Fin n→Executable.Vista) :
    List (Executable.Vista×Array Nat) :=
  (List.finRange n).map (fun sender=>(views sender,graph[sender.val]?.getD #[]))
theorem physicalSenderPairs_length (n:Nat) (graph:Simulation.RoundGraph) (views:Fin n→Executable.Vista) :
    (physicalSenderPairs n graph views).length=n:=by simp [physicalSenderPairs]
theorem physicalSenderPairs_views (n:Nat) (graph:Simulation.RoundGraph) (views:Fin n→Executable.Vista) :
    (physicalSenderPairs n graph views).map Prod.fst=(Array.ofFn views).toList:=by
  simp [physicalSenderPairs,List.map_map,Array.toList_ofFn,List.ofFn_eq_map]
theorem physicalSenderPairs_rows (n:Nat) (graph:Simulation.RoundGraph) (views:Fin n→Executable.Vista)
    (size:graph.size=n) :
    (physicalSenderPairs n graph views).map Prod.snd=graph.toList:=by
  subst n
  simp only [physicalSenderPairs,List.map_map,Function.comp_def]
  have equal:Array.ofFn (fun sender:Fin graph.size=>graph[sender.val]?.getD #[])=graph:=by
    simp
  simpa only [Array.toList_ofFn,List.ofFn_eq_map] using congrArg Array.toList equal
theorem collectPreserving_actual (store:Store 38) (accepted:Bool) (tail:List Bool)
    (status:store 1=accepted::tail) (empty:SenderEmpty store)
    (e21:store 21=[]) (e22:store 22=[]) (e24:store 24=[]) (e25:store 25=[]) (e26:store 26=[])
    (n:Nat) (graph:Simulation.RoundGraph) (views:Fin n→Executable.Vista) (receiver:Fin n)
    (shape:Encoding.matrixShape n graph=true)
    (viewInput:store 37=(Encoding.array Encoding.vista).encode (Array.ofFn views))
    (rowInput:store 38=(Encoding.array (Encoding.array Encoding.natural)).encode graph)
    (position:(store 23).length=receiver.val) :
    ∃time ≤ Complexity.polynomial 26000 5
        ((store 37).length+(store 38).length+(store 23).length+n),
      Executes collectPreserving store time
        (Function.update store 27 ((Encoding.list (Encoding.product Encoding.vista Encoding.natural)).encode
          (Executable.senderBundles (List.finRange n) (Encoding.matrixEdge graph n) views receiver))) := by
  have dimensions:=shape
  simp only [Encoding.matrixShape,Bool.and_eq_true,beq_iff_eq,Array.all_eq_true] at dimensions
  have inside (pair) (member:pair∈physicalSenderPairs n graph views):receiver.val<pair.2.size:=by
    obtain ⟨sender,_,rfl⟩:=List.mem_map.mp member
    have index:sender.val<graph.size:=by have:=sender.isLt;omega
    have rowSize:(graph[sender.val]?.getD #[]).size=n:=by
      simpa only [Array.getElem?_eq_getElem index,Option.getD_some] using dimensions.2 sender.val index
    simpa only [rowSize] using receiver.isLt
  have inputViews:store 37=(Encoding.list Encoding.vista).encode
      ((physicalSenderPairs n graph views).map Prod.fst):=by
    rw [physicalSenderPairs_views]
    exact viewInput
  have inputRows:store 38=(Encoding.list (Encoding.array Encoding.natural)).encode
      ((physicalSenderPairs n graph views).map Prod.snd):=by
    rw [physicalSenderPairs_rows n graph views dimensions.1]
    exact rowInput
  obtain ⟨time,bound,run⟩:=collectPreserving_executes store accepted tail status empty e21 e22 e24 e25 e26
    receiver.val (physicalSenderPairs n graph views) inside inputViews inputRows position
  rw [physicalSenderPairs_length] at bound
  change Executes collectPreserving store time (Function.update store 27
    ((Encoding.list (Encoding.product Encoding.vista Encoding.natural)).encode
      (receivedPairs receiver.val ((List.finRange n).map
        (fun sender=>(views sender,graph[sender.val]?.getD #[])))))) at run
  rw [receivedPairs_allAgents] at run
  exact ⟨time,bound,run⟩
end Counting.StackMachine.NetworkVista
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.NetworkVista.Receiver
open Encoding
theorem sum_size_le_sequence (values : List Nat) :
    values.sum.size≤(Encoding.sequence Encoding.natural values).length := by
  apply Nat.size_le.mpr
  induction values with
  | nil => simp [Encoding.sequence]
  | cons head tail ih =>
    have h := Nat.lt_size_self head
    have p : 1≤2^head.size := Nat.one_le_pow _ _ (by decide)
    have q : 1≤2^(Encoding.sequence Encoding.natural tail).length := Nat.one_le_pow _ _ (by decide)
    have sumBound : head+tail.sum<2^(head.size+(Encoding.sequence Encoding.natural tail).length+1) := by
      simp only [pow_add,pow_one]
      nlinarith
    have exponent : head.size+(Encoding.sequence Encoding.natural tail).length+1≤
        2*head.size+1+(Encoding.sequence Encoding.natural tail).length := by omega
    have bigger := Nat.pow_le_pow_right (by decide : 1≤2) exponent
    simp only [List.sum_cons,Encoding.sequence,List.length_append,Encoding.natural_length]
    exact sumBound.trans_le bigger
theorem row_sum_bits_le (row : Array Nat) :
    row.toList.sum.bits.length≤((Encoding.array Encoding.natural).encode row).length := by
  rw [Encoding.bits_length]
  apply (sum_size_le_sequence row.toList).trans
  simp only [Encoding.array,Encoding.transport,Encoding.list,List.length_append]
  omega
theorem messages_length_bound (n : Nat) (graph : Simulation.RoundGraph) (views : Fin n→Executable.Vista)
    (receiver : Fin n) (shape : Encoding.matrixShape n graph=true) :
    ((Encoding.list (Encoding.product Encoding.vista Encoding.natural)).encode
      (Executable.senderBundles (List.finRange n) (Encoding.matrixEdge graph n) views receiver)).length≤
      2*n+1+((Encoding.array Encoding.vista).encode (Array.ofFn views)).length+
        ((Encoding.array (Encoding.array Encoding.natural)).encode graph).length := by
  have graphSize : graph.size=n := by
    simp only [Encoding.matrixShape,Bool.and_eq_true,beq_iff_eq] at shape
    exact shape.1
  let pairs := physicalSenderPairs n graph views
  let messages := receivedPairs receiver.val pairs
  have same : messages=Executable.senderBundles (List.finRange n) (Encoding.matrixEdge graph n) views receiver := by
    exact receivedPairs_allAgents n graph views receiver
  have count := receivedPairs_length_le receiver.val pairs
  have code := receivedPairs_code_length_le receiver.val pairs
  rw [physicalSenderPairs_length] at count
  rw [physicalSenderPairs_views,physicalSenderPairs_rows n graph views graphSize] at code
  have size : messages.length.size≤ n :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans count
  rw [←same]
  change (Encoding.natural.encode messages.length++Encoding.sequence (Encoding.product Encoding.vista Encoding.natural) messages).length≤
    2*n+1+(Encoding.natural.encode (Array.ofFn views).toList.length++Encoding.sequence Encoding.vista (Array.ofFn views).toList).length+
      (Encoding.natural.encode graph.toList.length++Encoding.sequence (Encoding.array Encoding.natural) graph.toList).length
  change (Encoding.sequence (Encoding.product Encoding.vista Encoding.natural) messages).length≤ _ at code
  simp only [List.length_append,Encoding.natural_length]
  omega
end Counting.StackMachine.NetworkVista.Receiver
end


