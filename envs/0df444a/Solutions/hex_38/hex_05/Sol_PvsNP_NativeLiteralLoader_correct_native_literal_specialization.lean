-- Prove2me | solution 1 for PvsNP.NativeLiteralLoader.correct_native_literal_specialization
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-06T07:06:36.92112+00:00
-- url     : https://prove2.me/submissions/7c1d68f8-ccf5-49c5-9e6b-ba9e91b6e08b

import Definitions.hex_e0.hex_8c.Def_PvsNP_NativeLiteralLoader

set_option autoImplicit false

open Turing.MultiTapeTM.Universal PvsNP.NativeLiteralLoader

namespace PvsNP.NativeLiteralLoader

private theorem tape_after_write (bit : Bool) (previous : List Bool) :
    (literalTape previous).apply ⟨some (some bit.toNat), .neg⟩ = literalTape (bit :: previous) := by
  cases previous with
  | nil => rfl
  | cons a rest =>
    simp only [literalTape, Tape.apply, Tape.write, Tape.move, List.length_cons, Nat.cast_add,
      Nat.cast_one, List.tail_cons, List.headD_nil, List.map_cons, Option.elim_some]
    congr 1

private theorem input_initial (input : List Bool) :
    inputSymbol (input.map Bool.toNat) 1 = none ∨ inputSymbol (input.map Bool.toNat) 1 = some 0 ∨
      inputSymbol (input.map Bool.toNat) 1 = some 1 := by
  cases input with
  | nil => exact Or.inl rfl
  | cons bit rest =>
    cases bit
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)

private theorem tape_reads_blank (worker : Desc) (more : 0 < worker.tapes) (q : ℕ)
    (written : List Bool) :
    (loaded worker q written).workTapes.map Tape.read = List.replicate worker.tapes none := by
  have count : worker.tapes = (worker.tapes-1)+1 := by omega
  have head : (literalTape written).read = none := by cases written <;> rfl
  change (literalTape written :: List.replicate (worker.tapes-1) blankTape).map Tape.read = _
  rw [List.map_cons, head, List.map_replicate]
  have tail : blankTape.read = none := rfl
  rw [tail, ← List.replicate_succ, ← count]

private theorem not_found_of_state {table : List (Key × Act)} {key : Key}
    (exclude : ∀ row ∈ table, row.1.state ≠ key.state) :
    table.find? (·.1 = key) = none := by
  apply List.find?_eq_none.mpr
  intro row inTable matched
  exact exclude row inTable (congrArg Key.state (of_decide_eq_true matched))

private theorem dispatch_find (width q : ℕ) (action : Act) (input : List Bool) :
    let read := inputSymbol (input.map Bool.toNat) 1
    let key : Key := ⟨q, read, List.replicate width none⟩
    (dispatch width q action).find? (·.1 = key) = some (key, action) := by
  dsimp only
  rcases input_initial input with absent | zero | one
  · simp [dispatch, absent]
  · simp [dispatch, zero]
  · simp [dispatch, one]

private theorem step_dispatch (worker : Desc) (more : 0 < worker.tapes) (input : List Bool)
    (origin q : ℕ) (written : List Bool) (action : Act) (before after : List (Key × Act))
    (earlierRows : ∀ row ∈ before, row.1.state < q) :
    step {worker with q₀ := origin, table := before ++ dispatch worker.tapes q action ++ after}
      (input.map Bool.toNat) (loaded worker q written) =
        (action.apply (input.map Bool.toNat) (loaded worker q written), action.output) := by
  have missing :
      before.find? (·.1 = SCfg.key (loaded worker q written) (input.map Bool.toNat) q) = none :=
    not_found_of_state (fun row inTable => (earlierRows row inTable).ne)
  have first :
      (dispatch worker.tapes q action).find?
        (·.1 = SCfg.key (loaded worker q written) (input.map Bool.toNat) q) =
      some (SCfg.key (loaded worker q written) (input.map Bool.toNat) q, action) := by
    have key :
        SCfg.key (loaded worker q written) (input.map Bool.toNat) q =
          ⟨q, inputSymbol (input.map Bool.toNat) 1, List.replicate worker.tapes none⟩ := by
      change Key.mk q (inputSymbol (input.map Bool.toNat) 1)
        ((loaded worker q written).workTapes.map Tape.read) = _
      rw [tape_reads_blank worker more q written]
    rw [key]
    exact dispatch_find worker.tapes q action input
  unfold step
  change (match (before ++ dispatch worker.tapes q action ++ after).find?
      (·.1 = SCfg.key (loaded worker q written) (input.map Bool.toNat) q) with
    | none => ({loaded worker q written with state := none}, none)
    | some row => (row.2.apply (input.map Bool.toNat) (loaded worker q written), row.2.output)) = _
  simp [List.find?_append, missing, first]

private theorem dispatch_state {width q : ℕ} {action : Act} {row : Key × Act}
    (member : row ∈ dispatch width q action) : row.1.state = q := by
  simp [dispatch] at member
  rcases member with rfl | rfl | rfl <;> rfl

private theorem dispatches_from (worker : Desc) (more : 0 < worker.tapes) (input : List Bool)
    (origin : ℕ) (bits : List Bool) (before : List (Key × Act)) (q : ℕ) (done : List Bool)
    (lower : ∀ row ∈ before, row.1.state < q) :
    let d := {worker with q₀ := origin, table := before ++ loader worker.tapes worker.q₀ q bits ++ worker.table}
    (stepOut d (input.map Bool.toNat))^[bits.length+1] (loaded worker q done, []) =
      (loaded worker worker.q₀ (bits.reverse ++ done), []) := by
  induction bits generalizing before q done with
  | nil =>
    have actual := step_dispatch worker more input origin q done (handoff worker.q₀) before worker.table lower
    let d : Desc := {worker with q₀ := origin, table := before ++ dispatch worker.tapes q (handoff worker.q₀) ++ worker.table}
    change stepOut d
      (input.map Bool.toNat) (loaded worker q done, []) = (loaded worker worker.q₀ done, [])
    have atStep : step d (input.map Bool.toNat) (loaded worker q done) =
        ((handoff worker.q₀).apply (input.map Bool.toNat) (loaded worker q done), none) := actual
    unfold stepOut
    rw [atStep]
    simp [Act.apply, handoff, loaded, moveInput, applyTapes]
  | cons bit rest previous =>
    let action := writeBit bit (q+1)
    let before' := before ++ dispatch worker.tapes q action
    let d : Desc := {worker with q₀ := origin, table := before ++ loader worker.tapes worker.q₀ q (bit :: rest) ++ worker.table}
    have actual := step_dispatch worker more input origin q done action before
      (loader worker.tapes worker.q₀ (q+1) rest ++ worker.table) lower
    have atStep : step d (input.map Bool.toNat) (loaded worker q done) =
        (action.apply (input.map Bool.toNat) (loaded worker q done), action.output) := by
      simpa [d, loader, action, List.append_assoc] using actual
    have single : stepOut d (input.map Bool.toNat) (loaded worker q done, []) =
        (loaded worker (q+1) (bit :: done), []) := by
      unfold stepOut
      rw [atStep]
      simp [action, writeBit, Act.apply, loaded, moveInput, applyTapes]
      exact ⟨tape_after_write bit done, by cases List.replicate (worker.tapes - 1) blankTape <;> rfl⟩
    have extended : ∀ row ∈ before', row.1.state < q+1 := by
      intro row member
      rcases List.mem_append.mp member with first | atQ
      · exact (lower row first).trans (Nat.lt_succ_self _)
      · simp [dispatch_state atQ]
    have remaining := previous before' (q+1) (bit :: done) extended
    change (stepOut d (input.map Bool.toNat))^[rest.length+1+1] (loaded worker q done, []) = _
    rw [Function.iterate_succ_apply, single]
    simpa [d, before', loader, action, List.append_assoc] using remaining

/-- The literal occupies the first work tape after exactly one native
tick per bit plus one handoff tick. The original input head stays at one. -/
theorem handoff_exact (worker : Desc) (more : 0 < worker.tapes) (literal input : List Bool) :
    (stepOut (specialize worker literal) (input.map Bool.toNat))^[literal.length+1]
      (init (specialize worker literal), []) =
        (loaded worker worker.q₀ literal, []) := by
  have initLoaded : init (specialize worker literal) = loaded worker (boundary worker) [] := by
    have count : worker.tapes = (worker.tapes-1)+1 := by omega
    change SCfg.mk (some (boundary worker)) 1 (List.replicate worker.tapes blankTape) = _
    rw [count, List.replicate_succ]
    rfl
  rw [initLoaded]
  have result := dispatches_from worker more input (boundary worker) literal.reverse [] (boundary worker) []
    (by simp)
  simpa [specialize] using result

private theorem sum_bounds_member {entries : List ℕ} {value : ℕ} (member : value ∈ entries) :
    value ≤ entries.sum := by
  induction entries with
  | nil => simp at member
  | cons first rest previous =>
    rcases List.mem_cons.mp member with rfl | later
    · simp
    · have bound := previous later
      simp only [List.sum_cons]
      omega

private theorem target_below (worker : Desc) (row : Key × Act) (member : row ∈ worker.table)
    (q : ℕ) (target : row.2.state = some q) : q < boundary worker := by
  have inList : row.1.state + q ∈
      (worker.table.map fun r => r.1.state + r.2.state.getD 0) := by
    exact List.mem_map.mpr ⟨row, member, by simp [target]⟩
  have bound := sum_bounds_member inList
  unfold boundary
  omega

private def workerState (worker : Desc) (c : SCfg) : Prop :=
  ∀ q, c.state = some q → q < boundary worker

private theorem workerStep_state (worker : Desc) (x : List ℕ) (c : SCfg) :
    workerState worker (step worker x c).1 := by
  intro q live
  unfold step at live
  cases current : c.state with
  | none => simp [current] at live
  | some state =>
    cases found : worker.table.find? (·.1 = c.key x state) with
    | none => simp [current, found] at live
    | some row =>
      exact target_below worker row (List.mem_of_find?_eq_some found) q
        (by simpa [current, found, Act.apply] using live)

private theorem loader_states_ge {width target q : ℕ} {bits : List Bool} {row : Key × Act}
    (member : row ∈ loader width target q bits) : q ≤ row.1.state := by
  induction bits generalizing q with
  | nil => exact (dispatch_state member).ge
  | cons bit rest previous =>
    rcases List.mem_append.mp member with first | later
    · exact (dispatch_state first).ge
    · exact (Nat.le_succ q).trans (previous later)

private theorem worker_step_exact (worker : Desc) (literal : List Bool) (x : List ℕ) (c : SCfg)
    (valid : workerState worker c) : step (specialize worker literal) x c = step worker x c := by
  unfold step
  cases state : c.state with
  | none => rfl
  | some q =>
    have missing : (loader worker.tapes worker.q₀ (boundary worker) literal.reverse).find?
        (·.1 = c.key x q) = none := by
      apply not_found_of_state
      intro row member
      have high := loader_states_ge member
      have low := valid q state
      change row.1.state ≠ q
      omega
    simp [specialize, List.find?_append, missing]

/-- Once the prelude transfers control, native replay agrees exactly with
running the worker from the initialized first tape. -/
theorem worker_after_handoff (worker : Desc) (more : 0 < worker.tapes)
    (literal input : List Bool) (extra : ℕ) :
    (stepOut (specialize worker literal) (input.map Bool.toNat))^[extra+(literal.length+1)]
      (init (specialize worker literal), []) =
        (stepOut worker (input.map Bool.toNat))^[extra] (loaded worker worker.q₀ literal, []) := by
  let initial := (loaded worker worker.q₀ literal, ([] : List ℕ))
  let ordinary := stepOut worker (input.map Bool.toNat)
  have below (t : ℕ) : workerState worker ((ordinary^[t]) initial).1 := by
    cases t with
    | zero =>
      intro q eq
      have same : worker.q₀ = q := Option.some.inj eq
      unfold boundary
      omega
    | succ t =>
      rw [Function.iterate_succ_apply']
      exact workerStep_state _ _ _
  rw [Function.iterate_add_apply, handoff_exact worker more literal input]
  induction extra with
  | zero => rfl
  | succ t previous =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', previous]
    let snapshot := (ordinary^[t]) initial
    change stepOut (specialize worker literal) (input.map Bool.toNat) snapshot =
      stepOut worker (input.map Bool.toNat) snapshot
    have steps : step (specialize worker literal) (input.map Bool.toNat) snapshot.1 =
        step worker (input.map Bool.toNat) snapshot.1 :=
      worker_step_exact worker literal _ _ (below t)
    simp only [stepOut, steps]

private theorem read_loader_tail (width target q : ℕ) (bits : List Bool) (tail : List (Key × Act)) :
    readWrites (loader width target q bits ++ tail) = some bits := by
  induction bits generalizing q with
  | nil => rfl
  | cons bit rest previous =>
    cases bit <;> simp only [loader, dispatch, readWrites, writeBit, previous, List.cons_append,
      List.nil_append, Bool.toNat_false, Bool.toNat_true, Option.map_some]

/-- Literal recovery stops at the handoff. It is independent of the
worker table or of any rows subsequently appended to that table. -/
theorem read_specialized_literal (worker : Desc) (literal : List Bool) (extra : List (Key × Act)) :
    readLiteral ((specialize worker literal).table ++ extra) = some literal := by
  simp [readLiteral, specialize, List.append_assoc, read_loader_tail]

theorem loader_row_count (width target q : ℕ) (bits : List Bool) :
    (loader width target q bits).length = 3 * (bits.length+1) := by
  induction bits generalizing q with
  | nil => rfl
  | cons bit rest previous =>
    simp [loader, dispatch, previous]
    omega

end PvsNP.NativeLiteralLoader

theorem solution (worker : Desc) (positive : 0 < worker.tapes) (literal input : List Bool) :
    (∀ extra : ℕ,
      (stepOut (specialize worker literal) (input.map Bool.toNat))^[extra+(literal.length+1)]
        (init (specialize worker literal), []) =
      (stepOut worker (input.map Bool.toNat))^[extra] (loaded worker worker.q₀ literal, [])) ∧
    (∀ suffix : List (Key × Act), readLiteral ((specialize worker literal).table ++ suffix) = some literal) :=
  ⟨PvsNP.NativeLiteralLoader.worker_after_handoff worker positive literal input,
    PvsNP.NativeLiteralLoader.read_specialized_literal worker literal⟩

#print axioms solution
