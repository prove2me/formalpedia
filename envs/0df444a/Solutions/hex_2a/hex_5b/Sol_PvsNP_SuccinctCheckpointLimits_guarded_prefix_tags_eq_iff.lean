-- Prove2me | solution 1 for PvsNP.SuccinctCheckpointLimits.guarded_prefix_tags_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T07:42:37.967145+00:00
-- url     : https://prove2.me/submissions/8f9956c6-6ded-4273-95bf-c7a647f9caaa

import Definitions.hex_5e.hex_f8.Def_NativeMcspGateSemantics

set_option autoImplicit false

open PvsNP.NativeMcspGateSemantics

namespace GuardedPrefixProof

private def beforeGate (g : Gate) (demanded : Finset ℕ) : Finset ℕ :=
  let earlier := (demanded.erase 0).image Nat.pred
  if 0 ∈ demanded then insert g.2.1 (insert g.2.2 earlier) else earlier

private theorem beforeGate_card_le (g : Gate) (demanded : Finset ℕ) :
    (beforeGate g demanded).card ≤ demanded.card + 1 := by
  classical
  let earlier := (demanded.erase 0).image Nat.pred
  have small : earlier.card ≤ (demanded.erase 0).card := Finset.card_image_le
  by_cases used : 0 ∈ demanded
  · change (if 0 ∈ demanded then insert g.2.1 (insert g.2.2 earlier) else earlier).card ≤ _
    rw [if_pos used]
    have one := Finset.card_insert_le (s := insert g.2.2 earlier) (a := g.2.1)
    have two := Finset.card_insert_le (s := earlier) (a := g.2.2)
    rw [Finset.card_erase_of_mem used] at small
    have positive := Finset.card_pos.mpr ⟨0, used⟩
    omega
  · change (if 0 ∈ demanded then insert g.2.1 (insert g.2.2 earlier) else earlier).card ≤ _
    rw [if_neg used]
    exact small.trans ((Finset.card_le_card (Finset.erase_subset 0 demanded)).trans (Nat.le_succ _))

private theorem gateValue_agrees (g : Gate) (w v : List Bool)
    (first : wireAt w g.2.1 = wireAt v g.2.1)
    (second : wireAt w g.2.2 = wireAt v g.2.2) : gateValue g w = gateValue g v := by
  unfold wireAt at first second
  simp only [gateValue, first, second]

private theorem beforeGate_agrees (g : Gate) (demanded : Finset ℕ) (w v : List Bool)
    (agrees : ∀ i ∈ beforeGate g demanded, wireAt w i = wireAt v i) :
    ∀ i ∈ demanded, wireAt (gateValue g w :: w) i = wireAt (gateValue g v :: v) i := by
  intro i hi
  cases i with
  | zero =>
    have first : g.2.1 ∈ beforeGate g demanded := by simp [beforeGate, hi]
    have second : g.2.2 ∈ beforeGate g demanded := by simp [beforeGate, hi]
    exact gateValue_agrees g w v (agrees _ first) (agrees _ second)
  | succ i =>
    have earlier : i ∈ (demanded.erase 0).image Nat.pred :=
      Finset.mem_image.mpr ⟨i.succ, Finset.mem_erase.mpr ⟨Nat.succ_ne_zero i, hi⟩, rfl⟩
    have present : i ∈ beforeGate g demanded := by
      unfold beforeGate
      split <;> simp [earlier]
    exact agrees i present

private def neededInputs : List Gate → Finset ℕ → Finset ℕ
  | [], demanded => demanded
  | g :: rest, demanded => beforeGate g (neededInputs rest demanded)

private theorem neededInputs_card_le (gs : List Gate) (demanded : Finset ℕ) :
    (neededInputs gs demanded).card ≤ demanded.card + gs.length := by
  induction gs with
  | nil => simp [neededInputs]
  | cons g rest ih =>
    have update := beforeGate_card_le g (neededInputs rest demanded)
    simp only [neededInputs, List.length_cons]
    omega

private theorem neededInputs_agree (gs : List Gate) (demanded : Finset ℕ) (w v : List Bool)
    (agrees : ∀ i ∈ neededInputs gs demanded, wireAt w i = wireAt v i) :
    ∀ i ∈ demanded, wireAt (evalRegisters gs w) i = wireAt (evalRegisters gs v) i := by
  induction gs generalizing w v with
  | nil => exact agrees
  | cons g rest ih =>
    have prior := beforeGate_agrees g (neededInputs rest demanded) w v agrees
    exact ih (gateValue g w :: w) (gateValue g v :: v) prior

/-- The default circuit output reads at most one more original wire than
there are gates, even when names and outputs are represented by registers. -/
theorem native_eval_has_small_input_support (gs : List Gate) :
    ∃ support : Finset ℕ, support.card ≤ gs.length + 1 ∧
      ∀ (w v : List Bool), (∀ i ∈ support, wireAt w i = wireAt v i) →
        eval gs w = eval gs v := by
  let support := neededInputs gs {0}
  refine ⟨support, ?_, ?_⟩
  · have size := neededInputs_card_le gs {0}
    simpa [support, Nat.add_comm] using size
  · intro w v same
    have equal := neededInputs_agree gs {0} w v same 0 (Finset.mem_singleton_self 0)
    simpa [eval, wireAt, List.head?_eq_getElem?] using equal

/-- Flipping this input coordinate can change a table value. -/
def essential {n : ℕ} (f : Table n) (i : Fin n) : Prop :=
  ∃ a, f (Function.update a i (!(a i))) ≠ f a

private theorem wireAt_ofFn' {n : ℕ} (a : Fin n → Bool) (j : ℕ) :
    wireAt (List.ofFn a) j = if h : j < n then a ⟨j, h⟩ else false := by
  simp only [wireAt, List.getElem?_ofFn]
  split <;> rfl

/-- A bounded native two-input gate list can use at most its size plus one
essential raw variables. -/
theorem native_gate_bound_essential_count {n s : ℕ} {f : Table n}
    (fit : gateBound f s) (coordinates : Finset (Fin n))
    (used : ∀ i ∈ coordinates, essential f i) :
    coordinates.card ≤ s + 1 := by
  obtain ⟨gs, gateCost, computes⟩ := fit
  obtain ⟨support, supportSize, depends⟩ := native_eval_has_small_input_support gs
  have contains : coordinates.image Fin.val ⊆ support := by
    intro j picked
    obtain ⟨i, present, rfl⟩ := Finset.mem_image.mp picked
    by_contra omitted
    obtain ⟨a, changes⟩ := used i present
    apply changes
    rw [← computes, ← computes]
    apply depends
    intro k hk
    rw [wireAt_ofFn', wireAt_ofFn']
    by_cases inside : k < n
    · have other : (⟨k, inside⟩ : Fin n) ≠ i := fun eq => omitted (congrArg Fin.val eq ▸ hk)
      simp [inside, Function.update_of_ne other]
    · simp [inside]
  have enough := Finset.card_le_card contains
  rw [Finset.card_image_of_injective _ Fin.val_injective] at enough
  exact (enough.trans supportSize).trans (Nat.add_le_add_right gateCost 1)

/-- A table whose upper half is a payload conjunction and whose lower half
is a guarded succinct predicate. -/
def guardedSplit {n m : ℕ} (z u : Fin n) (payload : Fin m ↪ Fin n)
    (psi : Table n) (a : Fin n → Bool) : Bool :=
  if a z then decide (∀ j, a (payload j) = true) else a u && psi a

private theorem payload_essential {n m : ℕ} {z u : Fin n} {payload : Fin m ↪ Fin n}
    {psi : Table n} (j : Fin m) (different : z ≠ payload j) :
    essential (guardedSplit z u payload psi) (payload j) := by
  let a : Fin n → Bool := fun _ => true
  refine ⟨a, ?_⟩
  have before : guardedSplit z u payload psi a = true := by simp [guardedSplit, a]
  have zUnchanged : Function.update a (payload j) (!(a (payload j))) z = true := by
    simp [a, Function.update_of_ne different]
  have broken : ¬∀ k, Function.update a (payload j) (!(a (payload j))) (payload k) = true := by
    intro wanted
    have atJ := wanted j
    simp [a] at atJ
  rw [before]
  simp [guardedSplit, zUnchanged, broken]

private theorem guard_essential {n m : ℕ} {z u : Fin n} {payload : Fin m ↪ Fin n}
    {psi : Table n} (different : z ≠ u)
    (sat : ∃ a : Fin n → Bool, a z = false ∧ a u = true ∧ psi a = true) :
    essential (guardedSplit z u payload psi) u := by
  obtain ⟨a, low, on, good⟩ := sat
  refine ⟨a, ?_⟩
  have before : guardedSplit z u payload psi a = true := by simp [guardedSplit, low, on, good]
  rw [before]
  simp [guardedSplit, Function.update_of_ne different, low, on]

private theorem selector_essential {n m : ℕ} {z u : Fin n} {payload : Fin m ↪ Fin n}
    {psi : Table n} (different : z ≠ u) (guardFree : ∀ j, payload j ≠ u) :
    essential (guardedSplit z u payload psi) z := by
  let a : Fin n → Bool := Function.update (fun _ => true) u false
  refine ⟨a, ?_⟩
  have high : a z = true := by simp [a, Function.update_of_ne different]
  have payloads : ∀ k, a (payload k) = true := by
    intro k
    simp [a, Function.update_of_ne (guardFree k)]
  have before : guardedSplit z u payload psi a = true := by
    unfold guardedSplit
    rw [if_pos high]
    exact decide_eq_true payloads
  rw [before]
  simp [guardedSplit, high, Function.update_of_ne different.symm, a]

/-- On a satisfiable guarded lower half, the resulting full table exceeds
an `m`-gate budget by its `m+2` essential variables. -/
theorem guardedSplit_exceeds_gate_bound {n m : ℕ} (z u : Fin n) (payload : Fin m ↪ Fin n)
    (psi : Table n) (different : z ≠ u) (selectorFree : ∀ j, payload j ≠ z)
    (guardFree : ∀ j, payload j ≠ u)
    (sat : ∃ a : Fin n → Bool, a z = false ∧ a u = true ∧ psi a = true) :
    ¬ gateBound (guardedSplit z u payload psi) m := by
  classical
  intro fits
  let indices := Finset.univ.map payload
  let needed := insert z (insert u indices)
  have unpicked : u ∉ indices := by
    intro present
    obtain ⟨j, _, eq⟩ := Finset.mem_map.mp present
    exact guardFree j eq
  have zUnpicked : z ∉ insert u indices := by
    intro present
    rcases Finset.mem_insert.mp present with same | present
    · exact different same
    · obtain ⟨j, _, eq⟩ := Finset.mem_map.mp present
      exact selectorFree j eq
  have enough : needed.card = m + 2 := by
    change (insert z (insert u indices)).card = _
    rw [Finset.card_insert_of_notMem zUnpicked, Finset.card_insert_of_notMem unpicked]
    simp [indices]
  have active : ∀ i ∈ needed, essential (guardedSplit z u payload psi) i := by
    intro i occurs
    rcases Finset.mem_insert.mp occurs with same | inRest
    · subst i
      exact selector_essential different guardFree
    · rcases Finset.mem_insert.mp inRest with same | inPayload
      · subst i
        exact guard_essential different sat
      · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp inPayload
        exact payload_essential j (Ne.symm (selectorFree j))
  have bound := native_gate_bound_essential_count fits needed active
  omega

private def conjoinTail : List ℕ → ℕ → List Gate
  | [], _ => []
  | i :: rest, already => (3, 0, already+i) :: conjoinTail rest (already+1)

private theorem conjoinTail_length (indices : List ℕ) (already : ℕ) :
    (conjoinTail indices already).length = indices.length := by
  induction indices generalizing already with
  | nil => rfl
  | cons i rest ih => simp [conjoinTail, ih]

private theorem conjoinTail_correct (indices : List ℕ) (already w : List Bool) :
    eval (conjoinTail indices already.length) (already++w) =
      (wireAt (already++w) 0 && indices.all (wireAt w)) := by
  induction indices generalizing already with
  | nil => simp [conjoinTail, eval, evalRegisters, wireAt, List.head?_eq_getElem?]
  | cons i rest ih =>
    let value := gateValue (3,0,already.length+i) (already++w)
    change eval (conjoinTail rest (already.length+1)) (value :: (already++w)) = _
    rw [show already.length+1 = (value::already).length by rfl]
    change eval (conjoinTail rest (value::already).length) ((value::already)++w) = _
    rw [ih (value::already)]
    have step : value = (wireAt (already++w) 0 && wireAt w i) := by
      simp [value, gateValue, wireAt, List.getElem?_append_right (Nat.le_add_right _ _)]
    change (value && rest.all (wireAt w)) = _
    rw [step, Bool.and_assoc]
    rfl

/-- Conjoining a selected input list onto the original first wire takes
one native AND per selected input. -/
theorem first_wire_and_payload_fits {n m : ℕ} (positive : 0 < n) (payload : Fin m ↪ Fin n) :
    gateBound (fun a => a ⟨0,positive⟩ && decide (∀ j, a (payload j) = true)) m := by
  let indices := List.ofFn (fun j => (payload j).val)
  refine ⟨conjoinTail indices 0, ?_, ?_⟩
  · simp [conjoinTail_length, indices]
  · intro a
    have compiled := conjoinTail_correct indices [] (List.ofFn a)
    change eval (conjoinTail indices 0) (List.ofFn a) = _ at compiled
    have zero : wireAt (List.ofFn a) 0 = a ⟨0,positive⟩ := by simp [wireAt_ofFn', positive]
    have all : indices.all (wireAt (List.ofFn a)) = decide (∀ j, a (payload j) = true) := by
      apply Bool.eq_iff_iff.mpr
      simp only [indices, List.all_eq_true, List.mem_ofFn, decide_eq_true_eq]
      constructor
      · intro yes j
        have atJ := yes (payload j).val ⟨j,rfl⟩
        simpa [wireAt_ofFn', (payload j).isLt] using atJ
      · rintro yes i ⟨j,rfl⟩
        simpa [wireAt_ofFn', (payload j).isLt] using yes j
    rw [compiled, List.nil_append, zero, all]

/-- With the highest input wire as the half selector, the guarded
split construction is a native YES exactly when its old guard is zero. -/
theorem guardedSplit_fits_iff_no_guard {n m : ℕ} (positive : 0 < n) (u : Fin n)
    (payload : Fin m ↪ Fin n) (psi : Table n) (different : (⟨0,positive⟩ : Fin n) ≠ u)
    (selectorFree : ∀ j, payload j ≠ ⟨0,positive⟩) (guardFree : ∀ j, payload j ≠ u) :
    gateBound (guardedSplit ⟨0,positive⟩ u payload psi) m ↔
      ¬ ∃ a : Fin n → Bool, a ⟨0,positive⟩ = false ∧ a u = true ∧ psi a = true := by
  constructor
  · intro fits sat
    exact guardedSplit_exceeds_gate_bound ⟨0,positive⟩ u payload psi different selectorFree guardFree sat fits
  · intro impossible
    have same : guardedSplit ⟨0,positive⟩ u payload psi =
        (fun (a : Fin n → Bool) => a ⟨0,positive⟩ && decide (∀ j, a (payload j) = true)) := by
      funext a
      cases z : a ⟨0,positive⟩ with
      | true => simp [guardedSplit, z]
      | false =>
        have old : (a u && psi a) = false := by
          cases on : a u <;> cases truth : psi a <;> simp
          exact (impossible ⟨a, z, on, truth⟩).elim
        simp [guardedSplit, z, old]
    rw [same]
    exact first_wire_and_payload_fits positive payload

/-- A sufficient checkpoint tag that identifies equal prefixes must
separate a pair distinguished by any common continuation. -/
theorem tag_comparison_iff {Prefix Suffix Tag : Type}
    (accepts : Prefix → Suffix → Prop) (tag : Prefix → Tag)
    (sound : ∀ p q, tag p = tag q → ∀ suffix, accepts p suffix ↔ accepts q suffix)
    (zero candidate : Prefix) (continuation : Suffix) (caseProperty : Prop)
    (sameIf : caseProperty → candidate = zero)
    (zeroAccepts : accepts zero continuation)
    (rejectsOtherwise : ¬caseProperty → ¬accepts candidate continuation) :
    tag candidate = tag zero ↔ caseProperty := by
  constructor
  · intro equal
    by_contra fails
    exact rejectsOtherwise fails ((sound _ _ equal continuation).mpr zeroAccepts)
  · intro yes
    rw [sameIf yes]

/-- On two valid compressed prefixes, sufficient canonical tags decide
whether the guarded lower half contains a positive address. -/
theorem guarded_prefix_tags_eq_iff {n m : ℕ} {Tag : Type}
    (positive : 0 < n) (u : Fin n) (payload : Fin m ↪ Fin n) (psi : Table n)
    (different : (⟨0,positive⟩ : Fin n) ≠ u)
    (selectorFree : ∀ j, payload j ≠ ⟨0,positive⟩) (guardFree : ∀ j, payload j ≠ u)
    (oldFits : gateBound (fun a => a u && psi a) m) (zeroFits : gateBound (fun _ : Fin n → Bool => false) m)
    (tag : {table : Table n // gateBound table m} → Tag)
    (canonical : ∀ p q, (∀ a : Fin n → Bool, a ⟨0,positive⟩ = false → p.val a = q.val a) → tag p = tag q)
    (sound : ∀ p q, tag p = tag q → ∀ suffix : Table n,
      gateBound (fun a => if a ⟨0,positive⟩ then suffix a else p.val a) m ↔
        gateBound (fun a => if a ⟨0,positive⟩ then suffix a else q.val a) m) :
    tag ⟨(fun a => a u && psi a), oldFits⟩ = tag ⟨(fun _ => false), zeroFits⟩ ↔
      ¬ ∃ a : Fin n → Bool, a ⟨0,positive⟩ = false ∧ a u = true ∧ psi a = true := by
  let old : {table : Table n // gateBound table m} := ⟨(fun a => a u && psi a), oldFits⟩
  let zero : {table : Table n // gateBound table m} := ⟨(fun _ => false), zeroFits⟩
  let tail : Table n := fun a => decide (∀ j, a (payload j) = true)
  change tag old = tag zero ↔ _
  constructor
  · intro equal sat
    have yes : gateBound (fun a => if a ⟨0,positive⟩ then tail a else zero.val a) m := by
      convert first_wire_and_payload_fits positive payload using 1
      funext a
      cases a ⟨0,positive⟩ <;> simp [tail, zero]
    have falseYes := (sound old zero equal tail).mpr yes
    exact guardedSplit_exceeds_gate_bound ⟨0,positive⟩ u payload psi different selectorFree guardFree sat falseYes
  · intro unsat
    apply canonical old zero
    intro a low
    change (a u && psi a) = false
    cases uOn : a u <;> cases fits : psi a <;> simp
    exact (unsat ⟨a, low, uOn, fits⟩).elim

end GuardedPrefixProof

theorem solution {n m : ℕ} {Tag : Type}
    (positive : 0 < n) (u : Fin n) (payload : Fin m ↪ Fin n) (psi : Table n)
    (different : (⟨0,positive⟩ : Fin n) ≠ u)
    (selectorFree : ∀ j, payload j ≠ ⟨0,positive⟩) (guardFree : ∀ j, payload j ≠ u)
    (oldFits : gateBound (fun a => a u && psi a) m) (zeroFits : gateBound (fun _ : Fin n → Bool => false) m)
    (tag : {table : Table n // gateBound table m} → Tag)
    (canonical : ∀ p q, (∀ a : Fin n → Bool, a ⟨0,positive⟩ = false → p.val a = q.val a) → tag p = tag q)
    (sound : ∀ p q, tag p = tag q → ∀ suffix : Table n,
      gateBound (fun a => if a ⟨0,positive⟩ then suffix a else p.val a) m ↔
        gateBound (fun a => if a ⟨0,positive⟩ then suffix a else q.val a) m) :
    tag ⟨(fun a => a u && psi a), oldFits⟩ = tag ⟨(fun _ => false), zeroFits⟩ ↔
      ¬ ∃ a : Fin n → Bool, a ⟨0,positive⟩ = false ∧ a u = true ∧ psi a = true := by
  exact GuardedPrefixProof.guarded_prefix_tags_eq_iff positive u payload psi different selectorFree guardFree oldFits zeroFits tag canonical sound
