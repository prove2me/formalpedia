-- Prove2me | solution 1 for P06_AndPortCrossingProjectionResult
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T11:57:16.412166+00:00
-- url     : https://prove2.me/submissions/37add570-baa8-4a73-bbe5-30b05ad33b54

import Definitions.hex_60.hex_a1.Def_P06_AndPortCrossingEqualityProjection

namespace TreewidthEncoding

private theorem separatedInput_left {V : Type*} [DecidableEq V]
    (leftSide rightSide : Finset V) (x : {v // v ∈ rightSide} → Bool)
    {v : V} (hv : v ∈ leftSide) : separatedInput leftSide rightSide x v = true := by
  simp [separatedInput, hv]

private theorem separatedInput_right {V : Type*} [DecidableEq V]
    (leftSide rightSide : Finset V) (x : {v // v ∈ rightSide} → Bool)
    (hDisjoint : Disjoint leftSide rightSide) {v : V} (hv : v ∈ rightSide) :
    separatedInput leftSide rightSide x v = x ⟨v, hv⟩ := by
  have hnot : v ∉ leftSide := by
    intro hleft
    exact (Finset.disjoint_left.mp hDisjoint) hleft hv
  simp [separatedInput, hnot, hv]

private theorem fixed_left_and_projected_outputs_eq_right_inputs
    {V E R : Type*}
    (source target : E → V)
    (encoded : (V → Bool) → (E → Bool) → Prop)
    (inputFor : (R → Bool) → V → Bool) (witness : R → E)
    (hExact : ExactAndProjection source target encoded)
    (hLeftOne : ∀ x r, inputFor x (source (witness r)) = true)
    (hRightPort : ∀ x r, inputFor x (target (witness r)) = x r) :
    ∀ x z, observedProjection encoded inputFor witness x z ↔ z = x := by
  intro x z
  constructor
  · rintro ⟨output, hencoded, hobs⟩
    have hand := (hExact (inputFor x) output).mp hencoded
    funext r
    rw [← hobs r, hand (witness r), hLeftOne x r, hRightPort x r]
    rfl
  · intro hz
    refine ⟨fun e => inputFor x (source e) && inputFor x (target e), ?_, ?_⟩
    · exact (hExact (inputFor x) _).mpr (fun e => rfl)
    · intro r
      change (inputFor x (source (witness r)) &&
        inputFor x (target (witness r))) = z r
      rw [hLeftOne x r, hRightPort x r, Bool.true_and, hz]

private theorem selected_edge_witness_injective
    {V E R : Type*}
    (target : E → V) (rightVertex : R → V) (witness : R → E)
    (hEndpoint : ∀ r, target (witness r) = rightVertex r)
    (hRightInjective : Function.Injective rightVertex) :
    Function.Injective witness := by
  intro r q hw
  apply hRightInjective
  calc
    rightVertex r = target (witness r) := (hEndpoint r).symm
    _ = target (witness q) := congrArg target hw
    _ = rightVertex q := hEndpoint q

end TreewidthEncoding

open TreewidthEncoding

/-- Exact port-level crossing equality projection and distinct edge witnesses.
This result is a component only: it assumes the complete projected AND
specification, and derives neither CNF rectangle coverage nor a treewidth
bound. -/
theorem solution
    {V E : Type*} [DecidableEq V]
    (leftSide rightSide : Finset V)
    (source target : E → V)
    (encoded : (V → Bool) → (E → Bool) → Prop)
    (witness : {v // v ∈ rightSide} → E) :
    AndPortCrossingEqualityProjectionStatement leftSide rightSide
      source target encoded witness := by
  intro hDisjoint hSource hTarget hExact
  let inputFor := separatedInput leftSide rightSide
  have hLeftOne : ∀ x r, inputFor x (source (witness r)) = true := by
    intro x r
    exact separatedInput_left leftSide rightSide x (hSource r)
  have hRightPort : ∀ x r, inputFor x (target (witness r)) = x r := by
    intro x r
    rw [hTarget r]
    exact separatedInput_right leftSide rightSide x hDisjoint r.2
  refine ⟨?_, ?_⟩
  · exact selected_edge_witness_injective target Subtype.val witness hTarget
      Subtype.val_injective
  · exact fixed_left_and_projected_outputs_eq_right_inputs source target
      encoded inputFor witness hExact hLeftOne hRightPort

#print axioms _root_.solution
