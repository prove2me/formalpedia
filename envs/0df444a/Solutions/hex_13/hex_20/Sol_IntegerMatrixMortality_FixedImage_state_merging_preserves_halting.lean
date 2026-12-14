-- Prove2me | solution 1 for IntegerMatrixMortality.FixedImage.state_merging_preserves_halting
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:58:41.195211+00:00
-- url     : https://prove2.me/submissions/7e9cc3dc-cd00-4a2c-b61d-d69357198d8f

import Definitions.hex_fb.hex_9e.Def_IntegerMatrixMortality_FixedImage_ScanInterfaces

set_option autoImplicit false

open IntegerMatrixMortality.FixedImage

namespace P2M_13208154

lemma len_filter_sort (s : Finset ℕ) (f : ℕ → Bool) :
    ((s.sort (· ≤ ·)).filter f).length = (s.filter (fun q => f q = true)).card := by
  rw [Finset.card_def, Finset.filter_val, ← Finset.sort_eq s (· ≤ ·), Multiset.filter_coe,
    Multiset.coe_card]
  simp

theorem part3 : instructionCounts U uStates = (88,73,80,28) := by
  unfold instructionCounts
  simp only [len_filter_sort]
  decide +kernel

/-- `U` applied to a merged state is the merged image of `U2`, for every state. -/
lemma key (q : ℕ) : U (mergeState q) = mapInstruction mergeState (U2 q) := by
  by_cases h : q = 150 ∨ q = 270 ∨ q = 151 ∨ q = 271 ∨ q = 230 ∨ q = 256 ∨ q = 231 ∨ q = 257
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · have hm : mergeState q = q := by
      unfold mergeState
      simp only [not_or] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
      simp [h1, h2, h3, h4, h5, h6, h7, h8]
    rw [U, hm, hm]

/-- Projection of configurations along `mergeState`. -/
def proj (x : MachineConfig) : MachineConfig := (mergeState x.1, x.2.1, x.2.2)

lemma next_proj (x : MachineConfig) : machineNext U (proj x) = (machineNext U2 x).map proj := by
  obtain ⟨q, a, b⟩ := x
  simp only [machineNext, proj, key]
  cases hq : U2 q with
  | inc c r => cases c <;> simp [mapInstruction, proj]
  | dec c r s =>
    cases c
    · by_cases ha : a = 0 <;> simp [mapInstruction, proj, ha]
    · by_cases hb : b = 0 <;> simp [mapInstruction, proj, hb]
  | halt => simp [mapInstruction]

lemma lift_U2 {x y : MachineConfig}
    (h : Relation.ReflTransGen (fun a b => machineNext U2 a = some b) x y) :
    Relation.ReflTransGen (fun a b => machineNext U a = some b) (proj x) (proj y) := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact ih.tail (by rw [next_proj, hbc]; rfl)

lemma lower_U {x y : MachineConfig}
    (h : Relation.ReflTransGen (fun a b => machineNext U a = some b) (proj x) y) :
    ∃ x', Relation.ReflTransGen (fun a b => machineNext U2 a = some b) x x' ∧ y = proj x' := by
  induction h with
  | refl => exact ⟨x, .refl, rfl⟩
  | tail _ hbc ih =>
    obtain ⟨x', hx', rfl⟩ := ih
    rw [next_proj] at hbc
    cases hn : machineNext U2 x' with
    | none => rw [hn] at hbc; simp at hbc
    | some x'' =>
      rw [hn] at hbc
      simp only [Option.map_some, Option.some.injEq] at hbc
      exact ⟨x'', hx'.tail hn, hbc.symm⟩

lemma mergeState_eq_278 (q : ℕ) (h : mergeState q = 278) : q = 278 := by
  unfold mergeState at h
  split_ifs at h <;> omega

theorem part2 (u v : ℕ) : machineHalts U (1,u,v) ↔ machineHalts U2 (1,u,v) := by
  have h1 : proj (1,u,v) = (1,u,v) := by simp [proj, mergeState]
  constructor
  · rintro ⟨u', v', h⟩
    rw [← h1] at h
    obtain ⟨⟨q, a, b⟩, hx, hy⟩ := lower_U h
    simp only [proj, Prod.mk.injEq] at hy
    obtain ⟨hq, rfl, rfl⟩ := hy
    have := mergeState_eq_278 q hq.symm
    subst this
    exact ⟨u', v', hx⟩
  · rintro ⟨u', v', h⟩
    refine ⟨u', v', ?_⟩
    have h2 := lift_U2 h
    rw [h1] at h2
    have h3 : proj (278, u', v') = (278, u', v') := by simp [proj, mergeState]
    rwa [h3] at h2

end P2M_13208154

open P2M_13208154 in
theorem solution
    : (∀ q ∈ Finset.Icc 1 278, U (mergeState q) = mapInstruction mergeState (U2 q)) ∧
      (∀ u v : ℕ, machineHalts U (1,u,v) ↔ machineHalts U2 (1,u,v)) ∧
      instructionCounts U uStates = (88,73,80,28) :=
  ⟨fun q _ => key q, part2, part3⟩

