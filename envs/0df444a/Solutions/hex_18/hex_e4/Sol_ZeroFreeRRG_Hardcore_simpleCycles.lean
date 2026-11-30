-- Prove2me | solution 1 for ZeroFreeRRG.Hardcore.simpleCycles
-- status  : ACCEPTED   (prove)
-- author  : @furkandotpy
-- created : 2026-11-28T17:38:04.760649+00:00
-- url     : https://prove2.me/submissions/9bbd10f4-3d88-4f97-81e9-baa0694f7ec0

import Mathlib
import Definitions.hex_f3.hex_a1.Def_AFIsingKS_Matching
import Definitions.hex_5b.hex_59.Def_AFIsingKS_toGraph
import Definitions.hex_be.hex_2b.Def_ZeroFreeRRG_Hardcore_ConfigModel

open scoped Classical
open AFIsingKS ZeroFreeRRG.Hardcore

theorem solution {n d : ℕ} (M : Matching n d) :
    IsSimpleM M ↔ cycleCount M 1 = 0 ∧ cycleCount M 2 = 0 := by
  have hinv : ∀ x, M.1 (M.1 x) = x := fun x => M.2.1 x
  have hne : ∀ x, M.1 x ≠ x := fun x => M.2.2 x
  have hr1 : ∀ i : Fin 1, finRotate 1 i = i := fun i => Subsingleton.elim _ _
  have hr20 : finRotate 2 0 = 1 := by decide
  have hr21 : finRotate 2 1 = 0 := by decide
  -- Length-one cycle walks are exactly the sockets matched inside their own cloud.
  have mem1 : ∀ w : Fin 1 → Fin n × Fin d,
      w ∈ cycleWalks M 1 ↔ (M.1 (w 0)).1 = (w 0).1 := by
    intro w
    simp only [cycleWalks, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨-, h⟩
      have h0 := (h 0).1
      rwa [hr1] at h0
    · intro h
      refine ⟨fun i j _ => Subsingleton.elim i j, fun i => ?_⟩
      obtain rfl : i = 0 := Subsingleton.elim i 0
      rw [hr1]
      exact ⟨h, hne _⟩
  -- Length-two cycle walks are two distinct edges joining the same two distinct clouds.
  have mem2 : ∀ w : Fin 2 → Fin n × Fin d,
      w ∈ cycleWalks M 2 ↔ ((w 0).1 ≠ (w 1).1 ∧ (M.1 (w 0)).1 = (w 1).1 ∧ M.1 (w 0) ≠ w 1 ∧
        (M.1 (w 1)).1 = (w 0).1 ∧ M.1 (w 1) ≠ w 0) := by
    intro w
    simp only [cycleWalks, Finset.mem_filter, Finset.mem_univ, true_and, Fin.forall_fin_two,
      hr20, hr21]
    constructor
    · rintro ⟨hi, h0, h1⟩
      exact ⟨fun heq => absurd (hi heq) (by decide), h0.1, h0.2, h1.1, h1.2⟩
    · rintro ⟨h01, h0a, h0b, h1a, h1b⟩
      refine ⟨?_, ⟨h0a, h0b⟩, ⟨h1a, h1b⟩⟩
      intro i j hij
      fin_cases i <;> fin_cases j
      · rfl
      · exact absurd hij h01
      · exact absurd hij.symm h01
      · rfl
  have mem2' : ∀ a b : Fin n × Fin d, ![a, b] ∈ cycleWalks M 2 ↔
      (a.1 ≠ b.1 ∧ (M.1 a).1 = b.1 ∧ M.1 a ≠ b ∧ (M.1 b).1 = a.1 ∧ M.1 b ≠ a) := by
    intro a b
    rw [mem2]
    rfl
  constructor
  · -- A simple pairing has no length-one and no length-two cycle walks.
    rintro ⟨hloop, hpar⟩
    have e1 : cycleWalks M 1 = ∅ :=
      Finset.eq_empty_of_forall_notMem fun w hw => hloop (w 0) ((mem1 w).1 hw)
    have e2 : cycleWalks M 2 = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun w hw => ?_
      obtain ⟨-, h0a, -, h1a, h1b⟩ := (mem2 w).1 hw
      exact h1b (hpar (w 0) (M.1 (w 1)) h1a.symm (by rw [hinv]; exact h0a)).symm
    simp [cycleCount, e1, e2]
  · rintro ⟨c1, c2⟩
    have c1' : (cycleWalks M 1).card < 2 := by unfold cycleCount at c1; omega
    have c2' : (cycleWalks M 2).card < 4 := by unfold cycleCount at c2; omega
    -- A self-loop `{x, M x}` yields the two walks `x` and `M x`.
    have hloop : ∀ x : Fin n × Fin d, (M.1 x).1 ≠ x.1 := by
      intro x hx
      have hsub : ({fun _ => x, fun _ => M.1 x} : Finset (Fin 1 → Fin n × Fin d)) ⊆
          cycleWalks M 1 := by
        intro w hw
        rw [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact (mem1 _).2 hx
        · exact (mem1 _).2 (by simp only [hinv]; exact hx.symm)
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_pair (fun h => hne x (congrFun h 0).symm)] at hcard
      omega
    refine ⟨hloop, fun x y hxy hMxy => ?_⟩
    by_contra hxy'
    -- Two distinct sockets `x, y` of one cloud matched into one cloud: a parallel pair,
    -- which yields the four walks below.
    have huv : x.1 ≠ (M.1 x).1 := fun h => hloop x h.symm
    have hMne : M.1 x ≠ M.1 y := fun h => hxy' (M.1.injective h)
    have m1 : ![x, M.1 y] ∈ cycleWalks M 2 := (mem2' _ _).2
      ⟨by rw [← hMxy]; exact huv, hMxy, hMne, by rw [hinv]; exact hxy.symm,
        by rw [hinv]; exact fun h => hxy' h.symm⟩
    have m2 : ![y, M.1 x] ∈ cycleWalks M 2 := (mem2' _ _).2
      ⟨by rw [← hxy]; exact huv, hMxy.symm, fun h => hMne h.symm, by rw [hinv]; exact hxy,
        by rw [hinv]; exact hxy'⟩
    have m3 : ![M.1 x, y] ∈ cycleWalks M 2 := (mem2' _ _).2
      ⟨by rw [← hxy]; exact fun h => huv h.symm, by rw [hinv]; exact hxy, by rw [hinv]; exact hxy',
        hMxy.symm, fun h => hMne h.symm⟩
    have m4 : ![M.1 y, x] ∈ cycleWalks M 2 := (mem2' _ _).2
      ⟨by rw [← hMxy]; exact fun h => huv h.symm, by rw [hinv]; exact hxy.symm,
        by rw [hinv]; exact fun h => hxy' h.symm, hMxy, hMne⟩
    -- The four walks start at the four distinct sockets `x, y, M x, M y`.
    have key : ∀ a b c e : Fin n × Fin d, ![a, b] = ![c, e] → a = c :=
      fun a b c e h => congrFun h 0
    have hxMx : x ≠ M.1 x := fun h => huv (congrArg Prod.fst h)
    have hxMy : x ≠ M.1 y := fun h => huv (by rw [hMxy]; exact congrArg Prod.fst h)
    have hyMx : y ≠ M.1 x := fun h => huv (hxy.trans (congrArg Prod.fst h))
    have hyMy : y ≠ M.1 y := fun h => huv (hxy.trans ((congrArg Prod.fst h).trans hMxy.symm))
    have n3 : ![M.1 x, y] ≠ ![M.1 y, x] := fun h => hMne (key _ _ _ _ h)
    have n2 : ![y, M.1 x] ∉ ({![M.1 x, y], ![M.1 y, x]} : Finset (Fin 2 → Fin n × Fin d)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hyMx (key _ _ _ _ h), fun h => hyMy (key _ _ _ _ h)⟩
    have n1 : ![x, M.1 y] ∉
        ({![y, M.1 x], ![M.1 x, y], ![M.1 y, x]} : Finset (Fin 2 → Fin n × Fin d)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hxy' (key _ _ _ _ h), fun h => hxMx (key _ _ _ _ h),
        fun h => hxMy (key _ _ _ _ h)⟩
    have hcard : ({![x, M.1 y], ![y, M.1 x], ![M.1 x, y], ![M.1 y, x]} :
        Finset (Fin 2 → Fin n × Fin d)).card = 4 := by
      rw [Finset.card_insert_of_notMem n1, Finset.card_insert_of_notMem n2, Finset.card_pair n3]
    have hsub : ({![x, M.1 y], ![y, M.1 x], ![M.1 x, y], ![M.1 y, x]} :
        Finset (Fin 2 → Fin n × Fin d)) ⊆ cycleWalks M 2 := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact m1
      · exact m2
      · exact m3
      · exact m4
    have := Finset.card_le_card hsub
    omega
