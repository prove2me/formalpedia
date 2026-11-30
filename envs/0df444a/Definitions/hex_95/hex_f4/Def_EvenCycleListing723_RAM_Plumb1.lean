-- Prove2me | Definitions.hex_95.hex_f4.Def_EvenCycleListing723_RAM_Plumb1
-- name    : EvenCycleListing723_RAM_Plumb1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T07:15:00.857351+00:00
-- url     : https://prove2.me/theorems/95f4ef63-e5ff-569d-90fb-6beed9009dff
-- title:
--   Word-RAM plumbing I: instruction translation and accept patching
-- statement:
--   Translation $\mathrm{tr}$ between the compiler's instruction type and the mission's identical word-RAM instruction type, with $\mathrm{exec}(P.\mathrm{map}\,\mathrm{tr}) = \mathrm{exec}(P)$, and a simulation lemma: replacing every `accept` of a program by a conditional jump preserves an accepting run up to the jump point, with the same memory.
--
--   **Formalization Note** Supporting module of the formal proof of `EvenCycleListing723.Main.ram_listing`.
-- source:
--   Neha Pant and Virginia Vassilevska Williams, Listing Even Cycles Even Faster, STOC 2027 submission #723, pp.4-8 (Section 3, Lemma 3.1, proof of Theorem 1.1), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/723.pdf; color coding: Alon-Yuster-Zwick JACM 1995

import Theorems.hex_24.hex_f9.Thm_Light_Compiler_compileProgram_correct
import Definitions.hex_75.hex_4e.Def_EvenCycleListing723_Main_Execution

set_option autoImplicit false

namespace ECL

/-- Translation of the compiler's instruction type to the mission's identical instruction type. -/
def tr : EndStatement.Instr → TrulySubcubicAPSP.Instr
  | .one i => .one i
  | .add i j k => .add i j k
  | .sub i j k => .sub i j k
  | .mul i j k => .mul i j k
  | .load i j => .load i j
  | .store i j => .store i j
  | .bltz i l => .bltz i l
  | .accept => .accept
  | .reject => .reject

theorem getD_map_tr (P : List EndStatement.Instr) (pc : ℕ) :
    (P.map tr).getD pc .reject = tr (P.getD pc .reject) := by
  rw [show (TrulySubcubicAPSP.Instr.reject) = tr .reject from rfl, List.getD_map]

theorem exec_tr {W : ℕ} (P : List EndStatement.Instr) :
    ∀ (t pc : ℕ) (m : ℤ → BitVec W),
      TrulySubcubicAPSP.exec (P.map tr) t pc m = EndStatement.exec P t pc m := by
  intro t
  induction t with
  | zero => intro pc m; rfl
  | succ t ih =>
    intro pc m
    simp only [TrulySubcubicAPSP.exec, EndStatement.exec, getD_map_tr]
    cases P.getD pc .reject <;> simp [tr, ih]

/-- Replace every `accept` by a jump to `L` taken when cell `c` is negative. -/
def fixAcc (c : ℤ) (L : ℕ) : EndStatement.Instr → EndStatement.Instr
  | .accept => .bltz c L
  | i => i

theorem getD_append_left' (P Q : List EndStatement.Instr) (pc : ℕ) (h : pc < P.length) :
    (P ++ Q).getD pc .reject = P.getD pc .reject := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

/-- Simulation: a run of `P` that accepts becomes, in the patched program, a run that reaches the
position of the accept with the same memory. -/
theorem exec_patched {W : ℕ} (P Q : List EndStatement.Instr) (c : ℤ) (L : ℕ) :
    ∀ (t pc : ℕ) (m m' : ℤ → BitVec W), EndStatement.exec P t pc m = some (true, m') →
      ∃ t₁ pc₁, t₁ < t ∧ pc₁ < P.length ∧ P.getD pc₁ .reject = .accept ∧
        ∀ f, EndStatement.exec ((P.map (fixAcc c L)) ++ Q) (t₁ + f) pc m =
          EndStatement.exec ((P.map (fixAcc c L)) ++ Q) f pc₁ m' := by
  intro t
  induction t with
  | zero => intro pc m m' h; simp [EndStatement.exec] at h
  | succ t ih =>
    intro pc m m' h
    by_cases hpc : pc < P.length
    · have hget : ((P.map (fixAcc c L)) ++ Q).getD pc .reject = fixAcc c L (P.getD pc .reject) := by
        rw [getD_append_left' _ _ _ (by simpa using hpc)]
        rw [show (EndStatement.Instr.reject) = fixAcc c L .reject from rfl, List.getD_map]
        simp [List.getD_eq_getElem?_getD, hpc, fixAcc]
      simp only [EndStatement.exec] at h
      revert h hget
      cases hP : P.getD pc .reject with
      | accept =>
        intro h _
        simp at h
        obtain rfl := h
        exact ⟨0, pc, by omega, hpc, hP, fun f => by simp⟩
      | reject => intro h; simp at h
      | one i =>
        intro h hget
        obtain ⟨t₁, pc₁, h1, h2, h3, h4⟩ := ih _ _ _ h
        refine ⟨t₁ + 1, pc₁, by omega, h2, h3, fun f => ?_⟩
        rw [show t₁ + 1 + f = (t₁ + f) + 1 by omega, ← h4 f]
        simp only [EndStatement.exec, hget, fixAcc]
      | add i j k =>
        intro h hget
        obtain ⟨t₁, pc₁, h1, h2, h3, h4⟩ := ih _ _ _ h
        refine ⟨t₁ + 1, pc₁, by omega, h2, h3, fun f => ?_⟩
        rw [show t₁ + 1 + f = (t₁ + f) + 1 by omega, ← h4 f]
        simp only [EndStatement.exec, hget, fixAcc]
      | sub i j k =>
        intro h hget
        obtain ⟨t₁, pc₁, h1, h2, h3, h4⟩ := ih _ _ _ h
        refine ⟨t₁ + 1, pc₁, by omega, h2, h3, fun f => ?_⟩
        rw [show t₁ + 1 + f = (t₁ + f) + 1 by omega, ← h4 f]
        simp only [EndStatement.exec, hget, fixAcc]
      | mul i j k =>
        intro h hget
        obtain ⟨t₁, pc₁, h1, h2, h3, h4⟩ := ih _ _ _ h
        refine ⟨t₁ + 1, pc₁, by omega, h2, h3, fun f => ?_⟩
        rw [show t₁ + 1 + f = (t₁ + f) + 1 by omega, ← h4 f]
        simp only [EndStatement.exec, hget, fixAcc]
      | load i j =>
        intro h hget
        obtain ⟨t₁, pc₁, h1, h2, h3, h4⟩ := ih _ _ _ h
        refine ⟨t₁ + 1, pc₁, by omega, h2, h3, fun f => ?_⟩
        rw [show t₁ + 1 + f = (t₁ + f) + 1 by omega, ← h4 f]
        simp only [EndStatement.exec, hget, fixAcc]
      | store i j =>
        intro h hget
        obtain ⟨t₁, pc₁, h1, h2, h3, h4⟩ := ih _ _ _ h
        refine ⟨t₁ + 1, pc₁, by omega, h2, h3, fun f => ?_⟩
        rw [show t₁ + 1 + f = (t₁ + f) + 1 by omega, ← h4 f]
        simp only [EndStatement.exec, hget, fixAcc]
      | bltz i l =>
        intro h hget
        obtain ⟨t₁, pc₁, h1, h2, h3, h4⟩ := ih _ _ _ h
        refine ⟨t₁ + 1, pc₁, by omega, h2, h3, fun f => ?_⟩
        rw [show t₁ + 1 + f = (t₁ + f) + 1 by omega, ← h4 f]
        simp only [EndStatement.exec, hget, fixAcc]
    · simp only [EndStatement.exec] at h
      have : P.getD pc .reject = .reject := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : P.length ≤ pc)]
      rw [this] at h
      simp at h

end ECL


