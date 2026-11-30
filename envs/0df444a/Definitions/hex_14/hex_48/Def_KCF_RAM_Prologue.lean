-- Prove2me | Definitions.hex_14.hex_48.Def_KCF_RAM_Prologue
-- name    : KCF_RAM_Prologue
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T18:00:29.804313+00:00
-- url     : https://prove2.me/theorems/14480043-5a9f-4722-a249-2498d35f03c4
-- title:
--   A RAM prologue relocating the input
-- statement:
--   A fixed straight-line-plus-loop program (the prologue) that, starting from the machine's initial memory holding the input list $x$ of length $L$, copies the input to the region beginning at address $\mathrm{inBase}(L) = 16L + 64$, records $L$, $\mathrm{inBase}(L)$ and $\mathrm{inBase}(L) + L$ in registers 10, 11, 12, and leaves zeros above the copied input. Its exact running time $\mathrm{proCost}(L)$ and its correctness are proved.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Infrastructure for the CongruencyTU RAM model used by the mission's algorithmic statements (Definitions.Def_KColoringFaster_ListBootstrap_Algorithms: DetPolyComputes, RunBounded, outputAfter).

import Mathlib
import Definitions.hex_e6.hex_47.Def_KCF_RAM_Hoare

open Classical

/-! # The prologue: relocate the input above the scalar registers

On input `I` (stored as `R[0] = |I|`, `R[i+1] = I[i]`), with `L = |I| ≥ 1`, the prologue copies `I`
to the region starting at `inB = 16 L + 64`, and sets `R[10] = L`, `R[11] = inB`, `R[12] = inB + L`.
Every register at or above `inB + L` is `0` afterwards. Registers `0 … 63` are free scratch space. -/

namespace KColoringFaster.RAM

open CongruencyTU

theorem upd_ne {f : ℕ → ℤ} {a b : ℕ} {v : ℤ} (h : b ≠ a) : Function.update f a v b = f b :=
  Function.update_of_ne h v f

theorem upd_eq {f : ℕ → ℤ} {a b : ℕ} {v : ℤ} (h : b = a) : Function.update f a v b = v := by
  subst h; simp

theorem regOps_cons (i : Instr) (l : List Instr) (r : ℕ → ℤ) :
    regOps (i :: l) r = regOps l (HT.regOp i r) := rfl

theorem regOps_nil (r : ℕ → ℤ) : regOps [] r = r := rfl

theorem stepsOK_cons (W : ℕ) (i : Instr) (l : List Instr) (r : ℕ → ℤ) :
    StepsOK W (i :: l) r ↔ (AllBnd W r → AllBnd W (HT.regOp i r)) ∧ StepsOK W l (HT.regOp i r) :=
  Iff.rfl

theorem stepsOK_nil (W : ℕ) (r : ℕ → ℤ) : StepsOK W [] r ↔ True := Iff.rfl

/-- Phase A: free registers 1–5 by saving `I[j]` at `(8+j)L`, then `R[2] := 16L + 64`. -/
def proSegA : List Instr :=
  [.add 0 0 0, .add 0 0 0, .add 0 0 0, .store 0 1, .const 1 8, .div 0 0 1,
   .const 1 9, .mul 1 1 0, .store 1 2,
   .const 2 10, .mul 2 2 0, .store 2 3,
   .const 3 11, .mul 3 3 0, .store 3 4,
   .const 4 12, .mul 4 4 0, .store 4 5,
   .const 2 16, .mul 2 2 0, .const 3 64, .add 2 2 3]

/-- Copy the saved `I[j]` to `inB + j`. -/
def proSegB (j : ℕ) : List Instr :=
  [.const 1 (8 + j), .mul 1 1 0, .load 1 1, .const 3 j, .add 3 3 2, .store 3 1]

/-- Loop setup: `R[1] := 5`, `R[4] := 1`, `R[5] := L - 1`. -/
def proSegC : List Instr := [.const 1 5, .const 4 1, .sub 5 0 4]

/-- Straight-line part before the copy loop. -/
def proPre : List Instr :=
  proSegA ++ proSegB 0 ++ proSegB 1 ++ proSegB 2 ++ proSegB 3 ++ proSegB 4 ++ proSegC

/-- Copy loop body: `M[inB + i] := M[i + 1]`, `i := i + 1`. -/
def proBody : List Instr := [.add 3 1 4, .load 3 3, .add 0 1 2, .store 0 3, .add 1 1 4]

/-- Final setup. -/
def proPost : List Instr := [.add 10 5 4, .copy 11 2, .add 12 2 10]

/-- The prologue. -/
def prologue : Code :=
  .seq (Code.ofList proPre) (.seq (.loop 1 5 (Code.ofList proBody)) (Code.ofList proPost))

/-- The input in registers: `R[0] = L` and `R[i] = I[i-1]` for `1 ≤ i ≤ L`, zeros above. -/
def InputAt (I : List ℤ) (r : ℕ → ℤ) : Prop :=
  r 0 = I.length ∧ (∀ a, 1 ≤ a → a ≤ I.length → r a = I.getD (a - 1) 0) ∧
    ∀ a, I.length < a → r a = 0

/-- Input base address after the prologue. -/
def inBase (L : ℕ) : ℕ := 16 * L + 64

/-- State after the prologue. -/
def ProDone (I : List ℤ) (r : ℕ → ℤ) : Prop :=
  r 10 = I.length ∧ r 11 = inBase I.length ∧ r 12 = inBase I.length + I.length ∧
    (∀ j, j < I.length → r (inBase I.length + j) = I.getD j 0) ∧
    ∀ a, inBase I.length + I.length ≤ a → r a = 0

theorem inputAt_init (I : List ℤ) : InputAt I (initState I).reg := by
  refine ⟨by simp [initState], fun a h1 _ => by simp [initState]; omega, fun a h => ?_⟩
  simp only [initState]
  rw [if_neg (by omega), List.getD_eq_default _ _ (by omega)]

theorem regOps_append (l1 l2 : List Instr) (r : ℕ → ℤ) :
    regOps (l1 ++ l2) r = regOps l2 (regOps l1 r) := by simp [regOps, List.foldl_append]

theorem segA_facts (I : List ℤ) (r : ℕ → ℤ) (hL : 1 ≤ I.length) (hr : InputAt I r) :
    let rA := regOps proSegA r
    rA 0 = I.length ∧ rA 2 = inBase I.length ∧
      (∀ j, j < 5 → rA ((8 + j) * I.length) = I.getD j 0) ∧
      (∀ a, 6 ≤ a → a ≤ I.length → rA a = I.getD (a - 1) 0) ∧
      ∀ a, inBase I.length ≤ a → rA a = 0 := by
  obtain ⟨h0, hin, hz⟩ := hr
  set L := I.length with hLdef
  have hinB : inBase L = 16 * L + 64 := rfl
  intro rA
  have hj : ∀ j, j < 5 → r (j + 1) = I.getD j 0 := by
    intro j _
    rcases Nat.lt_or_ge j L with h | h
    · rw [hin (j + 1) (by omega) (by omega)]; simp
    · rw [hz (j + 1) (by omega), List.getD_eq_default _ _ (by omega)]
  have h1 := hj 0 (by omega); have h2 := hj 1 (by omega); have h3 := hj 2 (by omega)
  have h4 := hj 3 (by omega); have h5 := hj 4 (by omega)
  simp only [Nat.zero_add, Nat.reduceAdd] at h1 h2 h3 h4 h5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := omega) only [rA, proSegA, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h0]
    omega
  · simp (disch := omega) only [rA, proSegA, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h0]
    rw [hinB]; push_cast; omega
  · intro j hj
    interval_cases j <;>
    simp (disch := omega) only [rA, proSegA, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq,
      h0, h1, h2, h3, h4, h5]
  · intro a ha1 ha2
    simp (disch := omega) only [rA, proSegA, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h0]
    exact hin a (by omega) ha2
  · intro a ha
    simp (disch := omega) only [rA, proSegA, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h0]
    exact hz a (by omega)

theorem segB_facts (L j : ℕ) (hL : 1 ≤ L) (hj : j < 5) (r : ℕ → ℤ) (h0 : r 0 = L)
    (h2 : r 2 = inBase L) :
    let rB := regOps (proSegB j) r
    rB 0 = L ∧ rB 2 = inBase L ∧ rB (inBase L + j) = r ((8 + j) * L) ∧
      ∀ a, a ≠ 1 → a ≠ 3 → a ≠ inBase L + j → rB a = r a := by
  have hinB : inBase L = 16 * L + 64 := rfl
  interval_cases j <;>
  intro rB <;>
  refine ⟨?_, ?_, ?_, ?_⟩
  all_goals first
    | (simp (disch := omega) only [rB, proSegB, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq,
        h0, h2]; done)
    | (simp (disch := omega) only [rB, proSegB, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq,
        h0, h2]; congr 1 <;> push_cast <;> omega)
    | (intro a ha1 ha3 ha
       simp (disch := omega) only [rB, proSegB, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq,
         h0, h2])

theorem segC_facts (L : ℕ) (r : ℕ → ℤ) (h0 : r 0 = L) :
    let rC := regOps proSegC r
    rC 1 = 5 ∧ rC 4 = 1 ∧ rC 5 = (L : ℤ) - 1 ∧ ∀ a, a ≠ 1 → a ≠ 4 → a ≠ 5 → rC a = r a := by
  intro rC
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  simp (disch := omega) only [rC, proSegC, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h0] <;>
  intros <;>
  simp (disch := omega) only [upd_ne]

theorem proPre_facts (I : List ℤ) (r : ℕ → ℤ) (hL : 1 ≤ I.length) (hr : InputAt I r) :
    let r1 := regOps proPre r
    r1 1 = 5 ∧ r1 2 = inBase I.length ∧ r1 4 = 1 ∧ r1 5 = (I.length : ℤ) - 1 ∧
      (∀ j, j < 5 → r1 (inBase I.length + j) = I.getD j 0) ∧
      (∀ a, 6 ≤ a → a ≤ I.length → r1 a = I.getD (a - 1) 0) ∧
      ∀ a, inBase I.length + 5 ≤ a → r1 a = 0 := by
  intro r1
  have hinB2 : inBase I.length = 16 * I.length + 64 := rfl
  set L := I.length with hLdef
  have hinB : inBase L = 16 * L + 64 := rfl
  obtain ⟨a0, a2, a8, ain, az⟩ := segA_facts I r hL hr
  set rA := regOps proSegA r
  obtain ⟨b0, b2, b8, bo⟩ := segB_facts L 0 hL (by omega) rA a0 a2
  set rB0 := regOps (proSegB 0) rA
  obtain ⟨c0, c2, c8, co⟩ := segB_facts L 1 hL (by omega) rB0 b0 b2
  set rB1 := regOps (proSegB 1) rB0
  obtain ⟨d0, d2, d8, d_o⟩ := segB_facts L 2 hL (by omega) rB1 c0 c2
  set rB2 := regOps (proSegB 2) rB1
  obtain ⟨e0, e2, e8, eo⟩ := segB_facts L 3 hL (by omega) rB2 d0 d2
  set rB3 := regOps (proSegB 3) rB2
  obtain ⟨f0, f2, f8, fo⟩ := segB_facts L 4 hL (by omega) rB3 e0 e2
  set rB4 := regOps (proSegB 4) rB3
  obtain ⟨g1, g4, g5, go⟩ := segC_facts L rB4 f0
  have hr1 : r1 = regOps proSegC rB4 := by
    simp only [r1, proPre, regOps_append, rB4, rB3, rB2, rB1, rB0, rA]
  rw [hr1]
  refine ⟨g1, by rw [go 2 (by omega) (by omega) (by omega), f2], g4, g5, ?_, ?_, ?_⟩
  · intro j hj
    rw [go _ (by omega) (by omega) (by omega)]
    interval_cases j
    · rw [fo _ (by omega) (by omega) (by omega), eo _ (by omega) (by omega) (by omega),
        d_o _ (by omega) (by omega) (by omega), co _ (by omega) (by omega) (by omega), b8,
        a8 0 (by omega)]
    · rw [fo _ (by omega) (by omega) (by omega), eo _ (by omega) (by omega) (by omega),
        d_o _ (by omega) (by omega) (by omega), c8,
        bo _ (by omega) (by omega) (by omega), a8 1 (by omega)]
    · rw [fo _ (by omega) (by omega) (by omega), eo _ (by omega) (by omega) (by omega), d8,
        co _ (by omega) (by omega) (by omega), bo _ (by omega) (by omega) (by omega),
        a8 2 (by omega)]
    · rw [fo _ (by omega) (by omega) (by omega), e8, d_o _ (by omega) (by omega) (by omega),
        co _ (by omega) (by omega) (by omega), bo _ (by omega) (by omega) (by omega),
        a8 3 (by omega)]
    · rw [f8, eo _ (by omega) (by omega) (by omega), d_o _ (by omega) (by omega) (by omega),
        co _ (by omega) (by omega) (by omega), bo _ (by omega) (by omega) (by omega),
        a8 4 (by omega)]
  · intro a ha1 ha2
    rw [go a (by omega) (by omega) (by omega), fo a (by omega) (by omega) (by omega),
      eo a (by omega) (by omega) (by omega), d_o a (by omega) (by omega) (by omega),
      co a (by omega) (by omega) (by omega), bo a (by omega) (by omega) (by omega)]
    exact ain a ha1 ha2
  · intro a ha
    rw [go a (by omega) (by omega) (by omega), fo a (by omega) (by omega) (by omega),
      eo a (by omega) (by omega) (by omega), d_o a (by omega) (by omega) (by omega),
      co a (by omega) (by omega) (by omega), bo a (by omega) (by omega) (by omega)]
    apply az a
    rw [← hLdef]; omega

end KColoringFaster.RAM

namespace KColoringFaster.RAM

open CongruencyTU

theorem length_proPre : proPre.length = 55 := rfl

theorem proPre_consts (M : ℕ) (hM : 64 ≤ M) :
    ∀ d v, Instr.const d v ∈ proPre → v.natAbs ≤ M := by
  intro d v h
  simp only [proPre, proSegA, proSegB, proSegC, List.cons_append, List.nil_append,
    List.mem_cons, Instr.const.injEq, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h <;>
  first | (obtain ⟨_, h'⟩ := h; rw [h']; simp <;> omega) | (cases h)

/-- Loop invariant of the copy loop, `k` iterations remaining. -/
def ProInv (I : List ℤ) (G : ℕ) (k : ℕ) (r : ℕ → ℤ) : Prop :=
  k ≤ I.length - 5 ∧ AbsLe G r ∧
  r 1 = ((5 + (I.length - 5) - k : ℕ) : ℤ) ∧ r 2 = inBase I.length ∧ r 4 = 1 ∧
  r 5 = (I.length : ℤ) - 1 ∧
  (∀ j, j < 5 + (I.length - 5) - k → r (inBase I.length + j) = I.getD j 0) ∧
  (∀ a, 6 ≤ a → a ≤ I.length → r a = I.getD (a - 1) 0) ∧
  ∀ a, inBase I.length + (5 + (I.length - 5) - k) ≤ a → r a = 0

theorem proBody_ht (I : List ℤ) (G W : ℕ) (hL : 1 ≤ I.length) (hG : 32 * I.length + 128 ≤ G)
    (hW : G < 2 ^ W) (k : ℕ) :
    HT W (Code.ofList proBody) (ProInv I G (k + 1)) (ProInv I G k) 5 := by
  apply HT.of_forall
  intro r0 hr0
  obtain ⟨hk, hab, h1, h2, h4, h5, hdst, hsrc, hz⟩ := hr0
  have hinB : inBase I.length = 16 * I.length + 64 := rfl
  obtain ⟨i, hi⟩ : ∃ i, i = 5 + (I.length - 5) - (k + 1) := ⟨_, rfl⟩
  rw [← hi] at h1 hdst hz
  have hiL : i + 1 ≤ I.length := by omega
  have hi5 : 5 ≤ i := by omega
  have hk' : 5 + (I.length - 5) - k = i + 1 := by omega
  have hv : r0 (i + 1) = I.getD i 0 := by rw [hsrc (i + 1) (by omega) hiL]; simp
  have hb := HT.ops W proBody r0 (by simp [proBody, HT.isDet, isBasic]) ?_
  · refine hb.post ?_
    rintro r rfl
    simp only [ProInv, hk']
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      simp only [proBody, regOps_cons, regOps_nil, HT.regOp]
      refine AbsLe.update (AbsLe.update (AbsLe.update (AbsLe.update (AbsLe.update hab _ ?_) _ ?_)
        _ ?_) _ ?_) _ ?_ j <;>
      simp (disch := omega) only [upd_ne, upd_eq, h1, h2, h4] <;> push_cast <;> try omega
      · exact hab _
      · exact hab _
    · simp (disch := omega) only [proBody, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq,
        h1, h2, h4]
      push_cast; omega
    · simp (disch := omega) only [proBody, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq,
        h1, h2, h4]
    · simp (disch := omega) only [proBody, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq,
        h1, h2, h4]
    · simp (disch := omega) only [proBody, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq,
        h1, h2, h4, h5]
    · intro j hj
      rcases Nat.lt_or_ge j i with hji | hji
      · simp (disch := omega) only [proBody, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq,
          h1, h2, h4]
        exact hdst j hji
      · have hij : i = j := by omega
        subst hij
        simp (disch := omega) only [proBody, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq,
          h1, h2, h4]
        rw [show ((i : ℤ) + 1).toNat = i + 1 by omega, hv]
    · intro a ha1 ha2
      simp (disch := omega) only [proBody, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq,
        h1, h2, h4]
      exact hsrc a ha1 ha2
    · intro a ha
      simp (disch := omega) only [proBody, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq,
        h1, h2, h4]
      exact hz a (by omega)
  · have hab' := allBnd_of_absLe hab hW
    simp only [proBody, stepsOK_cons, stepsOK_nil, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact StepsOK.val' W _ _ _ G hW (by rw [h1, h4]; omega) (by rw [h1, h4]; omega) h
    · exact StepsOK.auto W _ _ (by simp)
    · intro h
      refine StepsOK.val' W _ _ _ G hW ?_ ?_ h <;>
      simp (disch := omega) only [HT.regOp, upd_ne, upd_eq, h1, h2, h4] <;> push_cast <;> omega
    · exact StepsOK.auto W _ _ (by simp)
    · intro h
      refine StepsOK.val' W _ _ _ G hW ?_ ?_ h <;>
      simp (disch := omega) only [HT.regOp, upd_ne, upd_eq, h1, h2, h4] <;> push_cast <;> omega

end KColoringFaster.RAM

namespace KColoringFaster.RAM

open CongruencyTU

/-- Cost bound of the prologue. -/
def proCost (L : ℕ) : ℕ := 55 + ((L - 5) * (5 + 2) + 2) + 3

/-- **Prologue specification.** -/
theorem prologue_ht (I : List ℤ) (M W : ℕ) (hL : 1 ≤ I.length) (hM : 32 * I.length + 128 ≤ M)
    (hW : growL proPre M < 2 ^ W) :
    HT W prologue (fun r => InputAt I r ∧ AbsLe M r) (ProDone I) (proCost I.length) := by
  have hM64 : 64 ≤ M := by omega
  set G := growL proPre M with hGdef
  have hMG : M ≤ G := le_growL _ _
  have hinB : inBase I.length = 16 * I.length + 64 := rfl
  -- straight-line prefix
  have hpre : HT W (Code.ofList proPre) (fun r => InputAt I r ∧ AbsLe M r)
      (ProInv I G (I.length - 5)) 55 := by
    apply HT.of_forall
    rintro r0 ⟨hin, hab⟩
    have hb := HT.ops W proPre r0 (by simp [proPre, proSegA, proSegB, proSegC, HT.isDet, isBasic])
      (stepsOK_of_absLe W proPre M r0 (by omega) (proPre_consts M hM64) hab hW)
    rw [length_proPre] at hb
    refine hb.post ?_
    rintro r rfl
    obtain ⟨f1, f2, f4, f5, fd, fs, fz⟩ := proPre_facts I r0 hL hin
    refine ⟨le_rfl, absLe_regOps proPre M r0 (by omega) (proPre_consts M hM64) hab, ?_, f2, f4, f5,
      ?_, fs, ?_⟩
    · rw [f1]; push_cast; omega
    · intro j hj; exact fd j (by omega)
    · intro a ha; exact fz a (by omega)
  have hloop := HT.loop (W := W) (x := 1) (y := 5) (body := Code.ofList proBody) (ProInv I G)
    (fun r hr => by
      obtain ⟨_, _, h1, _, _, h5, _⟩ := hr
      rw [h1, h5]; push_cast; omega)
    (fun k r hr => by
      obtain ⟨hk, _, h1, _, _, h5, _⟩ := hr
      rw [h1, h5]; push_cast; omega)
    (proBody_ht I G W hL (by omega) (lt_of_le_of_lt le_rfl hW)) (I.length - 5)
  have hpost : HT W (Code.ofList proPost) (ProInv I G 0) (ProDone I) 3 := by
    apply HT.of_forall
    rintro r0 ⟨_, hab, h1, h2, h4, h5, hdst, _, hz⟩
    have hb := HT.ops W proPost r0 (by simp [proPost, HT.isDet, isBasic]) ?_
    · refine hb.post ?_
      rintro r rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp (disch := omega) only [proPost, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq,
          h2, h4, h5]
        ring
      · simp (disch := omega) only [proPost, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq,
          h2, h4, h5]
      · simp (disch := omega) only [proPost, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq,
          h2, h4, h5]
        push_cast; ring
      · intro j hj
        simp (disch := omega) only [proPost, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq,
          h2, h4, h5]
        exact hdst j (by omega)
      · intro a ha
        simp (disch := omega) only [proPost, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq,
          h2, h4, h5]
        by_cases hlt : a < inBase I.length + (5 + (I.length - 5) - 0)
        · obtain ⟨j, rfl⟩ : ∃ j, a = inBase I.length + j := ⟨a - inBase I.length, by omega⟩
          rw [hdst j (by omega), List.getD_eq_default _ _ (by omega)]
        · exact hz a (by omega)
    · simp only [proPost, stepsOK_cons, stepsOK_nil, and_true]
      refine ⟨?_, ?_, ?_⟩
      · intro h
        exact StepsOK.val' W _ _ _ G hW (by rw [h4, h5]; omega) (by rw [h4, h5]; omega) h
      · exact StepsOK.auto W _ _ (by simp)
      · intro h
        refine StepsOK.val' W _ _ _ G hW ?_ ?_ h <;>
        simp (disch := omega) only [HT.regOp, upd_ne, upd_eq, h2, h4, h5] <;> push_cast <;> omega
  exact ((hpre.seq (hloop.seq hpost))).cost (by simp [proCost]; omega)

end KColoringFaster.RAM


