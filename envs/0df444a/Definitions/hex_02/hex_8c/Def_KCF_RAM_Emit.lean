-- Prove2me | Definitions.hex_02.hex_8c.Def_KCF_RAM_Emit
-- name    : KCF_RAM_Emit
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T18:37:36.422734+00:00
-- url     : https://prove2.me/theorems/028c47b1-919a-43db-8cb7-48ef5d7c52ee
-- title:
--   A RAM epilogue writing an output buffer
-- statement:
--   A fixed epilogue program which, when register 19 points to a buffer $B$ holding a length $\ell$ followed by $\ell$ values, copies the values to the machine's output area (register 0 holds $\ell$, registers $1, \dots, \ell$ the values). Its correctness and its running time $\mathrm{emCost}(\ell)$ are proved.
--
--   **Formalization Note** This file is part of a machine-checked library; it contains definitions together with the supporting lemmas they need, and is sorry-free.
-- source:
--   Infrastructure for the CongruencyTU RAM model used by the mission's algorithmic statements (Definitions.Def_KColoringFaster_ListBootstrap_Algorithms: DetPolyComputes, RunBounded, outputAfter).

import Mathlib
import Definitions.hex_14.hex_48.Def_KCF_RAM_Prologue

open Classical

/-! # Epilogue: copy an output buffer `mem[B] = len, mem[B+1+i] = out[i]` to `R[0..len]`. -/

namespace KColoringFaster.RAM

open CongruencyTU

def emPre : List Instr := [.copy 1 19, .load 2 1, .const 3 6, .const 4 1]
def emBody : List Instr := [.add 5 1 2, .load 5 5, .store 2 5, .sub 2 2 4]
def emTail : List Instr :=
  [.const 5 5, .add 5 5 1, .load 5 5, .const 4 4, .add 4 4 1, .load 4 4,
   .const 3 3, .add 3 3 1, .load 3 3, .const 2 2, .add 2 2 1, .load 2 2,
   .copy 0 1, .div 1 0 0, .add 1 1 0, .load 1 1, .load 0 0]

/-- The instruction writes only a register below `K` (and is not a store). -/
def WritesBelow (K : ℕ) : Instr → Prop
  | .const d _ => d < K
  | .copy d _ => d < K
  | .add d _ _ => d < K
  | .sub d _ _ => d < K
  | .mul d _ _ => d < K
  | .div d _ _ => d < K
  | .mod d _ _ => d < K
  | .load d _ => d < K
  | _ => False

theorem regOps_frame (K : ℕ) : ∀ (l : List Instr) (r : ℕ → ℤ) (j : ℕ),
    (∀ i ∈ l, WritesBelow K i) → K ≤ j → regOps l r j = r j
  | [], _, _, _, _ => rfl
  | i :: l, r, j, hl, hj => by
    rw [regOps_cons, regOps_frame K l _ j (fun i' h => hl i' (by simp [h])) hj]
    have hi := hl i (by simp)
    cases i <;> simp only [WritesBelow] at hi <;> simp only [HT.regOp] <;>
      first | rfl | (rw [Function.update_of_ne (by omega)])

def emLd (j : ℕ) : List Instr := [.const j j, .add j j 1, .load j j]
def emFin : List Instr := [.copy 0 1, .div 1 0 0, .add 1 1 0, .load 1 1, .load 0 0]

theorem emTail_eq : emTail = emLd 5 ++ emLd 4 ++ emLd 3 ++ emLd 2 ++ emFin := rfl

theorem emLd_eq (j B : ℕ) (r : ℕ → ℤ) (hj : 2 ≤ j) (hB : 16 ≤ B) (h1 : r 1 = B) :
    regOps (emLd j) r = Function.update r j (r (B + j)) := by
  have e : ((j : ℤ) + (B : ℤ)).toNat = B + j := by omega
  simp only [emLd, regOps_cons, regOps_nil, HT.regOp, Function.update_self]
  rw [Function.update_of_ne (by omega : (1:ℕ) ≠ j), h1, e,
    Function.update_of_ne (by omega : B + j ≠ j), Function.update_of_ne (by omega : B + j ≠ j),
    Function.update_idem, Function.update_idem]

theorem emFin_eq (B : ℕ) (r : ℕ → ℤ) (hB : 16 ≤ B) (h1 : r 1 = B) :
    regOps emFin r = Function.update (Function.update r 1 (r (B + 1))) 0 (r B) := by
  have hBpos : (B : ℤ) ≠ 0 := by omega
  have e : (1 + (B : ℤ)).toNat = B + 1 := by omega
  have eB : ((B : ℤ)).toNat = B := by omega
  have hd : (B : ℤ) / (B : ℤ) = 1 := Int.ediv_self hBpos
  simp (disch := omega) only [emFin, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h1, hd, e, eB]
  ext x
  by_cases h0 : x = 0
  · subst h0; simp
  · by_cases h1' : x = 1
    · subst h1'; simp
    · simp [Function.update_of_ne h0, Function.update_of_ne h1']

theorem stepsOK_append (W : ℕ) : ∀ (l1 l2 : List Instr) (r : ℕ → ℤ),
    StepsOK W (l1 ++ l2) r ↔ StepsOK W l1 r ∧ StepsOK W l2 (regOps l1 r)
  | [], l2, r => by simp [StepsOK, regOps_nil]
  | i :: l1, l2, r => by
    simp only [List.cons_append, stepsOK_cons, regOps_cons, stepsOK_append W l1 l2, and_assoc]

theorem emLd_ok (W j B : ℕ) (r : ℕ → ℤ) (hj : j ≤ 16) (hB : 16 ≤ B) (hW : 2 * B + 16 < 2 ^ W)
    (h1 : r 1 = B) (hj1 : j ≠ 1) : StepsOK W (emLd j) r := by
  simp only [emLd, stepsOK_cons, stepsOK_nil, and_true]
  refine ⟨fun h => StepsOK.val' W _ _ _ (2 * B + 16) hW (by omega) (by omega) h, ?_,
    StepsOK.auto W _ _ (by simp)⟩
  intro h
  refine StepsOK.val' W _ _ _ (2 * B + 16) hW ?_ ?_ h <;>
  simp only [HT.regOp, Function.update_self, Function.update_of_ne (Ne.symm hj1), h1] <;> omega

theorem emFin_ok (W B : ℕ) (r : ℕ → ℤ) (hB : 16 ≤ B) (hW : 2 * B + 16 < 2 ^ W)
    (h1 : r 1 = B) : StepsOK W emFin r := by
  have hBpos : (B : ℤ) ≠ 0 := by omega
  have hd : (B : ℤ) / (B : ℤ) = 1 := Int.ediv_self hBpos
  simp only [emFin, stepsOK_cons, stepsOK_nil, and_true]
  refine ⟨StepsOK.auto W _ _ (by simp), StepsOK.auto W _ _ (by simp), ?_,
    StepsOK.auto W _ _ (by simp), StepsOK.auto W _ _ (by simp)⟩
  intro h
  refine StepsOK.val' W _ _ _ (2 * B + 16) hW ?_ ?_ h <;>
  simp (disch := omega) only [HT.regOp, upd_ne, upd_eq, h1, hd] <;> omega

def emit : Code :=
  .seq (Code.ofList emPre) (.seq (.loop 3 2 (Code.ofList emBody)) (Code.ofList emTail))

def emCost (len : ℕ) : ℕ := 4 + ((len - 5) * (4 + 2) + 2) + 17

/-- Buffer precondition (concrete registers). -/
def EmPre (out : List ℤ) (W : ℕ) (r : ℕ → ℤ) : Prop :=
  ∃ B : ℕ, r 19 = B ∧ out.length < B ∧ 16 ≤ B ∧ 2 * B + 16 < 2 ^ W ∧ r B = out.length ∧
    ∀ i, i < out.length → r (B + 1 + i) = out.getD i 0

def EmPost (out : List ℤ) (r : ℕ → ℤ) : Prop :=
  r 0 = out.length ∧ ∀ i, i < out.length → r (i + 1) = out.getD i 0

def EmInv (out : List ℤ) (B : ℕ) (k : ℕ) (r : ℕ → ℤ) : Prop :=
  k ≤ out.length - 5 ∧ r 1 = B ∧ r 2 = ((out.length - (out.length - 5) + k : ℕ) : ℤ) ∧
    r 3 = 6 ∧ r 4 = 1 ∧ r B = out.length ∧
    (∀ i, i < out.length → r (B + 1 + i) = out.getD i 0) ∧
    ∀ j, out.length - (out.length - 5) + k < j → j ≤ out.length → r j = out.getD (j - 1) 0

theorem emBody_ht (out : List ℤ) (W B : ℕ) (hB : out.length < B) (h16 : 16 ≤ B)
    (hW : 2 * B + 16 < 2 ^ W) (k : ℕ) :
    HT W (Code.ofList emBody) (EmInv out B (k + 1)) (EmInv out B k) 4 := by
  apply HT.of_forall
  rintro r0 ⟨hk, h1, h2, h3, h4, hBl, hbuf, hd⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = out.length - (out.length - 5) + (k + 1) := ⟨_, rfl⟩
  rw [← hJ] at h2 hd
  have hJ6 : 6 ≤ J := by omega
  have hJl : J ≤ out.length := by omega
  have hv : r0 (B + J) = out.getD (J - 1) 0 := by
    have := hbuf (J - 1) (by omega); rwa [show B + 1 + (J - 1) = B + J by omega] at this
  have e1 : ((B : ℤ) + (J : ℤ)).toNat = B + J := by omega
  have e2 : ((J : ℤ)).toNat = J := by omega
  have hb := HT.ops W emBody r0 (by simp [emBody, HT.isDet, isBasic]) ?_
  · refine hb.post ?_
    rintro r rfl
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp (disch := omega) only [emBody, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq,
        h1, h2, e1, e2]
    · simp (disch := omega) only [emBody, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq,
        h1, h2, h4, e1, e2]
      push_cast; omega
    · simp (disch := omega) only [emBody, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq,
        h1, h2, h3, e1, e2]
    · simp (disch := omega) only [emBody, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq,
        h1, h2, h4, e1, e2]
    · simp (disch := omega) only [emBody, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq,
        h1, h2, e1, e2, hBl]
    · intro i hi
      simp (disch := omega) only [emBody, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq,
        h1, h2, e1, e2, hbuf i hi]
    · intro j hj1 hj2
      rcases Nat.lt_or_ge J j with hjj | hjj
      · simp (disch := omega) only [emBody, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq,
          h1, h2, e1, e2]
        exact hd j hjj hj2
      · have : j = J := by omega
        subst this
        simp (disch := omega) only [emBody, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq,
          h1, h2, e1, e2, hv]
  · simp only [emBody, stepsOK_cons, stepsOK_nil, and_true]
    refine ⟨?_, StepsOK.auto W _ _ (by simp), StepsOK.auto W _ _ (by simp), ?_⟩
    · intro h
      exact StepsOK.val' W _ _ _ (2 * B + 16) hW (by rw [h1, h2]; omega) (by rw [h1, h2]; omega) h
    · intro h
      refine StepsOK.val' W _ _ _ (2 * B + 16) hW ?_ ?_ h <;>
      simp (disch := omega) only [HT.regOp, upd_ne, upd_eq, h1, h2, h4, e1] <;> push_cast <;> omega

set_option maxHeartbeats 1000000 in
theorem emit_ht (out : List ℤ) (W : ℕ) :
    HT W emit (EmPre out W) (EmPost out) (emCost out.length) := by
  apply HT.of_forall
  rintro r0 ⟨B, h19, hB, h16, hW, hBl, hbuf⟩
  have hpre : HT W (Code.ofList emPre) (fun r => r = r0) (EmInv out B (out.length - 5)) 4 := by
    have hb := HT.ops W emPre r0 (by simp [emPre, HT.isDet, isBasic]) ?_
    · refine hb.post ?_
      rintro r rfl
      have e1 : ((B : ℤ)).toNat = B := by omega
      refine ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp (disch := omega) only [emPre, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h19]
      · simp (disch := omega) only [emPre, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h19,
          e1, hBl]
        push_cast; omega
      · simp (disch := omega) only [emPre, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq]
      · simp (disch := omega) only [emPre, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq]
      · simp (disch := omega) only [emPre, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, hBl]
      · intro i hi
        simp (disch := omega) only [emPre, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq,
          hbuf i hi]
      · intro j hj1 hj2; omega
    · simp only [emPre, stepsOK_cons, stepsOK_nil, and_true]
      refine ⟨StepsOK.auto W _ _ (by simp), StepsOK.auto W _ _ (by simp), ?_, ?_⟩
      · intro h; exact StepsOK.val W _ _ _ (lt_of_le_of_lt (by norm_num) (show 16 < 2^W by omega)) h
      · intro h; exact StepsOK.val W _ _ _ (lt_of_le_of_lt (by norm_num) (show 16 < 2^W by omega)) h
  have hloop := HT.loop (W := W) (x := 3) (y := 2) (body := Code.ofList emBody) (EmInv out B)
    (fun r hr => by obtain ⟨_, _, h2, h3, _⟩ := hr; rw [h2, h3]; push_cast; omega)
    (fun k r hr => by obtain ⟨hk, _, h2, h3, _⟩ := hr; rw [h2, h3]; push_cast; omega)
    (emBody_ht out W B hB h16 hW) (out.length - 5)
  have htail : HT W (Code.ofList emTail) (EmInv out B 0) (EmPost out) 17 := by
    apply HT.of_forall
    rintro r1 ⟨_, h1, h2, _, _, hBl', hbuf', hd⟩
    have e : ∀ j : ℕ, ((B : ℤ) + (j : ℤ)).toNat = B + j := fun j => by omega
    have e1 : ((B : ℤ) + 1).toNat = B + 1 := by omega
    have eB : ((B : ℤ)).toNat = B := by omega
    have e1' : (1 + (B : ℤ)).toNat = B + 1 := by omega
    have e2' : (2 + (B : ℤ)).toNat = B + 2 := by omega
    have e3' : (3 + (B : ℤ)).toNat = B + 3 := by omega
    have e4' : (4 + (B : ℤ)).toNat = B + 4 := by omega
    have e5' : (5 + (B : ℤ)).toNat = B + 5 := by omega
    have hBpos : (B : ℤ) ≠ 0 := by omega
    have hdiv : (B : ℤ) / (B : ℤ) = 1 := Int.ediv_self hBpos
    have hb := HT.ops W emTail r1 (by simp [emTail, HT.isDet, isBasic]) ?_
    · refine hb.post ?_
      rintro r rfl
      have g : ∀ j, 1 ≤ j → j ≤ out.length → r1 (B + j) = out.getD (j - 1) 0 := by
        intro j hj1 hj2
        have := hbuf' (j - 1) (by omega); rwa [show B + 1 + (j - 1) = B + j by omega] at this
      have hfin : regOps emTail r1 = Function.update (Function.update
          (Function.update (Function.update (Function.update (Function.update r1 5 (r1 (B + 5)))
            4 (r1 (B + 4))) 3 (r1 (B + 3))) 2 (r1 (B + 2))) 1 (r1 (B + 1))) 0 (r1 B) := by
        rw [emTail_eq, regOps_append, regOps_append, regOps_append, regOps_append,
          emLd_eq 5 B r1 (by omega) h16 h1]
        rw [emLd_eq 4 B _ (by omega) h16 (by simp [h1])]
        rw [emLd_eq 3 B _ (by omega) h16 (by simp [h1])]
        rw [emLd_eq 2 B _ (by omega) h16 (by simp [h1])]
        rw [emFin_eq B _ h16 (by simp [h1])]
        simp (disch := omega) only [upd_ne]
      rw [hfin]
      refine ⟨?_, ?_⟩
      · simp (disch := omega) only [upd_ne, upd_eq, hBl']
      · intro i hi
        by_cases hi5 : i + 1 ≤ 5
        · have hi5' : i < 5 := by omega
          have hg := g (i + 1) (by omega) (by omega)
          simp only [Nat.add_sub_cancel] at hg
          interval_cases i <;> simp (disch := omega) only [upd_ne, upd_eq, hg]
        · simp (disch := omega) only [upd_ne]
          rw [hd (i + 1) (by omega) (by omega)]; simp
    · rw [emTail_eq, stepsOK_append, stepsOK_append, stepsOK_append, stepsOK_append]
      have hA := emLd_eq 5 B r1 (by omega) h16 h1
      have hB' := emLd_eq 4 B (regOps (emLd 5) r1) (by omega) h16 (by rw [hA]; simp [h1])
      have hC := emLd_eq 3 B (regOps (emLd 4) (regOps (emLd 5) r1)) (by omega) h16
        (by rw [hB', hA]; simp [h1])
      have hD := emLd_eq 2 B (regOps (emLd 3) (regOps (emLd 4) (regOps (emLd 5) r1))) (by omega) h16
        (by rw [hC, hB', hA]; simp [h1])
      refine ⟨⟨⟨⟨emLd_ok W 5 B r1 (by omega) h16 hW h1 (by omega), ?_⟩, ?_⟩, ?_⟩, ?_⟩
      · exact emLd_ok W 4 B _ (by omega) h16 hW (by rw [hA]; simp [h1]) (by omega)
      · exact emLd_ok W 3 B _ (by omega) h16 hW (by rw [regOps_append, hB', hA]; simp [h1]) (by omega)
      · exact emLd_ok W 2 B _ (by omega) h16 hW (by rw [regOps_append, regOps_append, hC, hB', hA]; simp [h1]) (by omega)
      · exact emFin_ok W B _ h16 hW (by rw [regOps_append, regOps_append, regOps_append, hD, hC, hB', hA]; simp [h1])
  exact ((hpre.seq (hloop.seq htail))).cost (by unfold emCost; omega) |>.pre (fun r hr => hr)

end KColoringFaster.RAM


