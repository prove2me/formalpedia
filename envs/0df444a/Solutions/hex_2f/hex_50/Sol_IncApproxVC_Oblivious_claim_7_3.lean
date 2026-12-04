-- Prove2me | solution 1 for IncApproxVC.Oblivious.claim_7_3
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T11:44:01.052979+00:00
-- url     : https://prove2.me/submissions/7d9b1b4b-8366-4d69-8eb4-84fce6b76cc4

import Mathlib
import Definitions.hex_5e.hex_d0.Def_PNormReg_Machine
import Definitions.hex_e1.hex_55.Def_IncApproxVC_Oblivious_Digraph
import Definitions.hex_f2.hex_b2.Def_IncApproxVC_Oblivious_VertexConnectivity
import Definitions.hex_5b.hex_fa.Def_IncApproxVC_Oblivious_Online

section
/-! The program for Claim 7.3: incremental strong connectivity. -/

namespace IncApproxVC.Dev.C73

open PNormReg

abbrev Ps (q : ℕ) (c : ℤ) : Instr := .core (.pset q c)
abbrev Pc (q q' : ℕ) : Instr := .core (.pcopy q q')
abbrev Inc (q : ℕ) : Instr := .core (.pinc q)
abbrev Dec (q : ℕ) : Instr := .core (.pdec q)
abbrev Jle (q q' t : ℕ) : Instr := .core (.pjle q q' t)
abbrev Add (d a b : ℕ) : Instr := .pointerAdd d a b
abbrev Sub (d a b : ℕ) : Instr := .pointerSub d a b
abbrev Ld (d a : ℕ) : Instr := .integerLoad d a
abbrev St (a s : ℕ) : Instr := .integerStore a s
abbrev Halt : Instr := .halt

/-- `p[14] := 16 p[idx] + tag` (clobbers 15). -/
def addrC (idx tag : ℕ) : List Instr :=
  [Add 14 idx idx, Add 14 14 14, Add 14 14 14, Add 14 14 14, Ps 15 tag, Add 14 14 15]

def loadA (d idx tag : ℕ) : List Instr := addrC idx tag ++ [Ld d 14]
def storeA (idx tag src : ℕ) : List Instr := addrC idx tag ++ [St 14 src]
def loadS (d k : ℕ) : List Instr := [Ps 14 ((16 * k : ℕ) : ℤ), Ld d 14]
def storeS (k src : ℕ) : List Instr := [Ps 14 ((16 * k : ℕ) : ℤ), St 14 src]

/-! Tags: 1 `qu`, 2 `qv`, 3 `onext`, 4 `inext`, 5 `firstOut`, 6 `firstIn`, 7 `fmark`,
8 `bmark`, 9 stack. Scalars: 0 `N`, 1 `S0`, 2 `D`, 3 `LOADED`, 4 `H`, 5 `T`, 6 `CF`, 7 `CB`. -/

/-- The closure loop, placed at `b`; it has 60 instructions. -/
def closureC (b mT fT nT oT c : ℕ) : List Instr :=
  [Jle 6 0 (b + 60)] ++ [Dec 6] ++ loadA 11 6 9 ++ loadA 5 11 fT ++
  -- b+16: inner loop head
  [Jle 5 0 b] ++ loadA 12 5 oT ++ loadA 13 12 mT ++ [Jle 1 13 (b + 52)] ++
  storeA 12 mT 1 ++ loadS 8 c ++ [Inc 8] ++ storeS c 8 ++ storeA 6 9 12 ++ [Inc 6] ++
  -- b+52: skip
  loadA 5 5 nT ++ [Jle 0 0 (b + 16)]

/-- One side of the processing of edge `h`: `x` already marked and `y` not marked ⇒ mark `y`,
push it and close. Placed at `b`; the next side starts at `b + 97`. -/
def sideC (b x y mT fT nT oT c : ℕ) : List Instr :=
  loadA 7 x mT ++ [Jle 7 0 (b + 97)] ++ loadA 7 y mT ++ [Jle 1 7 (b + 97)] ++
  storeA y mT 1 ++ loadS 8 c ++ [Inc 8] ++ storeS c 8 ++ [Ps 6 0] ++ storeA 6 9 y ++ [Inc 6] ++
  closureC (b + 37) mT fT nT oT c
-- MAIN
def segSTART : List Instr :=
  [Ps 1 1, Ps 7 (-1), Ld 7 7, Jle 1 7 32]

def segINIT : List Instr :=
  [Ps 7 (-2), Ld 2 7, Jle 2 1 408] ++
  storeS 0 2 ++
  [Ps 7 (-3), Ld 3 7] ++
  storeS 1 3 ++
  [Sub 7 0 2, Ps 8 2, Sub 7 7 8, Ld 3 7, Sub 7 0 3, Sub 7 7 1, Ld 4 7, Sub 7 7 4, Sub 7 7 1, Ld 5 7, Add 9 2 2, Add 9 9 9, Add 9 9 2, Sub 9 9 3, Sub 9 9 4, Sub 9 9 5] ++
  storeS 2 9 ++
  [Jle 0 0 61]

def segINS : List Instr :=
  [Ps 7 (-2), Ld 3 7, Ps 7 (-3), Ld 4 7] ++
  loadS 10 5 ++
  [Inc 10] ++
  storeA 10 1 3 ++
  storeA 10 2 4 ++
  storeS 5 10 ++
  loadS 9 2 ++
  [Dec 9, Dec 9] ++
  storeS 2 9

def segCHECK : List Instr :=
  loadS 2 0 ++
  loadS 7 3 ++
  [Jle 1 7 131] ++
  loadS 9 2 ++
  [Jle 9 0 70, Jle 0 0 404]

def segLOAD : List Instr :=
  storeS 3 1 ++
  storeA 0 7 1 ++
  storeA 0 8 1 ++
  storeS 6 1 ++
  storeS 7 1 ++
  [Ps 3 0] ++
  loadS 10 5

def segLV : List Instr :=
  [Jle 2 3 129, Jle 3 0 100, Sub 7 0 3, Ps 8 3, Sub 7 7 8, Ld 5 7, Jle 0 0 102]

def segLS0 : List Instr :=
  loadS 5 1

def segLS1 : List Instr :=
  [Sub 7 0 5, Sub 7 7 1, Ld 6 7, Sub 11 7 1, Pc 12 6]

def segLW : List Instr :=
  [Jle 12 0 127, Ld 4 11, Inc 10] ++
  storeA 10 1 3 ++
  storeA 10 2 4 ++
  [Dec 11, Dec 12, Jle 0 0 107]

def segLVNEXT : List Instr :=
  [Inc 3, Jle 0 0 93]

def segLDONE : List Instr :=
  storeS 5 10

def segPROC : List Instr :=
  loadS 2 0 ++
  loadS 9 4 ++
  loadS 10 5

def segPL : List Instr :=
  [Jle 10 9 392, Inc 9] ++
  loadA 3 9 1 ++
  loadA 4 9 2 ++
  loadA 7 3 5 ++
  storeA 9 3 7 ++
  storeA 3 5 9 ++
  loadA 7 4 6 ++
  storeA 9 4 7 ++
  storeA 4 6 9

def segSF : List Instr :=
  sideC 195 3 4 7 5 3 2 6

def segSB : List Instr :=
  sideC 292 4 3 8 6 4 1 7 ++
  storeS 4 9 ++
  [Jle 0 0 137]

def segANS : List Instr :=
  loadS 7 6 ++
  loadS 8 7 ++
  [Jle 2 7 398, Jle 0 0 404]

def segA1 : List Instr :=
  [Jle 2 8 400, Jle 0 0 404]

def segANS1 : List Instr :=
  [.core (.const 0 1), Ps 7 (-1), .core (.store 7 0), Halt]

def segANS0 : List Instr :=
  [Ps 7 (-1), .core (.const 0 0), .core (.store 7 0), Halt]

def segHALT0 : List Instr :=
  [Halt]

def prog : Program :=
  segSTART ++ segINIT ++ segINS ++ segCHECK ++ segLOAD ++ segLV ++ segLS0 ++ segLS1 ++ segLW ++ segLVNEXT ++ segLDONE ++ segPROC ++ segPL ++ segSF ++ segSB ++ segANS ++ segA1 ++ segANS1 ++ segANS0 ++ segHALT0

end IncApproxVC.Dev.C73
end

section
/-! Symbolic execution of the program of Claim 7.3. -/

namespace IncApproxVC.Dev.C73

open PNormReg IncApproxVC.Oblivious

/-- A running state with cursor `0`. -/
def mk (pc : ℕ) (r : ℕ → ℝ) (p : ℕ → ℤ) (I : ℤ → ℤ) (R : ℤ → ℝ) (w : ℕ) : State :=
  ⟨⟨pc, r, p, R⟩, I, 0, false, w⟩

/-- `t` is reached from `s` in exactly `t.work - s.work` steps. -/
def Steps (s t : State) : Prop :=
  s.work ≤ t.work ∧ (step prog noCoins)^[t.work - s.work] s = t

lemma Steps.refl (s : State) : Steps s s := ⟨le_rfl, by simp⟩

lemma Steps.trans {a b c : State} (h₁ : Steps a b) (h₂ : Steps b c) : Steps a c := by
  refine ⟨h₁.1.trans h₂.1, ?_⟩
  have : c.work - a.work = (c.work - b.work) + (b.work - a.work) := by
    have := h₁.1; have := h₂.1; omega
  rw [this, Function.iterate_add_apply, h₁.2, h₂.2]

lemma Steps.head {a b c : State} (h : step prog noCoins a = b) (hw : b.work = a.work + 1)
    (h₂ : Steps b c) : Steps a c := by
  refine Steps.trans ⟨by omega, ?_⟩ h₂
  rw [show b.work - a.work = 1 by omega]; simpa using h

variable {pc : ℕ} {r : ℕ → ℝ} {p : ℕ → ℤ} {I : ℤ → ℤ} {R : ℤ → ℝ} {w : ℕ} {t : State}

lemma go_pset {q c} (h : prog[pc]? = some (Ps q c))
    (k : Steps (mk (pc+1) r (Function.update p q c) I R (w+1)) t) :
    Steps (mk pc r p I R w) t := by
  refine Steps.head (b := mk (pc+1) r (Function.update p q c) I R (w+1)) ?_ rfl k
  simp [step, mk, h, SmaleNinth.RAMStep, coreProgram]

lemma go_pcopy {q q'} (h : prog[pc]? = some (Pc q q'))
    (k : Steps (mk (pc+1) r (Function.update p q (p q')) I R (w+1)) t) :
    Steps (mk pc r p I R w) t := by
  refine Steps.head (b := mk (pc+1) r (Function.update p q (p q')) I R (w+1)) ?_ rfl k
  simp [step, mk, h, SmaleNinth.RAMStep, coreProgram]

lemma go_inc {q} (h : prog[pc]? = some (Inc q))
    (k : Steps (mk (pc+1) r (Function.update p q (p q + 1)) I R (w+1)) t) :
    Steps (mk pc r p I R w) t := by
  refine Steps.head (b := mk (pc+1) r (Function.update p q (p q + 1)) I R (w+1)) ?_ rfl k
  simp [step, mk, h, SmaleNinth.RAMStep, coreProgram]

lemma go_dec {q} (h : prog[pc]? = some (Dec q))
    (k : Steps (mk (pc+1) r (Function.update p q (p q - 1)) I R (w+1)) t) :
    Steps (mk pc r p I R w) t := by
  refine Steps.head (b := mk (pc+1) r (Function.update p q (p q - 1)) I R (w+1)) ?_ rfl k
  simp [step, mk, h, SmaleNinth.RAMStep, coreProgram]

lemma go_jle {q q' tg} (h : prog[pc]? = some (Jle q q' tg))
    (k : Steps (mk (if p q ≤ p q' then tg else pc+1) r p I R (w+1)) t) :
    Steps (mk pc r p I R w) t := by
  refine Steps.head (b := mk (if p q ≤ p q' then tg else pc+1) r p I R (w+1)) ?_ rfl k
  by_cases hc : p q ≤ p q' <;> simp [step, mk, h, SmaleNinth.RAMStep, coreProgram, hc]

lemma go_jle_yes {q q' tg} (h : prog[pc]? = some (Jle q q' tg)) (hc : p q ≤ p q')
    (k : Steps (mk tg r p I R (w+1)) t) : Steps (mk pc r p I R w) t :=
  go_jle h (by rwa [if_pos hc])

lemma go_jle_no {q q' tg} (h : prog[pc]? = some (Jle q q' tg)) (hc : ¬ p q ≤ p q')
    (k : Steps (mk (pc+1) r p I R (w+1)) t) : Steps (mk pc r p I R w) t :=
  go_jle h (by rwa [if_neg hc])

lemma go_add {d a b} (h : prog[pc]? = some (Add d a b))
    (k : Steps (mk (pc+1) r (Function.update p d (p a + p b)) I R (w+1)) t) :
    Steps (mk pc r p I R w) t := by
  refine Steps.head (b := mk (pc+1) r (Function.update p d (p a + p b)) I R (w+1)) ?_ rfl k
  simp [step, mk, h]

lemma go_sub {d a b} (h : prog[pc]? = some (Sub d a b))
    (k : Steps (mk (pc+1) r (Function.update p d (p a - p b)) I R (w+1)) t) :
    Steps (mk pc r p I R w) t := by
  refine Steps.head (b := mk (pc+1) r (Function.update p d (p a - p b)) I R (w+1)) ?_ rfl k
  simp [step, mk, h]

lemma go_ld {d a} (h : prog[pc]? = some (Ld d a))
    (k : Steps (mk (pc+1) r (Function.update p d (I (p a))) I R (w+1)) t) :
    Steps (mk pc r p I R w) t := by
  refine Steps.head (b := mk (pc+1) r (Function.update p d (I (p a))) I R (w+1)) ?_ rfl k
  simp [step, mk, h]

lemma go_st {a s} (h : prog[pc]? = some (St a s))
    (k : Steps (mk (pc+1) r p (Function.update I (p a) (p s)) R (w+1)) t) :
    Steps (mk pc r p I R w) t := by
  refine Steps.head (b := mk (pc+1) r p (Function.update I (p a) (p s)) R (w+1)) ?_ rfl k
  simp [step, mk, h]

lemma go_const {d c} (h : prog[pc]? = some (.core (.const d c)))
    (k : Steps (mk (pc+1) (Function.update r d c) p I R (w+1)) t) :
    Steps (mk pc r p I R w) t := by
  refine Steps.head (b := mk (pc+1) (Function.update r d c) p I R (w+1)) ?_ rfl k
  simp [step, mk, h, SmaleNinth.RAMStep, coreProgram]

lemma go_store {q i} (h : prog[pc]? = some (.core (.store q i)))
    (k : Steps (mk (pc+1) r p I (Function.update R (p q) (r i)) (w+1)) t) :
    Steps (mk pc r p I R w) t := by
  refine Steps.head (b := mk (pc+1) r p I (Function.update R (p q) (r i)) (w+1)) ?_ rfl k
  simp [step, mk, h, SmaleNinth.RAMStep, coreProgram]

/-- The final halting step. -/
lemma go_halt (h : prog[pc]? = some Halt) :
    Steps (mk pc r p I R w) { mk (pc+1) r p I R (w+1) with halted := true } := by
  refine Steps.head ?_ rfl (Steps.refl _)
  simp [step, mk, h]

/-! ### Code placement -/

def CodeAt (b : ℕ) (cd : List Instr) : Prop := ∀ k i, cd[k]? = some i → prog[b + k]? = some i

lemma CodeAt.left {b cd d} (h : CodeAt b (cd ++ d)) : CodeAt b cd := by
  intro k i hk
  have hlt : k < cd.length := (List.getElem?_eq_some_iff.1 hk).1
  exact h k i (by rwa [List.getElem?_append_left hlt])

lemma CodeAt.of_drop {b cd} (h : (prog.drop b).take cd.length = cd) : CodeAt b cd := by
  intro k i hk
  have hlt : k < cd.length := (List.getElem?_eq_some_iff.1 hk).1
  rw [← h, List.getElem?_take_of_lt hlt, List.getElem?_drop] at hk
  exact hk

/-! ### Macros -/

/-- Pointer registers below `14` other than `d` are preserved. -/
def Pres (d : ℕ) (p p' : ℕ → ℤ) : Prop := ∀ q, q < 14 → q ≠ d → p' q = p q

lemma addr_spec {idx tag} (hc : CodeAt pc (addrC idx tag)) (h14 : idx ≠ 14) (h15 : idx ≠ 15) :
    ∃ p' : ℕ → ℤ, p' 14 = 16 * p idx + (tag : ℤ) ∧ (∀ q, q ≠ 14 → q ≠ 15 → p' q = p q) ∧
      Steps (mk pc r p I R w) (mk (pc+6) r p' I R (w+6)) := by
  set p6 : ℕ → ℤ := Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update p 14 (p idx + p idx)) 14 (p idx + p idx + (p idx + p idx)))
    14 (p idx + p idx + (p idx + p idx) + (p idx + p idx + (p idx + p idx))))
    14 (16 * p idx)) 15 (tag : ℤ)) 14 (16 * p idx + (tag : ℤ)) with hp6
  have h6 : p6 14 = 16 * p idx + (tag : ℤ) := by simp [hp6]
  have pres : ∀ q, q ≠ 14 → q ≠ 15 → p6 q = p q := by
    intro q a b
    simp [hp6, Function.update_apply, a, b]
  have s6 : Steps (mk pc r p I R w) (mk (pc+6) r p6 I R (w+6)) := by
    refine go_add (d := 14) (a := idx) (b := idx) (hc 0 _ rfl) ?_
    refine go_add (d := 14) (a := 14) (b := 14) (hc 1 _ rfl) ?_
    refine go_add (d := 14) (a := 14) (b := 14) (hc 2 _ rfl) ?_
    refine go_add (d := 14) (a := 14) (b := 14) (hc 3 _ rfl) ?_
    refine go_pset (q := 15) (c := (tag : ℤ)) (hc 4 _ rfl) ?_
    refine go_add (d := 14) (a := 14) (b := 15) (hc 5 _ rfl) ?_
    convert Steps.refl _ using 2
    rw [hp6]
    simp only [Function.update_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true]
    have : Function.update (Function.update (Function.update (Function.update p 14 (p idx + p idx))
        14 (p idx + p idx + (p idx + p idx)))
        14 (p idx + p idx + (p idx + p idx) + (p idx + p idx + (p idx + p idx))))
        14 (p idx + p idx + (p idx + p idx) + (p idx + p idx + (p idx + p idx)) +
          (p idx + p idx + (p idx + p idx) + (p idx + p idx + (p idx + p idx)))) =
        Function.update (Function.update (Function.update (Function.update p 14 (p idx + p idx))
        14 (p idx + p idx + (p idx + p idx)))
        14 (p idx + p idx + (p idx + p idx) + (p idx + p idx + (p idx + p idx)))) 14 (16 * p idx) := by
      congr 1; ring
    rw [this]
    simp [Function.update_apply]
  exact ⟨p6, h6, pres, s6⟩

lemma loadA_spec {d idx tag} (hc : CodeAt pc (loadA d idx tag)) (h14 : idx ≠ 14) (h15 : idx ≠ 15) :
    ∃ p' : ℕ → ℤ, p' d = I (16 * p idx + (tag : ℤ)) ∧ Pres d p p' ∧
      Steps (mk pc r p I R w) (mk (pc+7) r p' I R (w+7)) := by
  obtain ⟨p6, h6, pres, s6⟩ := addr_spec (pc := pc) (r := r) (p := p) (I := I) (R := R) (w := w)
    (idx := idx) (tag := tag) hc.left h14 h15
  have s7 := go_ld (pc := pc + 6) (r := r) (p := p6) (I := I) (R := R) (w := w + 6) (d := d)
    (a := 14) (hc 6 _ rfl) (Steps.refl _)
  rw [h6] at s7
  refine ⟨_, by rw [Function.update_self], ?_, s6.trans s7⟩
  intro q hq hqd
  rw [Function.update_of_ne hqd, pres q (by omega) (by omega)]

lemma storeA_spec {idx tag s} (hc : CodeAt pc (storeA idx tag s)) (h14 : idx ≠ 14)
    (h15 : idx ≠ 15) (s14 : s ≠ 14) (s15 : s ≠ 15) :
    ∃ p' : ℕ → ℤ, (∀ q, q < 14 → p' q = p q) ∧ Steps (mk pc r p I R w)
      (mk (pc+7) r p' (Function.update I (16 * p idx + (tag : ℤ)) (p s)) R (w+7)) := by
  obtain ⟨p6, h6, pres, s6⟩ := addr_spec (pc := pc) (r := r) (p := p) (I := I) (R := R) (w := w)
    (idx := idx) (tag := tag) hc.left h14 h15
  have s7 := go_st (pc := pc + 6) (r := r) (p := p6) (I := I) (R := R) (w := w + 6) (a := 14)
    (s := s) (hc 6 _ rfl) (Steps.refl _)
  rw [h6, pres s s14 s15] at s7
  exact ⟨p6, fun q hq => pres q (by omega) (by omega), s6.trans s7⟩

lemma loadS_spec {d j} (hc : CodeAt pc (loadS d j)) :
    ∃ p' : ℕ → ℤ, p' d = I ((16 * j : ℕ) : ℤ) ∧ Pres d p p' ∧
      Steps (mk pc r p I R w) (mk (pc+2) r p' I R (w+2)) := by
  have s1 := go_pset (pc := pc) (r := r) (p := p) (I := I) (R := R) (w := w) (q := 14)
    (c := ((16 * j : ℕ) : ℤ)) (hc 0 _ rfl) (Steps.refl _)
  have s2 := go_ld (pc := pc + 1) (r := r) (p := Function.update p 14 ((16 * j : ℕ) : ℤ)) (I := I)
    (R := R) (w := w + 1) (d := d) (a := 14) (hc 1 _ rfl) (Steps.refl _)
  rw [Function.update_self] at s2
  refine ⟨_, by rw [Function.update_self], ?_, s1.trans s2⟩
  intro q hq hqd
  rw [Function.update_of_ne hqd, Function.update_of_ne (show q ≠ 14 by omega)]

lemma storeS_spec {s j} (hc : CodeAt pc (storeS j s)) (s14 : s ≠ 14) :
    ∃ p' : ℕ → ℤ, (∀ q, q < 14 → p' q = p q) ∧ Steps (mk pc r p I R w)
      (mk (pc+2) r p' (Function.update I ((16 * j : ℕ) : ℤ) (p s)) R (w+2)) := by
  have s1 := go_pset (pc := pc) (r := r) (p := p) (I := I) (R := R) (w := w) (q := 14)
    (c := ((16 * j : ℕ) : ℤ)) (hc 0 _ rfl) (Steps.refl _)
  have s2 := go_st (pc := pc + 1) (r := r) (p := Function.update p 14 ((16 * j : ℕ) : ℤ)) (I := I)
    (R := R) (w := w + 1) (a := 14) (s := s) (hc 1 _ rfl) (Steps.refl _)
  rw [Function.update_self, Function.update_of_ne s14] at s2
  refine ⟨_, ?_, s1.trans s2⟩
  intro q hq
  simp [Function.update_apply, show q ≠ 14 by omega]

/-- Code at an offset inside a placed block. -/
lemma CodeAt.sub {b cd} (h : CodeAt b cd) (o : ℕ) (e : List Instr)
    (he : (cd.drop o).take e.length = e) : CodeAt (b + o) e := by
  intro k i hk
  have hlt : k < e.length := (List.getElem?_eq_some_iff.1 hk).1
  rw [← he, List.getElem?_take_of_lt hlt, List.getElem?_drop] at hk
  rw [add_assoc]
  exact h _ i hk

end IncApproxVC.Dev.C73
end

section
/-! The graph data structure and the closure loop. -/

namespace IncApproxVC.Dev.C73

open PNormReg IncApproxVC.Oblivious

attribute [local irreducible] prog

def adjR : List (ℕ × ℕ) → ℕ → List ℕ
  | [], _ => []
  | e :: rest, x => if e.1 = x then (rest.length + 1) :: adjR rest x else adjR rest x

/-- Indices (`1`-based) of the edges of `E` with tail `x`, latest first. -/
def adj (E : List (ℕ × ℕ)) (x : ℕ) : List ℕ := adjR E.reverse x

lemma adj_snoc (E : List (ℕ × ℕ)) (e : ℕ × ℕ) (x : ℕ) :
    adj (E ++ [e]) x = if e.1 = x then (E.length + 1) :: adj E x else adj E x := by
  simp [adj, adjR]

lemma adj_mem {E : List (ℕ × ℕ)} {x k : ℕ} (h : k ∈ adj E x) :
    1 ≤ k ∧ k ≤ E.length ∧ ∃ y, E[k - 1]? = some (x, y) := by
  induction E using List.reverseRecOn with
  | nil => simp [adj, adjR] at h
  | append_singleton E e ih =>
    rw [adj_snoc] at h
    have old : k ∈ adj E x → 1 ≤ k ∧ k ≤ (E ++ [e]).length ∧ ∃ y, (E ++ [e])[k - 1]? = some (x, y) := by
      intro hk
      obtain ⟨h1, h2, y, hy⟩ := ih hk
      refine ⟨h1, by simp; omega, y, ?_⟩
      rwa [List.getElem?_append_left (by first | decide | omega)]
    split at h
    · rename_i he
      rcases List.mem_cons.1 h with rfl | h
      · refine ⟨by omega, by simp, e.2, ?_⟩
        simp [← he]
      · exact old h
    · exact old h

lemma adj_complete {E : List (ℕ × ℕ)} {x y : ℕ} (h : (x, y) ∈ E) :
    ∃ k ∈ adj E x, E[k - 1]? = some (x, y) := by
  induction E using List.reverseRecOn with
  | nil => simp at h
  | append_singleton E e ih =>
    rcases List.mem_append.1 h with h | h
    · obtain ⟨k, hk, hy⟩ := ih h
      refine ⟨k, ?_, ?_⟩
      · rw [adj_snoc]; split
        · exact List.mem_cons_of_mem _ hk
        · exact hk
      · have := adj_mem hk
        rwa [List.getElem?_append_left (by first | decide | omega)]
    · have he : e = (x, y) := (List.mem_singleton.1 h).symm
      refine ⟨E.length + 1, ?_, ?_⟩
      · rw [adj_snoc, if_pos (by rw [he])]; exact List.mem_cons_self
      · simp [he]

/-- A linked list in integer memory with `next` pointers at tag `nT`. -/
def Chain (I : ℤ → ℤ) (nT : ℕ) : ℤ → List ℕ → Prop
  | h, [] => h = 0
  | h, k :: l => h = (k : ℤ) ∧ 0 < k ∧ Chain I nT (I (16 * (k : ℤ) + (nT : ℤ))) l

lemma Chain.congr {I I' : ℤ → ℤ} {nT : ℕ} {h : ℤ} {l : List ℕ}
    (hI : ∀ k ∈ l, I' (16 * (k : ℤ) + (nT : ℤ)) = I (16 * (k : ℤ) + (nT : ℤ)))
    (c : Chain I nT h l) : Chain I' nT h l := by
  induction l generalizing h with
  | nil => exact c
  | cons k l ih =>
    obtain ⟨h1, h2, h3⟩ := c
    refine ⟨h1, h2, ?_⟩
    rw [hI k List.mem_cons_self]
    exact ih (fun j hj => hI j (List.mem_cons_of_mem _ hj)) h3

/-- The stack, head of the list on top. -/
def StackAt (I : ℤ → ℤ) : List ℕ → Prop
  | [] => True
  | x :: st => I (16 * (st.length : ℤ) + 9) = (x : ℤ) ∧ StackAt I st

lemma StackAt.congr {I I' : ℤ → ℤ} {st : List ℕ}
    (hI : ∀ i < st.length, I' (16 * (i : ℤ) + 9) = I (16 * (i : ℤ) + 9))
    (c : StackAt I st) : StackAt I' st := by
  induction st with
  | nil => trivial
  | cons x st ih =>
    refine ⟨?_, ih (fun i hi => hI i (by simp; omega)) c.2⟩
    rw [hI st.length (by simp)]; exact c.1

structure Lists (I : ℤ → ℤ) (fT nT oT : ℕ) (E : List (ℕ × ℕ)) : Prop where
  other : ∀ (k : ℕ) (e : ℕ × ℕ), E[k]? = some e → I (16 * ((k : ℤ) + 1) + (oT : ℤ)) = (e.2 : ℤ)
  chain : ∀ x : ℕ, Chain I nT (I (16 * (x : ℤ) + (fT : ℤ))) (adj E x)

def Marks (I : ℤ → ℤ) (mT : ℕ) (F : Finset ℕ) : Prop :=
  ∀ x : ℕ, I (16 * (x : ℤ) + (mT : ℤ)) = if x ∈ F then 1 else 0

def Edge (E : List (ℕ × ℕ)) (a b : ℕ) : Prop := (a, b) ∈ E

def wt (E : List (ℕ × ℕ)) (x : ℕ) : ℕ := 20 + 50 * (adj E x).length

def Phi (E : List (ℕ × ℕ)) (n : ℕ) (F : Finset ℕ) : ℕ := ∑ x ∈ Finset.range n \ F, wt E x

lemma Phi_insert {E n F y} (hy : y < n) (hF : y ∉ F) :
    Phi E n (insert y F) + wt E y = Phi E n F := by
  unfold Phi
  have hm : y ∈ Finset.range n \ F := by simp [hy, hF]
  rw [Finset.sdiff_insert, Finset.sum_erase_add _ _ hm]

structure Tags (mT fT nT oT c : ℕ) : Prop where
  m : 7 ≤ mT ∧ mT ≤ 8
  f : 5 ≤ fT ∧ fT ≤ 6
  n : 3 ≤ nT ∧ nT ≤ 4
  o : 1 ≤ oT ∧ oT ≤ 2
  c : 6 ≤ c ∧ c ≤ 7

/-- Cells the closure may change. -/
def Frame (mT c : ℕ) (I I' : ℤ → ℤ) : Prop :=
  ∀ a : ℤ, a < 0 ∨ (a % 16 ≠ (mT : ℤ) ∧ a % 16 ≠ 9 ∧ a ≠ 16 * (c : ℤ)) → I' a = I a

lemma Frame.trans {mT c I I' I''} (h : Frame mT c I I') (h' : Frame mT c I' I'') :
    Frame mT c I I'' := fun a ha => (h' a ha).trans (h a ha)

lemma Frame.refl {mT c I} : Frame mT c I I := fun _ _ => rfl

lemma Lists.frame {mT fT nT oT c I I' E} (t : Tags mT fT nT oT c) (h : Frame mT c I I')
    (l : Lists I fT nT oT E) : Lists I' fT nT oT E := by
  obtain ⟨hm, hf, hn, ho, hc⟩ := t
  constructor
  · intro k e hk
    rw [h _ (Or.inr (by first | decide | omega))]
    exact l.other k e hk
  · intro x
    rw [h _ (Or.inr (by first | decide | omega))]
    refine (l.chain x).congr ?_
    intro k _
    exact h _ (Or.inr (by first | decide | omega))

def Keep (p p' : ℕ → ℤ) : Prop :=
  p' 0 = p 0 ∧ p' 1 = p 1 ∧ p' 2 = p 2 ∧ p' 3 = p 3 ∧ p' 4 = p 4 ∧ p' 9 = p 9 ∧ p' 10 = p 10

lemma Keep.trans {a b c} (h : Keep a b) (h' : Keep b c) : Keep a c := by
  unfold Keep at *
  obtain ⟨a0, a1, a2, a3, a4, a9, a10⟩ := h
  obtain ⟨b0, b1, b2, b3, b4, b9, b10⟩ := h'
  exact ⟨b0.trans a0, b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b9.trans a9,
    b10.trans a10⟩

lemma Keep.of_lt {p p' : ℕ → ℤ} (h : ∀ q, q < 14 → q ∉ [5, 6, 7, 8, 11, 12, 13] → p' q = p q) :
    Keep p p' :=
  ⟨h 0 (by first | decide | omega) (by decide), h 1 (by first | decide | omega) (by decide), h 2 (by first | decide | omega) (by decide),
   h 3 (by first | decide | omega) (by decide), h 4 (by first | decide | omega) (by decide), h 9 (by first | decide | omega) (by decide),
   h 10 (by first | decide | omega) (by decide)⟩

/-- The loop invariant shared by the outer and inner loops. -/
structure Base (E : List (ℕ × ℕ)) (n mT fT nT oT c : ℕ) (p : ℕ → ℤ) (I : ℤ → ℤ)
    (F : Finset ℕ) (st : List ℕ) : Prop where
  p0 : p 0 = 0
  p1 : p 1 = 1
  sp : p 6 = (st.length : ℤ)
  stack : StackAt I st
  stF : ∀ x ∈ st, x ∈ F
  Fn : F ⊆ Finset.range n
  En : ∀ e ∈ E, e.1 < n ∧ e.2 < n
  lists : Lists I fT nT oT E
  marks : Marks I mT F
  cnt : I (16 * (c : ℤ)) = (F.card : ℤ)
  sound : ∀ x ∈ F, Relation.ReflTransGen (Edge E) 0 x

structure Done (E : List (ℕ × ℕ)) (n mT fT nT oT c : ℕ) (p : ℕ → ℤ) (I : ℤ → ℤ)
    (F : Finset ℕ) (p' : ℕ → ℤ) (I' : ℤ → ℤ) (F' : Finset ℕ) : Prop where
  sub : F ⊆ F'
  Fn : F' ⊆ Finset.range n
  marks : Marks I' mT F'
  cnt : I' (16 * (c : ℤ)) = (F'.card : ℤ)
  sound : ∀ x ∈ F', Relation.ReflTransGen (Edge E) 0 x
  closed : ∀ a b, Edge E a b → a ∈ F' → b ∈ F'
  frame : Frame mT c I I'
  keep : Keep p p'

variable {E : List (ℕ × ℕ)} {n mT fT nT oT c b : ℕ} {r : ℕ → ℝ} {R : ℤ → ℝ}

set_option maxHeartbeats 1000000 in
/-- The inner loop: the successors of the popped vertex `x`. -/
lemma inner (t : Tags mT fT nT oT c) (hc : CodeAt b (closureC b mT fT nT oT c)) (x : ℕ)
    (rem : List ℕ) :
    ∀ (p : ℕ → ℤ) (I : ℤ → ℤ) (F : Finset ℕ) (st : List ℕ) (w : ℕ),
    Base E n mT fT nT oT c p I F st → x ∈ F → Chain I nT (p 5) rem →
    (∀ k ∈ rem, k ∈ adj E x) →
    (∀ a b, Edge E a b → a ∈ F → a ∉ st → a ≠ x → b ∈ F) →
    (∀ y, Edge E x y → y ∈ F ∨ ∃ k ∈ rem, E[k - 1]? = some (x, y)) →
    ∃ p' I' F' st' w', Steps (mk (b + 16) r p I R w) (mk b r p' I' R w') ∧
      Base E n mT fT nT oT c p' I' F' st' ∧ F ⊆ F' ∧ Frame mT c I I' ∧ Keep p p' ∧
      (∀ a b, Edge E a b → a ∈ F' → a ∉ st' → b ∈ F') ∧
      w' + Phi E n F' + (st'.map (wt E)).sum ≤
        w + Phi E n F + (st.map (wt E)).sum + 50 * rem.length + 1 := by
  induction rem with
  | nil =>
    intro p I F st w B hx hch _ hcl hsucc
    have h5 : p 5 = 0 := hch
    refine ⟨p, I, F, st, w + 1, ?_, B, Finset.Subset.refl _, Frame.refl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_, by simp; omega⟩
    · refine go_jle_yes (q := 5) (q' := 0) (tg := b) (hc 16 _ (by simp [closureC, loadA, storeA, loadS, storeS, addrC])) (by rw [h5, B.p0]) ?_
      exact Steps.refl _
    · intro a z haz ha hast
      by_cases hax : a = x
      · subst hax
        rcases hsucc z haz with h | ⟨k, hk, _⟩
        · exact h
        · exact absurd hk (by simp)
      · exact hcl a z haz ha hast hax
  | cons k rem ih =>
    intro p I F st w B hx hch hmem hcl hsucc
    obtain ⟨h5, hk0, hch'⟩ := hch
    obtain ⟨hk1, hk2, y, hy⟩ := adj_mem (hmem k List.mem_cons_self)
    have hxyE : (x, y) ∈ E := List.mem_of_getElem? hy
    have hyn : y < n := (B.En _ hxyE).2
    have hoy : I (16 * (k : ℤ) + (oT : ℤ)) = (y : ℤ) := by
      have := B.lists.other (k - 1) (x, y) hy
      rwa [show (((k - 1 : ℕ) : ℤ) + 1) = (k : ℤ) by omega] at this
    have ht := t
    obtain ⟨tm, tf, tn, to', tc⟩ := ht
    have hrem : ∀ j ∈ rem, j ∈ adj E x := fun j hj => hmem j (List.mem_cons_of_mem _ hj)
    have s0 := go_jle_no (pc := b + 16) (r := r) (p := p) (I := I) (R := R) (w := w) (q := 5)
      (q' := 0) (tg := b) (hc 16 _ (by simp [closureC, loadA, storeA, loadS, storeS, addrC])) (by rw [h5, B.p0]; omega) (Steps.refl _)
    obtain ⟨q1, h12, pr1, s1⟩ := loadA_spec (pc := b + 17) (r := r) (p := p) (I := I) (R := R)
      (w := w + 1) (d := 12) (idx := 5) (tag := oT) (hc.sub 17 _ (by simp [closureC, loadA, storeA, loadS, storeS, addrC])) (by first | decide | omega) (by first | decide | omega)
    have e12 : q1 12 = (y : ℤ) := by rw [h12, h5, hoy]
    obtain ⟨q2, h13, pr2, s2⟩ := loadA_spec (pc := b + 17 + 7) (r := r) (p := q1) (I := I) (R := R)
      (w := w + 1 + 7) (d := 13) (idx := 12) (tag := mT) (hc.sub 24 _ (by simp [closureC, loadA, storeA, loadS, storeS, addrC])) (by first | decide | omega) (by first | decide | omega)
    have h13' : q2 13 = (if y ∈ F then 1 else 0) := by rw [h13, e12, B.marks y]
    have h12' : q2 12 = (y : ℤ) := by rw [pr2 12 (by first | decide | omega) (by first | decide | omega), e12]
    have pr : ∀ j, j < 14 → j ≠ 12 → j ≠ 13 → q2 j = p j := fun j hj j12 j13 => by
      rw [pr2 j hj j13, pr1 j hj j12]
    have s012 := (s0.trans s1).trans s2
    by_cases hyF : y ∈ F
    · -- already marked: skip
      have s3 := go_jle_yes (pc := b + 31) (r := r) (p := q2) (I := I) (R := R) (w := w + 1 + 7 + 7)
        (q := 1) (q' := 13) (tg := b + 52) (hc 31 _ (by simp [closureC, loadA, storeA, loadS, storeS, addrC]))
        (by rw [pr 1 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), B.p1, h13', if_pos hyF]) (Steps.refl _)
      obtain ⟨q3, h5', pr3, s4⟩ := loadA_spec (pc := b + 52) (r := r) (p := q2) (I := I) (R := R)
        (w := w + 1 + 7 + 7 + 1) (d := 5) (idx := 5) (tag := nT) (hc.sub 52 _ (by simp [closureC, loadA, storeA, loadS, storeS, addrC]))
        (by first | decide | omega) (by first | decide | omega)
      have s5 := go_jle_yes (pc := b + 52 + 7) (r := r) (p := q3) (I := I) (R := R)
        (w := w + 1 + 7 + 7 + 1 + 7) (q := 0) (q' := 0) (tg := b + 16) (hc 59 _ (by simp [closureC, loadA, storeA, loadS, storeS, addrC])) le_rfl
        (Steps.refl _)
      have s := ((s012.trans s3).trans s4).trans s5
      have pr' : ∀ j, j < 14 → j ≠ 5 → j ≠ 12 → j ≠ 13 → q3 j = p j := fun j hj j5 j12 j13 => by
        rw [pr3 j hj j5, pr j hj j12 j13]
      have B' : Base E n mT fT nT oT c q3 I F st := { B with
        p0 := by rw [pr' 0 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), B.p0]
        p1 := by rw [pr' 1 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), B.p1]
        sp := by rw [pr' 6 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), B.sp] }
      have hch2 : Chain I nT (q3 5) rem := by
        rw [h5', pr 5 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), h5]; exact hch'
      have hsucc' : ∀ z, Edge E x z → z ∈ F ∨ ∃ j ∈ rem, E[j - 1]? = some (x, z) := by
        intro z hz
        rcases hsucc z hz with h | ⟨j, hj, hjz⟩
        · exact Or.inl h
        rcases List.mem_cons.1 hj with rfl | hj
        · rw [hy] at hjz
          have : y = z := by simpa using hjz
          exact Or.inl (this ▸ hyF)
        · exact Or.inr ⟨j, hj, hjz⟩
      obtain ⟨p', I', F', st', w', sI, B'', sub, fr, kp, cl, bd⟩ :=
        ih q3 I F st (w + 1 + 7 + 7 + 1 + 7 + 1) B' hx hch2 hrem hcl hsucc'
      refine ⟨p', I', F', st', w', s.trans sI, B'', sub, fr, ?_, cl, ?_⟩
      · refine (Keep.of_lt (fun j hj hn => ?_)).trans kp
        simp at hn
        exact pr' j hj (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
      · simp only [List.length_cons]; omega
    · -- a new vertex: mark, count, push
      have s3 := go_jle_no (pc := b + 31) (r := r) (p := q2) (I := I) (R := R) (w := w + 1 + 7 + 7)
        (q := 1) (q' := 13) (tg := b + 52) (hc 31 _ (by simp [closureC, loadA, storeA, loadS, storeS, addrC]))
        (by rw [pr 1 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), B.p1, h13', if_neg hyF]; omega)
        (Steps.refl _)
      obtain ⟨q3, pr3, s4⟩ := storeA_spec (pc := b + 32) (r := r) (p := q2) (I := I) (R := R)
        (w := w + 1 + 7 + 7 + 1) (idx := 12) (tag := mT) (s := 1) (hc.sub 32 _ (by simp [closureC, loadA, storeA, loadS, storeS, addrC]))
        (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
      have q21 : q2 1 = 1 := by rw [pr 1 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), B.p1]
      rw [h12', q21] at s4
      set I1 := Function.update I (16 * (y : ℤ) + (mT : ℤ)) 1 with hI1
      obtain ⟨q4, h8, pr4, s5⟩ := loadS_spec (pc := b + 39) (r := r) (p := q3) (I := I1) (R := R)
        (w := w + 1 + 7 + 7 + 1 + 7) (d := 8) (j := c) (hc.sub 39 _ (by simp [closureC, loadA, storeA, loadS, storeS, addrC]))
      have h8' : q4 8 = (F.card : ℤ) := by
        rw [h8, hI1, Function.update_of_ne (by first | decide | omega)]
        push_cast; exact B.cnt
      have s6 := go_inc (pc := b + 41) (r := r) (p := q4) (I := I1) (R := R)
        (w := w + 1 + 7 + 7 + 1 + 7 + 2) (q := 8) (hc 41 _ (by simp [closureC, loadA, storeA, loadS, storeS, addrC])) (Steps.refl _)
      rw [h8'] at s6
      set q5 := Function.update q4 8 ((F.card : ℤ) + 1) with hq5
      obtain ⟨q6, pr6, s7⟩ := storeS_spec (pc := b + 42) (r := r) (p := q5) (I := I1) (R := R)
        (w := w + 1 + 7 + 7 + 1 + 7 + 2 + 1) (s := 8) (j := c) (hc.sub 42 _ (by simp [closureC, loadA, storeA, loadS, storeS, addrC])) (by first | decide | omega)
      have q58 : q5 8 = (F.card : ℤ) + 1 := by simp [hq5]
      rw [q58] at s7
      set I2 := Function.update I1 ((16 * c : ℕ) : ℤ) ((F.card : ℤ) + 1) with hI2
      have base6 : ∀ j, j < 14 → j ≠ 8 → j ≠ 12 → j ≠ 13 → q6 j = p j := fun j hj j8 j12 j13 => by
        rw [pr6 j hj, hq5, Function.update_of_ne j8, pr4 j hj j8, pr3 j hj, pr j hj j12 j13]
      have q66 : q6 6 = (st.length : ℤ) := by
        rw [base6 6 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), B.sp]
      have q612 : q6 12 = (y : ℤ) := by
        rw [pr6 12 (by first | decide | omega), hq5, Function.update_of_ne (by first | decide | omega),
          pr4 12 (by first | decide | omega) (by first | decide | omega), pr3 12 (by first | decide | omega), h12']
      obtain ⟨q7, pr7, s8⟩ := storeA_spec (pc := b + 44) (r := r) (p := q6) (I := I2) (R := R)
        (w := w + 1 + 7 + 7 + 1 + 7 + 2 + 1 + 2) (idx := 6) (tag := 9) (s := 12) (hc.sub 44 _ (by simp [closureC, loadA, storeA, loadS, storeS, addrC]))
        (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
      rw [q66, q612] at s8
      set I3 := Function.update I2 (16 * (st.length : ℤ) + ((9 : ℕ) : ℤ)) (y : ℤ) with hI3
      have s9 := go_inc (pc := b + 51) (r := r) (p := q7) (I := I3) (R := R)
        (w := w + 1 + 7 + 7 + 1 + 7 + 2 + 1 + 2 + 7) (q := 6) (hc 51 _ (by simp [closureC, loadA, storeA, loadS, storeS, addrC])) (Steps.refl _)
      have q76 : q7 6 = (st.length : ℤ) := by rw [pr7 6 (by first | decide | omega), q66]
      rw [q76] at s9
      set q8 := Function.update q7 6 ((st.length : ℤ) + 1) with hq8
      obtain ⟨q9, h5', pr9, s10⟩ := loadA_spec (pc := b + 52) (r := r) (p := q8) (I := I3) (R := R)
        (w := w + 1 + 7 + 7 + 1 + 7 + 2 + 1 + 2 + 7 + 1) (d := 5) (idx := 5) (tag := nT)
        (hc.sub 52 _ (by simp [closureC, loadA, storeA, loadS, storeS, addrC])) (by first | decide | omega) (by first | decide | omega)
      have s11 := go_jle_yes (pc := b + 52 + 7) (r := r) (p := q9) (I := I3) (R := R)
        (w := w + 1 + 7 + 7 + 1 + 7 + 2 + 1 + 2 + 7 + 1 + 7) (q := 0) (q' := 0) (tg := b + 16)
        (hc 59 _ (by simp [closureC, loadA, storeA, loadS, storeS, addrC])) le_rfl (Steps.refl _)
      have s := ((((((((s012.trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).trans
        s9).trans s10).trans s11
      have pr' : ∀ j, j < 14 → j ≠ 5 → j ≠ 6 → j ≠ 8 → j ≠ 12 → j ≠ 13 → q9 j = p j :=
        fun j hj j5 j6 j8 j12 j13 => by
          rw [pr9 j hj j5, hq8, Function.update_of_ne j6, pr7 j hj, base6 j hj j8 j12 j13]
      have frame3 : Frame mT c I I3 := by
        intro a ha
        rw [hI3, Function.update_of_ne (by first | decide | omega), hI2,
          Function.update_of_ne (by first | decide | omega), hI1,
          Function.update_of_ne (by first | decide | omega)]
      have marks3 : Marks I3 mT (insert y F) := by
        intro z
        rw [hI3, Function.update_of_ne (by first | decide | omega), hI2,
          Function.update_of_ne (by first | decide | omega), hI1]
        by_cases hz : z = y
        · subst hz; simp
        · rw [Function.update_of_ne (by first | decide | omega), B.marks z]
          simp [hz]
      have cnt3 : I3 (16 * (c : ℤ)) = ((insert y F).card : ℤ) := by
        rw [hI3, Function.update_of_ne (by first | decide | omega), hI2,
          show ((16 * c : ℕ) : ℤ) = 16 * (c : ℤ) by push_cast; rfl, Function.update_self,
          Finset.card_insert_of_notMem hyF]
        push_cast; rfl
      have stack3 : StackAt I3 (y :: st) := by
        refine ⟨by simp [hI3], B.stack.congr (fun i hi => ?_)⟩
        rw [hI3, Function.update_of_ne (by first | decide | omega), hI2,
          Function.update_of_ne (by first | decide | omega), hI1,
          Function.update_of_ne (by first | decide | omega)]
      have B' : Base E n mT fT nT oT c q9 I3 (insert y F) (y :: st) := by
        refine
          { p0 := ?_, p1 := ?_, sp := ?_, stack := stack3, stF := ?_, Fn := ?_, En := B.En,
            lists := B.lists.frame t frame3, marks := marks3, cnt := cnt3, sound := ?_ }
        · rw [pr' 0 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), B.p0]
        · rw [pr' 1 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), B.p1]
        · rw [pr9 6 (by first | decide | omega) (by first | decide | omega), hq8, Function.update_self]; simp
        · intro z hz
          rcases List.mem_cons.1 hz with rfl | hz
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (B.stF z hz)
        · exact Finset.insert_subset (Finset.mem_range.2 hyn) B.Fn
        · intro z hz
          rcases Finset.mem_insert.1 hz with rfl | hz
          · exact (B.sound x hx).tail hxyE
          · exact B.sound z hz
      have hch2 : Chain I3 nT (q9 5) rem := by
        have e : q8 5 = (k : ℤ) := by
          rw [hq8, Function.update_of_ne (by first | decide | omega), pr7 5 (by first | decide | omega),
            base6 5 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), h5]
        rw [h5', e, frame3 _ (Or.inr (by first | decide | omega))]
        exact hch'.congr (fun j _ => frame3 _ (Or.inr (by first | decide | omega)))
      have hcl' : ∀ a z, Edge E a z → a ∈ insert y F → a ∉ y :: st → a ≠ x → z ∈ insert y F := by
        intro a z haz ha hast hax
        have hay : a ≠ y := fun h => hast (h ▸ List.mem_cons_self)
        have haF : a ∈ F := (Finset.mem_insert.1 ha).resolve_left hay
        exact Finset.mem_insert_of_mem
          (hcl a z haz haF (fun h => hast (List.mem_cons_of_mem _ h)) hax)
      have hsucc' : ∀ z, Edge E x z → z ∈ insert y F ∨ ∃ j ∈ rem, E[j - 1]? = some (x, z) := by
        intro z hz
        rcases hsucc z hz with h | ⟨j, hj, hjz⟩
        · exact Or.inl (Finset.mem_insert_of_mem h)
        rcases List.mem_cons.1 hj with rfl | hj
        · rw [hy] at hjz
          have : y = z := by simpa using hjz
          exact Or.inl (this ▸ Finset.mem_insert_self _ _)
        · exact Or.inr ⟨j, hj, hjz⟩
      obtain ⟨p', I', F', st', w', sI, B'', sub, fr, kp, cl, bd⟩ :=
        ih q9 I3 (insert y F) (y :: st) (w + 1 + 7 + 7 + 1 + 7 + 2 + 1 + 2 + 7 + 1 + 7 + 1) B'
          (Finset.mem_insert_of_mem hx) hch2 hrem hcl' hsucc'
      refine ⟨p', I', F', st', w', s.trans sI, B'', (Finset.subset_insert _ _).trans sub,
        frame3.trans fr, ?_, cl, ?_⟩
      · refine (Keep.of_lt (fun j hj hn => ?_)).trans kp
        simp at hn
        exact pr' j hj (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
      · have e1 := Phi_insert (E := E) hyn hyF
        simp only [List.length_cons, List.map_cons, List.sum_cons] at bd ⊢
        omega

end IncApproxVC.Dev.C73
end

section
/-! The closure loop, the processing of one edge and the processing loop. -/

namespace IncApproxVC.Dev.C73

open PNormReg IncApproxVC.Oblivious

attribute [local irreducible] prog

variable {E : List (ℕ × ℕ)} {n mT fT nT oT c b : ℕ} {r : ℕ → ℝ} {R : ℤ → ℝ}

set_option maxHeartbeats 1000000 in
/-- The closure loop: from the loop head to the exit. -/
lemma closure (t : Tags mT fT nT oT c) (hc : CodeAt b (closureC b mT fT nT oT c)) :
    ∀ (μ : ℕ) (p : ℕ → ℤ) (I : ℤ → ℤ) (F : Finset ℕ) (st : List ℕ) (w : ℕ),
    Phi E n F + (st.map (wt E)).sum = μ →
    Base E n mT fT nT oT c p I F st →
    (∀ a b, Edge E a b → a ∈ F → a ∉ st → b ∈ F) →
    ∃ p' I' F' w', Steps (mk b r p I R w) (mk (b + 60) r p' I' R w') ∧
      Done E n mT fT nT oT c p I F p' I' F' ∧
      w' + Phi E n F' ≤ w + Phi E n F + (st.map (wt E)).sum + 2 := by
  intro μ
  induction μ using Nat.strong_induction_on with
  | _ μ ih =>
    intro p I F st w hμ B hcl
    cases st with
    | nil =>
      have s := go_jle_yes (pc := b) (r := r) (p := p) (I := I) (R := R) (w := w) (q := 6)
        (q' := 0) (tg := b + 60) (hc 0 _ (by simp [closureC, loadA, storeA, loadS, storeS, addrC]))
        (by rw [B.sp, B.p0]; simp) (Steps.refl _)
      refine ⟨p, I, F, w + 1, s, ?_, by simp; omega⟩
      exact
        { sub := Finset.Subset.refl _, Fn := B.Fn, marks := B.marks, cnt := B.cnt, sound := B.sound,
          closed := fun a b' h ha => hcl a b' h ha (by simp), frame := Frame.refl,
          keep := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ }
    | cons x st =>
      have s0 := go_jle_no (pc := b) (r := r) (p := p) (I := I) (R := R) (w := w) (q := 6)
        (q' := 0) (tg := b + 60) (hc 0 _ (by simp [closureC, loadA, storeA, loadS, storeS, addrC]))
        (by rw [B.sp, B.p0]; simp) (Steps.refl _)
      have s1 := go_dec (pc := b + 1) (r := r) (p := p) (I := I) (R := R) (w := w + 1) (q := 6)
        (hc 1 _ (by simp [closureC, loadA, storeA, loadS, storeS, addrC])) (Steps.refl _)
      set q1 := Function.update p 6 (p 6 - 1) with hq1
      have q16 : q1 6 = (st.length : ℤ) := by
        rw [hq1, Function.update_self, B.sp]; simp
      obtain ⟨q2, h11, pr2, s2⟩ := loadA_spec (pc := b + 2) (r := r) (p := q1) (I := I) (R := R)
        (w := w + 1 + 1) (d := 11) (idx := 6) (tag := 9)
        (hc.sub 2 _ (by simp [closureC, loadA, storeA, loadS, storeS, addrC])) (by first | decide | omega) (by first | decide | omega)
      have h11' : q2 11 = (x : ℤ) := by rw [h11, q16]; exact B.stack.1
      obtain ⟨q3, h5, pr3, s3⟩ := loadA_spec (pc := b + 2 + 7) (r := r) (p := q2) (I := I) (R := R)
        (w := w + 1 + 1 + 7) (d := 5) (idx := 11) (tag := fT)
        (hc.sub 9 _ (by simp [closureC, loadA, storeA, loadS, storeS, addrC])) (by first | decide | omega) (by first | decide | omega)
      have s := ((s0.trans s1).trans s2).trans s3
      have pr : ∀ j, j < 14 → j ≠ 5 → j ≠ 6 → j ≠ 11 → q3 j = p j := fun j hj j5 j6 j11 => by
        rw [pr3 j hj j5, pr2 j hj j11, hq1, Function.update_of_ne j6]
      have B' : Base E n mT fT nT oT c q3 I F st :=
        { B with
          p0 := by rw [pr 0 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), B.p0]
          p1 := by rw [pr 1 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), B.p1]
          sp := by rw [pr3 6 (by first | decide | omega) (by first | decide | omega), pr2 6 (by first | decide | omega) (by first | decide | omega), q16]
          stack := B.stack.2
          stF := fun z hz => B.stF z (List.mem_cons_of_mem _ hz) }
      have hx : x ∈ F := B.stF x List.mem_cons_self
      have hch : Chain I nT (q3 5) (adj E x) := by
        rw [h5, h11']; exact B.lists.chain x
      obtain ⟨p', I', F', st', w', sI, B'', sub, fr, kp, cl, bd⟩ :=
        inner t hc x (adj E x) q3 I F st (w + 1 + 1 + 7 + 7) B' hx hch (fun _ h => h)
          (fun a z haz ha hast hax => hcl a z haz ha (by simp [hast, hax]))
          (fun z hz => Or.inr (adj_complete hz))
      have hwx : wt E x = 20 + 50 * (adj E x).length := rfl
      have hμ' : Phi E n F' + (st'.map (wt E)).sum < μ := by
        simp only [List.map_cons, List.sum_cons] at hμ
        have hw : w + 1 + 1 + 7 + 7 ≤ w' := sI.1
        omega
      obtain ⟨p'', I'', F'', w'', sJ, D, bd'⟩ := ih _ hμ' p' I' F' st' w' rfl B'' cl
      refine ⟨p'', I'', F'', w'', (s.trans (by
        rw [show b + 2 + 7 + 7 = b + 16 by omega,
          show w + 1 + 1 + 7 + 7 = w + 1 + 1 + 7 + 7 from rfl]
        exact sI)).trans sJ, ?_, ?_⟩
      · refine
          { sub := sub.trans D.sub, Fn := D.Fn, marks := D.marks, cnt := D.cnt, sound := D.sound,
            closed := D.closed, frame := fr.trans D.frame, keep := ?_ }
        refine (Keep.of_lt (fun j hj hn => ?_)).trans (kp.trans D.keep)
        simp at hn
        exact pr j hj (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
      · simp only [List.map_cons, List.sum_cons]
        omega

structure Side (E : List (ℕ × ℕ)) (n mT fT nT oT c : ℕ) (I : ℤ → ℤ) (F : Finset ℕ) : Prop where
  Fn : F ⊆ Finset.range n
  En : ∀ e ∈ E, e.1 < n ∧ e.2 < n
  lists : Lists I fT nT oT E
  marks : Marks I mT F
  cnt : I (16 * (c : ℤ)) = (F.card : ℤ)
  sound : ∀ x ∈ F, Relation.ReflTransGen (Edge E) 0 x

structure SideDone (E : List (ℕ × ℕ)) (n mT fT nT oT c : ℕ) (I : ℤ → ℤ) (F : Finset ℕ)
    (p p' : ℕ → ℤ) (I' : ℤ → ℤ) (F' : Finset ℕ) : Prop where
  side : Side E n mT fT nT oT c I' F'
  sub : F ⊆ F'
  closed : ∀ a b, Edge E a b → a ∈ F' → b ∈ F'
  frame : Frame mT c I I'
  keep : Keep p p'

set_option maxHeartbeats 1000000 in
/-- Processing the new edge `(u, v)` of `E` on one side: `E` is closed except possibly at this
edge. -/
lemma side (t : Tags mT fT nT oT c) (x y : ℕ) (hx : 3 ≤ x ∧ x ≤ 4) (hy : 3 ≤ y ∧ y ≤ 4)
    (hc : CodeAt b (sideC b x y mT fT nT oT c))
    (p : ℕ → ℤ) (I : ℤ → ℤ) (F : Finset ℕ) (w u v : ℕ)
    (p0 : p 0 = 0) (p1 : p 1 = 1) (px : p x = (u : ℤ)) (py : p y = (v : ℤ))
    (S : Side E n mT fT nT oT c I F) (huv : (u, v) ∈ E)
    (hcl : ∀ a b, Edge E a b → a ∈ F → b ∈ F ∨ (a = u ∧ b = v)) :
    ∃ p' I' F' w', Steps (mk b r p I R w) (mk (b + 97) r p' I' R w') ∧
      SideDone E n mT fT nT oT c I F p p' I' F' ∧
      w' + Phi E n F' ≤ w + Phi E n F + 40 := by
  have ht := t
  obtain ⟨tm, tf, tn, to', tc⟩ := ht
  have hvn : v < n := (S.En _ huv).2
  have noop : (u ∉ F ∨ v ∈ F) → ∀ (q : ℕ → ℤ) (w' : ℕ), Keep p q →
      Steps (mk b r p I R w) (mk (b + 97) r q I R w') → w' ≤ w + 40 →
      ∃ p' I' F' w', Steps (mk b r p I R w) (mk (b + 97) r p' I' R w') ∧
        SideDone E n mT fT nT oT c I F p p' I' F' ∧
        w' + Phi E n F' ≤ w + Phi E n F + 40 := by
    intro h q w' kp s hw
    refine ⟨q, I, F, w', s, ?_, by omega⟩
    refine
      { side := S, sub := Finset.Subset.refl _, closed := ?_, frame := Frame.refl, keep := kp }
    intro a z haz ha
    rcases hcl a z haz ha with h' | ⟨rfl, rfl⟩
    · exact h'
    · rcases h with h | h
      · exact absurd ha h
      · exact h
  obtain ⟨q1, h7, pr1, s1⟩ := loadA_spec (pc := b) (r := r) (p := p) (I := I) (R := R) (w := w)
    (d := 7) (idx := x) (tag := mT)
    (hc.sub 0 _ (by simp [sideC, closureC, loadA, storeA, loadS, storeS, addrC]))
    (by first | decide | omega) (by first | decide | omega)
  have h7' : q1 7 = (if u ∈ F then 1 else 0) := by rw [h7, px, S.marks u]
  have q10 : q1 0 = 0 := by rw [pr1 0 (by first | decide | omega) (by first | decide | omega), p0]
  by_cases huF : u ∈ F
  swap
  · have s2 := go_jle_yes (pc := b + 7) (r := r) (p := q1) (I := I) (R := R) (w := w + 7)
      (q := 7) (q' := 0) (tg := b + 97)
      (hc 7 _ (by simp [sideC, closureC, loadA, storeA, loadS, storeS, addrC]))
      (by rw [h7', q10, if_neg huF]) (Steps.refl _)
    exact noop (Or.inl huF) q1 _ (Keep.of_lt (fun j hj hn => by
      simp at hn; exact pr1 j hj (by first | decide | omega))) (s1.trans s2) (by first | decide | omega)
  have s2 := go_jle_no (pc := b + 7) (r := r) (p := q1) (I := I) (R := R) (w := w + 7)
    (q := 7) (q' := 0) (tg := b + 97)
    (hc 7 _ (by simp [sideC, closureC, loadA, storeA, loadS, storeS, addrC]))
    (by rw [h7', q10, if_pos huF]; omega) (Steps.refl _)
  have q1y : q1 y = (v : ℤ) := by rw [pr1 y (by first | decide | omega) (by first | decide | omega), py]
  obtain ⟨q2, h7b, pr2, s3⟩ := loadA_spec (pc := b + 8) (r := r) (p := q1) (I := I) (R := R)
    (w := w + 7 + 1) (d := 7) (idx := y) (tag := mT)
    (hc.sub 8 _ (by simp [sideC, closureC, loadA, storeA, loadS, storeS, addrC]))
    (by first | decide | omega) (by first | decide | omega)
  have h7c : q2 7 = (if v ∈ F then 1 else 0) := by rw [h7b, q1y, S.marks v]
  have q21 : q2 1 = 1 := by rw [pr2 1 (by first | decide | omega) (by first | decide | omega), pr1 1 (by first | decide | omega) (by first | decide | omega), p1]
  have prq2 : ∀ j, j < 14 → j ≠ 7 → q2 j = p j := fun j hj j7 => by
    rw [pr2 j hj j7, pr1 j hj j7]
  by_cases hvF : v ∈ F
  · have s4 := go_jle_yes (pc := b + 15) (r := r) (p := q2) (I := I) (R := R)
      (w := w + 7 + 1 + 7) (q := 1) (q' := 7) (tg := b + 97)
      (hc 15 _ (by simp [sideC, closureC, loadA, storeA, loadS, storeS, addrC]))
      (by rw [q21, h7c, if_pos hvF]) (Steps.refl _)
    exact noop (Or.inr hvF) q2 _ (Keep.of_lt (fun j hj hn => by
      simp at hn; exact prq2 j hj (by first | decide | omega))) (((s1.trans s2).trans s3).trans s4) (by first | decide | omega)
  have s4 := go_jle_no (pc := b + 15) (r := r) (p := q2) (I := I) (R := R)
    (w := w + 7 + 1 + 7) (q := 1) (q' := 7) (tg := b + 97)
    (hc 15 _ (by simp [sideC, closureC, loadA, storeA, loadS, storeS, addrC]))
    (by rw [q21, h7c, if_neg hvF]; omega) (Steps.refl _)
  have q2y : q2 y = (v : ℤ) := by rw [prq2 y (by first | decide | omega) (by first | decide | omega), py]
  obtain ⟨q3, pr3, s5⟩ := storeA_spec (pc := b + 16) (r := r) (p := q2) (I := I) (R := R)
    (w := w + 7 + 1 + 7 + 1) (idx := y) (tag := mT) (s := 1)
    (hc.sub 16 _ (by simp [sideC, closureC, loadA, storeA, loadS, storeS, addrC]))
    (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
  rw [q2y, q21] at s5
  set I1 := Function.update I (16 * (v : ℤ) + (mT : ℤ)) 1 with hI1
  obtain ⟨q4, h8, pr4, s6⟩ := loadS_spec (pc := b + 23) (r := r) (p := q3) (I := I1) (R := R)
    (w := w + 7 + 1 + 7 + 1 + 7) (d := 8) (j := c)
    (hc.sub 23 _ (by simp [sideC, closureC, loadA, storeA, loadS, storeS, addrC]))
  have h8' : q4 8 = (F.card : ℤ) := by
    rw [h8, hI1, Function.update_of_ne (by first | decide | omega)]
    push_cast; exact S.cnt
  have s7 := go_inc (pc := b + 25) (r := r) (p := q4) (I := I1) (R := R)
    (w := w + 7 + 1 + 7 + 1 + 7 + 2) (q := 8)
    (hc 25 _ (by simp [sideC, closureC, loadA, storeA, loadS, storeS, addrC])) (Steps.refl _)
  rw [h8'] at s7
  set q5 := Function.update q4 8 ((F.card : ℤ) + 1) with hq5
  obtain ⟨q6, pr6, s8⟩ := storeS_spec (pc := b + 26) (r := r) (p := q5) (I := I1) (R := R)
    (w := w + 7 + 1 + 7 + 1 + 7 + 2 + 1) (s := 8) (j := c)
    (hc.sub 26 _ (by simp [sideC, closureC, loadA, storeA, loadS, storeS, addrC])) (by first | decide | omega)
  have q58 : q5 8 = (F.card : ℤ) + 1 := by simp [hq5]
  rw [q58] at s8
  set I2 := Function.update I1 ((16 * c : ℕ) : ℤ) ((F.card : ℤ) + 1) with hI2
  have s9 := go_pset (pc := b + 28) (r := r) (p := q6) (I := I2) (R := R)
    (w := w + 7 + 1 + 7 + 1 + 7 + 2 + 1 + 2) (q := 6) (c := 0)
    (hc 28 _ (by simp [sideC, closureC, loadA, storeA, loadS, storeS, addrC])) (Steps.refl _)
  set q7 := Function.update q6 6 (0 : ℤ) with hq7
  have base7 : ∀ j, j < 14 → j ≠ 6 → j ≠ 7 → j ≠ 8 → q7 j = p j := fun j hj j6 j7 j8 => by
    rw [hq7, Function.update_of_ne j6, pr6 j hj, hq5, Function.update_of_ne j8, pr4 j hj j8,
      pr3 j hj, prq2 j hj j7]
  have q76 : q7 6 = 0 := by simp [hq7]
  have q7y : q7 y = (v : ℤ) := by
    rw [base7 y (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), py]
  obtain ⟨q8, pr8, s10⟩ := storeA_spec (pc := b + 29) (r := r) (p := q7) (I := I2) (R := R)
    (w := w + 7 + 1 + 7 + 1 + 7 + 2 + 1 + 2 + 1) (idx := 6) (tag := 9) (s := y)
    (hc.sub 29 _ (by simp [sideC, closureC, loadA, storeA, loadS, storeS, addrC]))
    (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
  rw [q76, q7y] at s10
  set I3 := Function.update I2 (16 * 0 + ((9 : ℕ) : ℤ)) (v : ℤ) with hI3
  have s11 := go_inc (pc := b + 36) (r := r) (p := q8) (I := I3) (R := R)
    (w := w + 7 + 1 + 7 + 1 + 7 + 2 + 1 + 2 + 1 + 7) (q := 6)
    (hc 36 _ (by simp [sideC, closureC, loadA, storeA, loadS, storeS, addrC])) (Steps.refl _)
  have q86 : q8 6 = 0 := by rw [pr8 6 (by first | decide | omega), q76]
  rw [q86] at s11
  set q9 := Function.update q8 6 ((0 : ℤ) + 1) with hq9
  have s := ((((((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans
    s8).trans s9).trans s10).trans s11)
  have pr9 : ∀ j, j < 14 → j ≠ 6 → j ≠ 7 → j ≠ 8 → q9 j = p j := fun j hj j6 j7 j8 => by
    rw [hq9, Function.update_of_ne j6, pr8 j hj, base7 j hj j6 j7 j8]
  have frame3 : Frame mT c I I3 := by
    intro a ha
    rw [hI3, Function.update_of_ne (by first | decide | omega), hI2,
      Function.update_of_ne (by first | decide | omega), hI1,
      Function.update_of_ne (by first | decide | omega)]
  have marks3 : Marks I3 mT (insert v F) := by
    intro z
    rw [hI3, Function.update_of_ne (by first | decide | omega), hI2,
      Function.update_of_ne (by first | decide | omega), hI1]
    by_cases hz : z = v
    · subst hz; simp
    · rw [Function.update_of_ne (by first | decide | omega), S.marks z]
      simp [hz]
  have cnt3 : I3 (16 * (c : ℤ)) = ((insert v F).card : ℤ) := by
    rw [hI3, Function.update_of_ne (by first | decide | omega), hI2,
      show ((16 * c : ℕ) : ℤ) = 16 * (c : ℤ) by push_cast; rfl, Function.update_self,
      Finset.card_insert_of_notMem hvF]
    push_cast; rfl
  have B : Base E n mT fT nT oT c q9 I3 (insert v F) [v] := by
    refine
      { p0 := ?_, p1 := ?_, sp := ?_, stack := ?_, stF := ?_, Fn := ?_, En := S.En,
        lists := S.lists.frame t frame3, marks := marks3, cnt := cnt3, sound := ?_ }
    · rw [pr9 0 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), p0]
    · rw [pr9 1 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), p1]
    · simp [hq9]
    · exact ⟨by simp [hI3], trivial⟩
    · intro z hz
      rw [List.mem_singleton] at hz
      subst hz; exact Finset.mem_insert_self _ _
    · exact Finset.insert_subset (Finset.mem_range.2 hvn) S.Fn
    · intro z hz
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact (S.sound u huF).tail huv
      · exact S.sound z hz
  have hcl' : ∀ a z, Edge E a z → a ∈ insert v F → a ∉ [v] → z ∈ insert v F := by
    intro a z haz ha hast
    have hav : a ≠ v := fun h => hast (List.mem_singleton.2 h)
    have haF : a ∈ F := (Finset.mem_insert.1 ha).resolve_left hav
    rcases hcl a z haz haF with h | ⟨_, rfl⟩
    · exact Finset.mem_insert_of_mem h
    · exact Finset.mem_insert_self _ _
  have hc37 : CodeAt (b + 37) (closureC (b + 37) mT fT nT oT c) :=
    hc.sub 37 _ (by
      rw [List.take_of_length_le]
      · simp [sideC, loadA, storeA, loadS, storeS, addrC]
      · simp [sideC, loadA, storeA, loadS, storeS, addrC])
  obtain ⟨p', I', F', w', sc, D, bd⟩ :=
    closure (E := E) (n := n) (r := r) (R := R) t hc37 _ q9 I3 (insert v F) [v]
      (w + 7 + 1 + 7 + 1 + 7 + 2 + 1 + 2 + 1 + 7 + 1) rfl B hcl'
  rw [show b + 37 + 60 = b + 97 by omega] at sc
  refine ⟨p', I', F', w', s.trans sc, ?_, ?_⟩
  · refine
      { side := ⟨D.Fn, S.En, S.lists.frame t (frame3.trans D.frame), D.marks, D.cnt, D.sound⟩
        sub := (Finset.subset_insert _ _).trans D.sub, closed := D.closed,
        frame := frame3.trans D.frame, keep := ?_ }
    refine (Keep.of_lt (fun j hj hn => ?_)).trans D.keep
    simp at hn
    exact pr9 j hj (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
  · have e1 := Phi_insert (E := E) hvn hvF
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at bd
    omega

end IncApproxVC.Dev.C73
end

section
/-! The processing loop. -/

namespace IncApproxVC.Dev.C73

open PNormReg IncApproxVC.Oblivious

variable {r : ℕ → ℝ} {R : ℤ → ℝ} {n : ℕ}

def rev (E : List (ℕ × ℕ)) : List (ℕ × ℕ) := E.map Prod.swap

def Queue (I : ℤ → ℤ) (Q : List (ℕ × ℕ)) : Prop :=
  ∀ (k : ℕ) (e : ℕ × ℕ), Q[k]? = some e →
    I (16 * ((k : ℤ) + 1) + 1) = (e.1 : ℤ) ∧ I (16 * ((k : ℤ) + 1) + 2) = (e.2 : ℤ)

/-- Both reachability structures are up to date for the edge list `P`. -/
structure Both (n : ℕ) (I : ℤ → ℤ) (P : List (ℕ × ℕ)) (F G : Finset ℕ) : Prop where
  fwd : Side P n 7 5 3 2 6 I F
  bwd : Side (rev P) n 8 6 4 1 7 I G
  fc : ∀ a b, Edge P a b → a ∈ F → b ∈ F
  gc : ∀ a b, Edge (rev P) a b → a ∈ G → b ∈ G
  f0 : 0 ∈ F
  g0 : 0 ∈ G

/-- The cells the processing loop leaves alone. -/
def Safe (a : ℤ) : Prop :=
  a % 16 ≤ 2 ∧ a ≠ 64 ∧ a ≠ 96 ∧ a ≠ 112

lemma link {I : ℤ → ℤ} {fT nT oT : ℕ} {E : List (ℕ × ℕ)} (x y : ℕ)
    (hf : 5 ≤ fT ∧ fT ≤ 6) (hn : 3 ≤ nT ∧ nT ≤ 4) (ho : 1 ≤ oT ∧ oT ≤ 2)
    (l : Lists I fT nT oT E) (hy : I (16 * ((E.length : ℤ) + 1) + (oT : ℤ)) = (y : ℤ)) :
    Lists (Function.update (Function.update I (16 * ((E.length : ℤ) + 1) + (nT : ℤ))
      (I (16 * (x : ℤ) + (fT : ℤ)))) (16 * (x : ℤ) + (fT : ℤ)) ((E.length : ℤ) + 1))
      fT nT oT (E ++ [(x, y)]) := by
  constructor
  · intro k e hk
    rw [Function.update_of_ne (by first | decide | omega), Function.update_of_ne (by first | decide | omega)]
    rcases lt_trichotomy k E.length with h | h | h
    · rw [List.getElem?_append_left h] at hk
      exact l.other k e hk
    · subst h
      simp at hk
      subst hk
      exact hy
    · rw [List.getElem?_eq_none (by simp; omega)] at hk
      exact absurd hk (by simp)
  · intro z
    have old : ∀ z : ℕ, Chain (Function.update (Function.update I
        (16 * ((E.length : ℤ) + 1) + (nT : ℤ)) (I (16 * (x : ℤ) + (fT : ℤ))))
        (16 * (x : ℤ) + (fT : ℤ)) ((E.length : ℤ) + 1)) nT (I (16 * (z : ℤ) + (fT : ℤ)))
        (adj E z) := by
      intro z
      refine (l.chain z).congr (fun k hk => ?_)
      have := (adj_mem hk).2.1
      rw [Function.update_of_ne (by first | decide | omega), Function.update_of_ne (by first | decide | omega)]
    rw [adj_snoc]
    dsimp only
    by_cases h : x = z
    · subst h
      rw [if_pos rfl, Function.update_self]
      refine ⟨by push_cast; rfl, by omega, ?_⟩
      rw [Function.update_of_ne (by first | decide | omega),
        show (16 * ((E.length + 1 : ℕ) : ℤ) + (nT : ℤ)) = 16 * ((E.length : ℤ) + 1) + (nT : ℤ) by
          push_cast; rfl, Function.update_self]
      exact old x
    · rw [if_neg h, Function.update_of_ne (by first | decide | omega), Function.update_of_ne (by first | decide | omega)]
      exact old z

lemma rev_snoc (P : List (ℕ × ℕ)) (u v : ℕ) : rev (P ++ [(u, v)]) = rev P ++ [(v, u)] := by
  simp [rev]

lemma Phi_snoc (E : List (ℕ × ℕ)) (e : ℕ × ℕ) (n : ℕ) (F : Finset ℕ) :
    Phi (E ++ [e]) n F ≤ Phi E n F + 50 := by
  unfold Phi
  have : ∀ x, wt (E ++ [e]) x = wt E x + if e.1 = x then 50 else 0 := by
    intro x
    unfold wt
    rw [adj_snoc]
    split <;> simp <;> omega
  simp only [this, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq]
  split <;> omega

lemma Sound_snoc {E : List (ℕ × ℕ)} {e : ℕ × ℕ} {x : ℕ}
    (h : Relation.ReflTransGen (Edge E) 0 x) : Relation.ReflTransGen (Edge (E ++ [e])) 0 x :=
  Relation.ReflTransGen.mono (fun _ _ (h : _ ∈ E) => List.mem_append_left _ h) _ _ h

set_option maxHeartbeats 1000000 in
/-- One iteration of the processing loop: edge number `h + 1`. -/
lemma iter (Q : List (ℕ × ℕ)) (hQn : ∀ e ∈ Q, e.1 < n ∧ e.2 < n)
    (p : ℕ → ℤ) (I : ℤ → ℤ) (F G : Finset ℕ) (h w : ℕ)
    (p0 : p 0 = 0) (p1 : p 1 = 1) (p2 : p 2 = (n : ℤ)) (p9 : p 9 = (h : ℤ))
    (p10 : p 10 = (Q.length : ℤ)) (hq : Queue I Q) (hh : h < Q.length)
    (B : Both n I (Q.take h) F G) :
    ∃ p' I' F' G' w', Steps (mk 137 r p I R w) (mk 137 r p' I' R w') ∧
      p' 0 = 0 ∧ p' 1 = 1 ∧ p' 2 = (n : ℤ) ∧ p' 9 = ((h + 1 : ℕ) : ℤ) ∧
      p' 10 = (Q.length : ℤ) ∧ Both n I' (Q.take (h + 1)) F' G' ∧ (∀ a, Safe a → I' a = I a) ∧
      I' 64 = ((h + 1 : ℕ) : ℤ) ∧ w' + Phi (Q.take (h + 1)) n F' + Phi (rev (Q.take (h + 1))) n G' ≤
        w + Phi (Q.take h) n F + Phi (rev (Q.take h)) n G + 250 := by
  obtain ⟨u, v, huv⟩ : ∃ u v, Q[h]? = some (u, v) := by
    exact ⟨_, _, List.getElem?_eq_getElem hh⟩
  have huvm : (u, v) ∈ Q := List.mem_of_getElem? huv
  have hun : u < n := (hQn _ huvm).1
  have hvn : v < n := (hQn _ huvm).2
  set P := Q.take h with hP
  have hPl : P.length = h := by simp [hP]; omega
  have hP' : Q.take (h + 1) = P ++ [(u, v)] := by
    rw [List.take_add_one, huv]; rfl
  have hqu := (hq h _ huv).1
  have hqv := (hq h _ huv).2
  have s0 := go_jle_no (pc := 137) (r := r) (p := p) (I := I) (R := R) (w := w) (q := 10)
    (q' := 9) (tg := 392) (by rfl) (by rw [p10, p9]; omega) (Steps.refl _)
  have s1 := go_inc (pc := 138) (r := r) (p := p) (I := I) (R := R) (w := w + 1) (q := 9)
    (by rfl) (Steps.refl _)
  set q1 := Function.update p 9 (p 9 + 1) with hq1
  have q19 : q1 9 = (h : ℤ) + 1 := by simp [hq1, p9]
  obtain ⟨q2, h3, pr2, s2⟩ := loadA_spec (pc := 139) (r := r) (p := q1) (I := I) (R := R)
    (w := w + 1 + 1) (d := 3) (idx := 9) (tag := 1) (CodeAt.of_drop (by rfl)) (by first | decide | omega) (by first | decide | omega)
  have q23 : q2 3 = (u : ℤ) := by rw [h3, q19]; exact hqu
  have q29 : q2 9 = (h : ℤ) + 1 := by rw [pr2 9 (by first | decide | omega) (by first | decide | omega), q19]
  obtain ⟨q3, h4, pr3, s3⟩ := loadA_spec (pc := 146) (r := r) (p := q2) (I := I) (R := R)
    (w := w + 1 + 1 + 7) (d := 4) (idx := 9) (tag := 2) (CodeAt.of_drop (by rfl)) (by first | decide | omega)
    (by first | decide | omega)
  have q34 : q3 4 = (v : ℤ) := by rw [h4, q29]; exact hqv
  have q33 : q3 3 = (u : ℤ) := by rw [pr3 3 (by first | decide | omega) (by first | decide | omega), q23]
  have q39 : q3 9 = (h : ℤ) + 1 := by rw [pr3 9 (by first | decide | omega) (by first | decide | omega), q29]
  -- link into the out-list of `u`
  obtain ⟨q4, h7, pr4, s4⟩ := loadA_spec (pc := 153) (r := r) (p := q3) (I := I) (R := R)
    (w := w + 1 + 1 + 7 + 7) (d := 7) (idx := 3) (tag := 5) (CodeAt.of_drop (by rfl)) (by first | decide | omega)
    (by first | decide | omega)
  have q47 : q4 7 = I (16 * (u : ℤ) + 5) := by rw [h7, q33]; rfl
  obtain ⟨q5, pr5, s5⟩ := storeA_spec (pc := 160) (r := r) (p := q4) (I := I) (R := R)
    (w := w + 1 + 1 + 7 + 7 + 7) (idx := 9) (tag := 3) (s := 7) (CodeAt.of_drop (by rfl))
    (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
  rw [pr4 9 (by first | decide | omega) (by first | decide | omega), q39, q47] at s5
  set I1 := Function.update I (16 * ((h : ℤ) + 1) + ((3 : ℕ) : ℤ)) (I (16 * (u : ℤ) + 5)) with hI1
  obtain ⟨q6, pr6, s6⟩ := storeA_spec (pc := 167) (r := r) (p := q5) (I := I1) (R := R)
    (w := w + 1 + 1 + 7 + 7 + 7 + 7) (idx := 3) (tag := 5) (s := 9) (CodeAt.of_drop (by rfl))
    (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
  have q53 : q5 3 = (u : ℤ) := by rw [pr5 3 (by first | decide | omega), pr4 3 (by first | decide | omega) (by first | decide | omega), q33]
  have q59 : q5 9 = (h : ℤ) + 1 := by rw [pr5 9 (by first | decide | omega), pr4 9 (by first | decide | omega) (by first | decide | omega), q39]
  rw [q53, q59] at s6
  set I2 := Function.update I1 (16 * (u : ℤ) + ((5 : ℕ) : ℤ)) ((h : ℤ) + 1) with hI2
  have q64 : q6 4 = (v : ℤ) := by
    rw [pr6 4 (by first | decide | omega), pr5 4 (by first | decide | omega), pr4 4 (by first | decide | omega) (by first | decide | omega), q34]
  -- link into the in-list of `v`
  obtain ⟨q7, h7', pr7, s7⟩ := loadA_spec (pc := 174) (r := r) (p := q6) (I := I2) (R := R)
    (w := w + 1 + 1 + 7 + 7 + 7 + 7 + 7) (d := 7) (idx := 4) (tag := 6) (CodeAt.of_drop (by rfl))
    (by first | decide | omega) (by first | decide | omega)
  have q77 : q7 7 = I2 (16 * (v : ℤ) + 6) := by rw [h7', q64]; rfl
  have q79 : q7 9 = (h : ℤ) + 1 := by rw [pr7 9 (by first | decide | omega) (by first | decide | omega), pr6 9 (by first | decide | omega), q59]
  obtain ⟨q8, pr8, s8⟩ := storeA_spec (pc := 181) (r := r) (p := q7) (I := I2) (R := R)
    (w := w + 1 + 1 + 7 + 7 + 7 + 7 + 7 + 7) (idx := 9) (tag := 4) (s := 7)
    (CodeAt.of_drop (by rfl)) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
  rw [q79, q77] at s8
  set I3 := Function.update I2 (16 * ((h : ℤ) + 1) + ((4 : ℕ) : ℤ)) (I2 (16 * (v : ℤ) + 6)) with hI3
  obtain ⟨q9, pr9, s9⟩ := storeA_spec (pc := 188) (r := r) (p := q8) (I := I3) (R := R)
    (w := w + 1 + 1 + 7 + 7 + 7 + 7 + 7 + 7 + 7) (idx := 4) (tag := 6) (s := 9)
    (CodeAt.of_drop (by rfl)) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
  have q84 : q8 4 = (v : ℤ) := by rw [pr8 4 (by first | decide | omega), pr7 4 (by first | decide | omega) (by first | decide | omega), q64]
  have q89 : q8 9 = (h : ℤ) + 1 := by rw [pr8 9 (by first | decide | omega), q79]
  rw [q84, q89] at s9
  set I4 := Function.update I3 (16 * (v : ℤ) + ((6 : ℕ) : ℤ)) ((h : ℤ) + 1) with hI4
  have s := ((((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).trans
    s7).trans s8).trans s9
  have base : ∀ j, j < 14 → j ≠ 3 → j ≠ 4 → j ≠ 7 → j ≠ 9 → q9 j = p j := by
    intro j hj j3 j4 j7 j9
    rw [pr9 j hj, pr8 j hj, pr7 j hj j7, pr6 j hj, pr5 j hj, pr4 j hj j7, pr3 j hj j4,
      pr2 j hj j3, hq1, Function.update_of_ne j9]
  have q93 : q9 3 = (u : ℤ) := by
    rw [pr9 3 (by first | decide | omega), pr8 3 (by first | decide | omega), pr7 3 (by first | decide | omega) (by first | decide | omega), pr6 3 (by first | decide | omega), q53]
  have q94 : q9 4 = (v : ℤ) := by rw [pr9 4 (by first | decide | omega), q84]
  have q99 : q9 9 = (h : ℤ) + 1 := by rw [pr9 9 (by first | decide | omega), q89]
  have I4low : ∀ a : ℤ, a < 0 → I4 a = I a := by
    intro a ha
    have key : ∀ (x : ℕ) (t : ℕ), a ≠ 16 * (x : ℤ) + (t : ℤ) := fun x t e => by
      clear * - ha e; omega
    have key' : ∀ (x : ℕ) (t : ℕ), a ≠ 16 * ((x : ℤ) + 1) + (t : ℤ) := fun x t e => by
      clear * - ha e; omega
    rw [hI4, Function.update_of_ne (key v 6), hI3, Function.update_of_ne (key' h 4), hI2,
      Function.update_of_ne (key u 5), hI1, Function.update_of_ne (key' h 3)]
  have I4keep : ∀ a : ℤ, a % 16 ≠ 3 → a % 16 ≠ 4 → a % 16 ≠ 5 → a % 16 ≠ 6 → I4 a = I a :=
    fun a h3 h4 h5 h6 => by
      have key : ∀ (x : ℤ) (t : ℕ), t < 16 → a % 16 ≠ (t : ℤ) → a ≠ 16 * x + (t : ℤ) :=
        fun x t ht hm e => by
          clear * - ht hm e; omega
      rw [hI4, Function.update_of_ne (key _ 6 (by decide) h6), hI3,
        Function.update_of_ne (key _ 4 (by decide) h4), hI2,
        Function.update_of_ne (key _ 5 (by decide) h5), hI1,
        Function.update_of_ne (key _ 3 (by decide) h3)]
  have hrevl : (rev P).length = h := by simp [rev, hPl]
  -- the forward lists
  have lf : Lists I4 5 3 2 (P ++ [(u, v)]) := by
    have l1 := link (I := I) (fT := 5) (nT := 3) (oT := 2) (E := P) u v (by first | decide | omega) (by first | decide | omega)
      (by first | decide | omega) B.fwd.lists (by rw [hPl]; exact hqv)
    rw [hPl] at l1
    change Lists I2 5 3 2 (P ++ [(u, v)]) at l1
    constructor
    · intro k e hk
      rw [hI4, Function.update_of_ne (by first | decide | omega), hI3,
        Function.update_of_ne (by first | decide | omega)]
      exact l1.other k e hk
    · intro z
      have e : I4 (16 * (z : ℤ) + ((5 : ℕ) : ℤ)) = I2 (16 * (z : ℤ) + ((5 : ℕ) : ℤ)) := by
        rw [hI4, Function.update_of_ne (by first | decide | omega), hI3,
          Function.update_of_ne (by first | decide | omega)]
      rw [e]
      refine (l1.chain z).congr (fun k _ => ?_)
      rw [hI4, Function.update_of_ne (by first | decide | omega), hI3,
        Function.update_of_ne (by first | decide | omega)]
  have lb : Lists I4 6 4 1 (rev P ++ [(v, u)]) := by
    have lb2 : Lists I2 6 4 1 (rev P) := by
      constructor
      · intro k e hk
        rw [hI2, Function.update_of_ne (by first | decide | omega), hI1,
          Function.update_of_ne (by first | decide | omega)]
        exact B.bwd.lists.other k e hk
      · intro z
        have e : I2 (16 * (z : ℤ) + ((6 : ℕ) : ℤ)) = I (16 * (z : ℤ) + ((6 : ℕ) : ℤ)) := by
          rw [hI2, Function.update_of_ne (by first | decide | omega), hI1,
            Function.update_of_ne (by first | decide | omega)]
        rw [e]
        refine (B.bwd.lists.chain z).congr (fun k _ => ?_)
        rw [hI2, Function.update_of_ne (by first | decide | omega), hI1,
          Function.update_of_ne (by first | decide | omega)]
    have l1 := link (I := I2) (fT := 6) (nT := 4) (oT := 1) (E := rev P) v u (by first | decide | omega)
      (by first | decide | omega) (by first | decide | omega) lb2 (by
        rw [hrevl, hI2, Function.update_of_ne (by first | decide | omega), hI1,
          Function.update_of_ne (by first | decide | omega)]
        exact hqu)
    rw [hrevl] at l1
    exact l1
  have Sf : Side (P ++ [(u, v)]) n 7 5 3 2 6 I4 F := by
    refine
      { Fn := B.fwd.Fn, En := ?_, lists := lf, marks := fun z => ?_, cnt := ?_,
        sound := fun x hx => Sound_snoc (B.fwd.sound x hx) }
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact B.fwd.En e he
      · rw [List.mem_singleton] at he; subst he; exact ⟨hun, hvn⟩
    · rw [I4keep _ (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)]
      exact B.fwd.marks z
    · rw [I4keep _ (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)]
      exact B.fwd.cnt
  have Sb : Side (rev P ++ [(v, u)]) n 8 6 4 1 7 I4 G := by
    refine
      { Fn := B.bwd.Fn, En := ?_, lists := lb, marks := fun z => ?_, cnt := ?_,
        sound := fun x hx => Sound_snoc (B.bwd.sound x hx) }
    · intro e he
      rcases List.mem_append.1 he with he | he
      · exact B.bwd.En e he
      · rw [List.mem_singleton] at he; subst he; exact ⟨hvn, hun⟩
    · rw [I4keep _ (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)]
      exact B.bwd.marks z
    · rw [I4keep _ (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)]
      exact B.bwd.cnt
  obtain ⟨a1, J1, F', w1, t1, D1, bd1⟩ := side (r := r) (R := R) (b := 195)
    (E := P ++ [(u, v)]) (n := n) ⟨by omega, by omega, by omega, by omega, by omega⟩
    3 4 (by first | decide | omega) (by first | decide | omega) (CodeAt.of_drop (by rfl)) q9 I4 F
    (w + 1 + 1 + 7 + 7 + 7 + 7 + 7 + 7 + 7 + 7) u v
    (by rw [base 0 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), p0])
    (by rw [base 1 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), p1])
    q93 q94 Sf (List.mem_append_right _ (List.mem_singleton.2 rfl)) (by
      intro a b hab ha
      rcases List.mem_append.1 hab with hab | hab
      · exact Or.inl (B.fc a b hab ha)
      · rw [List.mem_singleton] at hab
        exact Or.inr (Prod.mk.inj hab))
  have k1 := D1.keep
  have Sb1 : Side (rev P ++ [(v, u)]) n 8 6 4 1 7 J1 G := by
    have hs : ∀ a : ℤ, (a % 16 ≠ 7 ∧ a % 16 ≠ 9 ∧ a ≠ 96) → J1 a = I4 a := fun a ha =>
      D1.frame a (Or.inr (by simpa using ha))
    refine
      { Fn := Sb.Fn, En := Sb.En, lists := ?_, marks := fun z => ?_, cnt := ?_, sound := Sb.sound }
    · constructor
      · intro k e hk
        rw [hs _ (by first | decide | omega)]
        exact Sb.lists.other k e hk
      · intro z
        rw [hs _ (by first | decide | omega)]
        exact (Sb.lists.chain z).congr (fun k _ => hs _ (by first | decide | omega))
    · rw [hs _ (by first | decide | omega)]
      exact Sb.marks z
    · rw [hs _ (by refine ⟨?_, ?_, ?_⟩ <;> norm_num)]
      exact Sb.cnt
  obtain ⟨a2, J2, G', w2, t2, D2, bd2⟩ := side (r := r) (R := R) (b := 292)
    (E := rev P ++ [(v, u)]) (n := n) ⟨by omega, by omega, by omega, by omega, by omega⟩
    4 3 (by first | decide | omega) (by first | decide | omega) (CodeAt.of_drop (by rfl)) a1 J1 G w1 v u
    (by rw [k1.1, base 0 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), p0])
    (by rw [k1.2.1, base 1 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), p1])
    (by rw [k1.2.2.2.2.1, q94]) (by rw [k1.2.2.2.1, q93]) Sb1
    (List.mem_append_right _ (List.mem_singleton.2 rfl)) (by
      intro a b hab ha
      rcases List.mem_append.1 hab with hab | hab
      · exact Or.inl (B.gc a b hab ha)
      · rw [List.mem_singleton] at hab
        exact Or.inr (Prod.mk.inj hab))
  have k2 := D2.keep
  have Sf2 : Side (P ++ [(u, v)]) n 7 5 3 2 6 J2 F' := by
    have hs : ∀ a : ℤ, (a % 16 ≠ 8 ∧ a % 16 ≠ 9 ∧ a ≠ 112) → J2 a = J1 a := fun a ha =>
      D2.frame a (Or.inr (by simpa using ha))
    have S := D1.side
    refine
      { Fn := S.Fn, En := S.En, lists := ?_, marks := fun z => ?_, cnt := ?_, sound := S.sound }
    · constructor
      · intro k e hk
        rw [hs _ (by first | decide | omega)]
        exact S.lists.other k e hk
      · intro z
        rw [hs _ (by first | decide | omega)]
        exact (S.lists.chain z).congr (fun k _ => hs _ (by first | decide | omega))
    · rw [hs _ (by first | decide | omega)]
      exact S.marks z
    · rw [hs _ (by refine ⟨?_, ?_, ?_⟩ <;> norm_num)]
      exact S.cnt
  have a29 : a2 9 = (h : ℤ) + 1 := by rw [k2.2.2.2.2.2.1, k1.2.2.2.2.2.1, q99]
  obtain ⟨a3, pr10, s10⟩ := storeS_spec (pc := 389) (r := r) (p := a2) (I := J2) (R := R)
    (w := w2) (s := 9) (j := 4) (CodeAt.of_drop (by rfl)) (by first | decide | omega)
  rw [a29] at s10
  set J3 := Function.update J2 ((16 * 4 : ℕ) : ℤ) ((h : ℤ) + 1) with hJ3
  have s11 := go_jle_yes (pc := 391) (r := r) (p := a3) (I := J3) (R := R) (w := w2 + 2) (q := 0)
    (q' := 0) (tg := 137) (by rfl) le_rfl (Steps.refl _)
  rw [show (195 : ℕ) + 97 = 292 from rfl] at t1
  rw [show (292 : ℕ) + 97 = 389 from rfl] at t2
  have hJ3s : ∀ a : ℤ, a ≠ 64 → J3 a = J2 a := fun a ha => by
    rw [hJ3, Function.update_of_ne (by simpa using ha)]
  refine ⟨a3, J3, F', G', w2 + 2 + 1, (((s.trans t1).trans t2).trans s10).trans s11,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pr10 0 (by first | decide | omega), k2.1, k1.1,
      base 0 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), p0]
  · rw [pr10 1 (by first | decide | omega), k2.2.1, k1.2.1,
      base 1 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), p1]
  · rw [pr10 2 (by first | decide | omega), k2.2.2.1, k1.2.2.1,
      base 2 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), p2]
  · rw [pr10 9 (by first | decide | omega), a29]; push_cast; rfl
  · rw [pr10 10 (by first | decide | omega), k2.2.2.2.2.2.2, k1.2.2.2.2.2.2,
      base 10 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), p10]
  · rw [hP']
    have S2 := D2.side
    refine
      { fwd := ?_, bwd := ?_, fc := D1.closed, gc := ?_,
        f0 := D1.sub B.f0, g0 := D2.sub B.g0 }
    · refine
        { Fn := Sf2.Fn, En := Sf2.En, lists := ?_, marks := fun z => ?_, cnt := ?_,
          sound := Sf2.sound }
      · constructor
        · intro k e hk
          rw [hJ3s _ (by first | decide | omega)]
          exact Sf2.lists.other k e hk
        · intro z
          rw [hJ3s _ (by first | decide | omega)]
          exact (Sf2.lists.chain z).congr (fun k _ => hJ3s _ (by first | decide | omega))
      · rw [hJ3s _ (by first | decide | omega)]
        exact Sf2.marks z
      · rw [hJ3s _ (by norm_num)]
        exact Sf2.cnt
    · rw [rev_snoc]
      refine
        { Fn := S2.Fn, En := S2.En, lists := ?_, marks := fun z => ?_, cnt := ?_, sound := S2.sound }
      · constructor
        · intro k e hk
          rw [hJ3s _ (by first | decide | omega)]
          exact S2.lists.other k e hk
        · intro z
          rw [hJ3s _ (by first | decide | omega)]
          exact (S2.lists.chain z).congr (fun k _ => hJ3s _ (by first | decide | omega))
      · rw [hJ3s _ (by first | decide | omega)]
        exact S2.marks z
      · rw [hJ3s _ (by norm_num)]
        exact S2.cnt
    · rw [rev_snoc]; exact D2.closed
  · intro a ha
    unfold Safe at ha
    rw [hJ3s a (by first | decide | omega), D2.frame a (by first | decide | omega), D1.frame a (by first | decide | omega)]
    exact I4keep a (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
  · rw [hJ3, show ((16 * 4 : ℕ) : ℤ) = 64 by norm_num, Function.update_self]
    push_cast; rfl
  · rw [hP', rev_snoc]
    have e1 := Phi_snoc P (u, v) n F
    have e2 := Phi_snoc (rev P) (v, u) n G
    have f1 : Phi (P ++ [(u, v)]) n F' ≤ Phi (P ++ [(u, v)]) n F' := le_rfl
    omega

/-- The processing loop, from its head to the answer code. -/
lemma loop (Q : List (ℕ × ℕ)) (hQn : ∀ e ∈ Q, e.1 < n ∧ e.2 < n) :
    ∀ (d : ℕ) (p : ℕ → ℤ) (I : ℤ → ℤ) (F G : Finset ℕ) (h w : ℕ), h + d = Q.length →
    p 0 = 0 → p 1 = 1 → p 2 = (n : ℤ) → p 9 = (h : ℤ) → p 10 = (Q.length : ℤ) → Queue I Q →
    Both n I (Q.take h) F G → I 64 = (h : ℤ) →
    ∃ p' I' F' G' w', Steps (mk 137 r p I R w) (mk 392 r p' I' R w') ∧
      p' 0 = 0 ∧ p' 1 = 1 ∧ p' 2 = (n : ℤ) ∧ Both n I' Q F' G' ∧ (∀ a, Safe a → I' a = I a) ∧
      I' 64 = (Q.length : ℤ) ∧ w' + Phi Q n F' + Phi (rev Q) n G' ≤
        w + Phi (Q.take h) n F + Phi (rev (Q.take h)) n G + 250 * d + 1 := by
  intro d
  induction d with
  | zero =>
    intro p I F G h w hd p0 p1 p2 p9 p10 hq B hH
    have e : Q.take h = Q := List.take_of_length_le (by first | decide | omega)
    have s := go_jle_yes (pc := 137) (r := r) (p := p) (I := I) (R := R) (w := w) (q := 10)
      (q' := 9) (tg := 392) (by rfl) (by rw [p10, p9]; omega) (Steps.refl _)
    rw [e] at B ⊢
    exact ⟨p, I, F, G, w + 1, s, p0, p1, p2, B, fun _ _ => rfl,
      by rw [hH]; congr 1 <;> omega, by omega⟩
  | succ d ih =>
    intro p I F G h w hd p0 p1 p2 p9 p10 hq B hH
    obtain ⟨p', I', F', G', w', s, q0, q1, q2, q9, q10, B', safe, hH', bd⟩ :=
      iter (r := r) (R := R) Q hQn p I F G h w p0 p1 p2 p9 p10 hq (by first | decide | omega) B
    have hq' : Queue I' Q := by
      intro k e hk
      rw [safe _ (by unfold Safe; omega), safe _ (by unfold Safe; omega)]
      exact hq k e hk
    obtain ⟨p'', I'', F'', G'', w'', s', r0, r1, r2, B'', safe', hH'', bd'⟩ :=
      ih p' I' F' G' (h + 1) w' (by first | decide | omega) q0 q1 q2 q9 q10 hq' B' hH'
    exact ⟨p'', I'', F'', G'', w'', s.trans s', r0, r1, r2, B'',
      fun a ha => (safe' a ha).trans (safe a ha), hH'', by omega⟩

end IncApproxVC.Dev.C73
end

section
/-! The input layout, and the loop that loads the initial graph into the queue. -/

namespace IncApproxVC.Dev.C73

open PNormReg IncApproxVC.Oblivious

variable {n : ℕ}

def pairN (e : Fin n × Fin n) : ℕ × ℕ := (e.1.val, e.2.val)

/-- The out-neighbours of `v`, sorted. -/
def nb (G : IncApproxVC.Oblivious.Digraph (Fin n)) (v : Fin n) : List (Fin n) :=
  ((G.edges.filter (fun e => e.1 = v)).image Prod.snd).sort (· ≤ ·)

def od (G : IncApproxVC.Oblivious.Digraph (Fin n)) (v : Fin n) : ℕ := (G.edges.filter (fun e => e.1 = v)).card
def idg (G : IncApproxVC.Oblivious.Digraph (Fin n)) (v : Fin n) : ℕ := (G.edges.filter (fun e => e.2 = v)).card

lemma outList_eq (G : IncApproxVC.Oblivious.Digraph (Fin n)) (v : Fin n) : outList G v = (nb G v).map vword := rfl

lemma nb_length (G : IncApproxVC.Oblivious.Digraph (Fin n)) (v : Fin n) : (nb G v).length = od G v := by
  unfold nb od
  rw [Finset.length_sort, Finset.card_image_of_injOn]
  intro a ha b hb h
  simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
  exact Prod.ext (ha.2.trans hb.2.symm) h

lemma outList_length (G : IncApproxVC.Oblivious.Digraph (Fin n)) (v : Fin n) : (outList G v).length = od G v := by
  rw [outList_eq, List.length_map, nb_length]

lemma inList_length (G : IncApproxVC.Oblivious.Digraph (Fin n)) (v : Fin n) : (inList G v).length = idg G v := by
  unfold inList idg
  rw [List.length_map, Finset.length_sort, Finset.card_image_of_injOn]
  intro a ha b hb h
  simp only [Finset.coe_filter, Set.mem_setOf_eq] at ha hb
  exact Prod.ext h (ha.2.trans hb.2.symm)

lemma block_length (G : IncApproxVC.Oblivious.Digraph (Fin n)) (v : Fin n) :
    (vertexBlock G v).length = 2 + od G v + idg G v := by
  simp only [vertexBlock, List.length_append, List.length_cons, outList_length, inList_length]
  omega

def blocks (G : IncApproxVC.Oblivious.Digraph (Fin n)) : List (List ℤ) := (List.finRange n).map (vertexBlock G)

/-- The word index at which the block of vertex `v` starts. -/
def start (G : IncApproxVC.Oblivious.Digraph (Fin n)) (v : ℕ) : ℕ := 2 + n + (((blocks G).take v).map List.length).sum

def words (G : IncApproxVC.Oblivious.Digraph (Fin n)) : List ℤ := initWords [0, (n : ℤ)] G

lemma words_eq (G : IncApproxVC.Oblivious.Digraph (Fin n)) :
    words G = [0, (n : ℤ)] ++ ((List.finRange n).map fun v => ((start G v.val : ℕ) : ℤ)) ++
      (blocks G).flatten := by
  simp only [words, initWords, adjacencyWords, List.length_cons, List.length_nil,
    List.pure_def, List.bind_eq_flatMap, List.flatMap_pure_eq_map, List.map_map,
    List.append_assoc, ← List.map_eq_flatMap]
  simp [start, blocks, Function.comp_def, add_assoc]

lemma getElem_flatten_block (L : List (List ℤ)) (v : ℕ) (b : List ℤ) (j : ℕ) (hv : L[v]? = some b)
    (hj : j < b.length) :
    L.flatten[((L.take v).map List.length).sum + j]? = b[j]? := by
  induction L generalizing v with
  | nil => simp at hv
  | cons a L ih =>
    cases v with
    | zero =>
      simp at hv
      subst hv
      simp [List.getElem?_append_left hj]
    | succ v =>
      simp only [List.getElem?_cons_succ] at hv
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.flatten_cons]
      rw [add_assoc, List.getElem?_append_right (by first | decide | omega), Nat.add_sub_cancel_left]
      exact ih v hv

lemma words_n (G : IncApproxVC.Oblivious.Digraph (Fin n)) : (words G)[1]? = some (n : ℤ) := by
  rw [words_eq]; rfl

lemma words_tag (G : IncApproxVC.Oblivious.Digraph (Fin n)) : (words G)[0]? = some 0 := by
  rw [words_eq]; rfl

lemma words_start (G : IncApproxVC.Oblivious.Digraph (Fin n)) (v : ℕ) (hv : v < n) :
    (words G)[2 + v]? = some ((start G v : ℕ) : ℤ) := by
  rw [words_eq, List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by simp)]
  simp [hv]

lemma words_block (G : IncApproxVC.Oblivious.Digraph (Fin n)) (v : Fin n) (j : ℕ) (hj : j < (vertexBlock G v).length) :
    (words G)[start G v.val + j]? = (vertexBlock G v)[j]? := by
  rw [words_eq, List.getElem?_append_right (by simp [start]; omega)]
  have e : start G v.val + j - ([0, (n : ℤ)] ++ ((List.finRange n).map
      fun v => ((start G v.val : ℕ) : ℤ))).length =
      (((blocks G).take v.val).map List.length).sum + j := by
    simp [start]; omega
  rw [e]
  refine getElem_flatten_block _ _ _ _ ?_ hj
  simp [blocks]

/-- The facts about the input memory used by the program. -/
structure Input (G : IncApproxVC.Oblivious.Digraph (Fin n)) (I : ℤ → ℤ) : Prop where
  strt : ∀ v : ℕ, 0 < v → v < n → I (-3 - (v : ℤ)) = (start G v : ℤ)
  deg : ∀ v : Fin n, I (-1 - (start G v.val : ℤ)) = (od G v : ℤ)
  nbr : ∀ (v : Fin n) (j : ℕ) (u : Fin n), (nb G v)[j]? = some u →
    I (-2 - (start G v.val : ℤ) - (j : ℤ)) = (u.val : ℤ)
  ideg : ∀ v : Fin n, I (-2 - (start G v.val : ℤ) - (od G v : ℤ)) = (idg G v : ℤ)

lemma Input.congr {G : IncApproxVC.Oblivious.Digraph (Fin n)} {I I' : ℤ → ℤ} (h : ∀ a : ℤ, a ≤ -4 → I' a = I a)
    (hI : Input G I) : Input G I' := by
  have hs : ∀ v : Fin n, 2 + n ≤ start G v.val := fun v => by simp [start]
  constructor
  · intro v v0 vn
    rw [h _ (by first | decide | omega)]
    exact hI.strt v v0 vn
  · intro v
    have := hs v
    have := v.isLt
    rw [h _ (by first | decide | omega)]
    exact hI.deg v
  · intro v j u hj
    have := hs v
    have := v.isLt
    rw [h _ (by first | decide | omega)]
    exact hI.nbr v j u hj
  · intro v
    have := hs v
    have := v.isLt
    rw [h _ (by first | decide | omega)]
    exact hI.ideg v

lemma input_of_words (G : IncApproxVC.Oblivious.Digraph (Fin n)) (I : ℤ → ℤ)
    (h : ∀ (i : ℕ) (x : ℤ), (words G)[i]? = some x → I (-1 - (i : ℤ)) = x) : Input G I := by
  constructor
  · intro v _ vn
    have := h _ _ (words_start G v vn)
    rwa [show (-1 - ((2 + v : ℕ) : ℤ)) = -3 - (v : ℤ) by push_cast; ring] at this
  · intro v
    have hl := block_length G v
    have e := words_block G v 0 (by first | decide | omega)
    rw [add_zero] at e
    exact h _ _ (e.trans (by simp [vertexBlock, outList_length]))
  · intro v j u hj
    have hl := block_length G v
    have hj' : j < od G v := by
      rw [← nb_length]; exact (List.getElem?_eq_some_iff.1 hj).1
    have e := words_block G v (1 + j) (by first | decide | omega)
    have e2 : (vertexBlock G v)[1 + j]? = some (u.val : ℤ) := by
      rw [add_comm]
      unfold vertexBlock
      rw [List.getElem?_append_left (by simp [outList_length]; omega), List.getElem?_cons_succ,
        outList_eq, List.getElem?_map, hj]
      rfl
    have := h _ _ (e.trans e2)
    rwa [show (-1 - ((start G v.val + (1 + j) : ℕ) : ℤ)) = -2 - (start G v.val : ℤ) - (j : ℤ) by
      push_cast; ring] at this
  · intro v
    have hl := block_length G v
    have e := words_block G v (1 + od G v) (by first | decide | omega)
    have e2 : (vertexBlock G v)[1 + od G v]? = some (idg G v : ℤ) := by
      unfold vertexBlock
      simp [outList_length, inList_length]
      simp [outList_length, inList_length, add_comm 1]
    have := h _ _ (e.trans e2)
    rwa [show (-1 - ((start G v.val + (1 + od G v) : ℕ) : ℤ)) =
        -2 - (start G v.val : ℤ) - (od G v : ℤ) by push_cast; ring] at this

lemma sum_od (G : IncApproxVC.Oblivious.Digraph (Fin n)) : ∑ v : Fin n, od G v = G.edges.card := by
  unfold od
  exact (Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => Finset.mem_univ _)).symm

lemma sum_idg (G : IncApproxVC.Oblivious.Digraph (Fin n)) : ∑ v : Fin n, idg G v = G.edges.card := by
  unfold idg
  exact (Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (fun _ _ => Finset.mem_univ _)).symm

/-- The last block ends the input: this recovers `m` from three words. -/
lemma last_block (G : IncApproxVC.Oblivious.Digraph (Fin n)) (hn : 0 < n) :
    start G (n - 1) + od G ⟨n - 1, by omega⟩ + idg G ⟨n - 1, by omega⟩ =
      3 * n + 2 * G.edges.card := by
  have hlen : (blocks G).length = n := by simp [blocks]
  have htot : ((blocks G).map List.length).sum = 2 * n + 2 * G.edges.card := by
    have : (blocks G).map List.length = (List.finRange n).map
        (fun v => 2 + od G v + idg G v) := by
      simp [blocks, List.map_map, Function.comp_def, block_length]
    rw [this, ← Fin.sum_univ_def]
    simp only [Finset.sum_add_distrib, sum_od, sum_idg, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    omega
  have hsplit : ((blocks G).map List.length).sum =
      (((blocks G).take (n - 1)).map List.length).sum +
        (vertexBlock G ⟨n - 1, by omega⟩).length := by
    have h1 : (blocks G).take n = blocks G := List.take_of_length_le (by first | decide | omega)
    have h2 : (blocks G)[n - 1]? = some (vertexBlock G ⟨n - 1, by omega⟩) := by
      simp [blocks, show n - 1 < n by omega]
    have h3 : (blocks G).take n = (blocks G).take (n - 1) ++
        [vertexBlock G ⟨n - 1, by omega⟩] := by
      have : (blocks G).take (n - 1 + 1) = (blocks G).take (n - 1) ++
          [vertexBlock G ⟨n - 1, by omega⟩] := by
        rw [List.take_add_one, h2]; rfl
      rwa [Nat.sub_add_cancel (show 1 ≤ n by omega)] at this
    conv_lhs => rw [← h1, h3]
    simp
  rw [block_length] at hsplit
  unfold start
  omega

/-! ### Appending to the queue -/

lemma Queue.snoc {I : ℤ → ℤ} {Q : List (ℕ × ℕ)} (h : Queue I Q) (u v : ℕ) :
    Queue (Function.update (Function.update I (16 * ((Q.length : ℤ) + 1) + 1) (u : ℤ))
      (16 * ((Q.length : ℤ) + 1) + 2) (v : ℤ)) (Q ++ [(u, v)]) := by
  intro k e hk
  rcases lt_trichotomy k Q.length with h' | h' | h'
  · rw [List.getElem?_append_left h'] at hk
    rw [Function.update_of_ne (by first | decide | omega), Function.update_of_ne (by first | decide | omega),
      Function.update_of_ne (by first | decide | omega), Function.update_of_ne (by first | decide | omega)]
    exact h k e hk
  · subst h'
    simp at hk
    subst hk
    constructor
    · rw [Function.update_of_ne (by first | decide | omega), Function.update_self]
    · rw [Function.update_self]
  · rw [List.getElem?_eq_none (by simp; omega)] at hk
    exact absurd hk (by simp)

/-- Only the queue cells (tags `1`, `2`) have changed. -/
def QOnly (I I' : ℤ → ℤ) : Prop := ∀ a : ℤ, a < 0 ∨ (a % 16 ≠ 1 ∧ a % 16 ≠ 2) → I' a = I a

variable {r : ℕ → ℝ} {R : ℤ → ℝ}

/-- The inner loop: append the out-edges of `v`. -/
lemma loadNb (v : ℕ) (G : IncApproxVC.Oblivious.Digraph (Fin n)) (l : List (Fin n)) :
    ∀ (p : ℕ → ℤ) (I : ℤ → ℤ) (Q : List (ℕ × ℕ)) (w : ℕ) (a : ℤ),
    p 0 = 0 → p 3 = (v : ℤ) → p 10 = (Q.length : ℤ) → p 11 = a → p 12 = (l.length : ℤ) → a < 0 →
    (∀ (j : ℕ) (u : Fin n), l[j]? = some u → I (a - (j : ℤ)) = (u.val : ℤ)) → Queue I Q →
    ∃ p' I' w', Steps (mk 107 r p I R w) (mk 127 r p' I' R w') ∧
      (p' 0 = p 0 ∧ p' 1 = p 1 ∧ p' 2 = p 2 ∧ p' 3 = p 3) ∧
      p' 10 = ((Q ++ l.map (fun u => (v, u.val))).length : ℤ) ∧
      Queue I' (Q ++ l.map (fun u => (v, u.val))) ∧ QOnly I I' ∧ w' = w + 20 * l.length + 1 := by
  induction l with
  | nil =>
    intro p I Q w a p0 _ p10 _ p12 _ _ hq
    have s := go_jle_yes (pc := 107) (r := r) (p := p) (I := I) (R := R) (w := w) (q := 12)
      (q' := 0) (tg := 127) (by rfl) (by rw [p12, p0]; simp) (Steps.refl _)
    exact ⟨p, I, w + 1, s, ⟨rfl, rfl, rfl, rfl⟩, by simpa using p10, by simpa using hq,
      fun _ _ => rfl, by simp⟩
  | cons u l ih =>
    intro p I Q w a p0 p3 p10 p11 p12 ha hin hq
    have s0 := go_jle_no (pc := 107) (r := r) (p := p) (I := I) (R := R) (w := w) (q := 12)
      (q' := 0) (tg := 127) (by rfl) (by rw [p12, p0]; simp) (Steps.refl _)
    have s1 := go_ld (pc := 108) (r := r) (p := p) (I := I) (R := R) (w := w + 1) (d := 4) (a := 11)
      (by rfl) (Steps.refl _)
    have hu : I (p 11) = (u.val : ℤ) := by
      rw [p11]; simpa using hin 0 u rfl
    rw [hu] at s1
    set q1 := Function.update p 4 (u.val : ℤ) with hq1
    have s2 := go_inc (pc := 109) (r := r) (p := q1) (I := I) (R := R) (w := w + 1 + 1) (q := 10)
      (by rfl) (Steps.refl _)
    have q110 : q1 10 = (Q.length : ℤ) := by rw [hq1, Function.update_of_ne (by first | decide | omega), p10]
    rw [q110] at s2
    set q2 := Function.update q1 10 ((Q.length : ℤ) + 1) with hq2
    obtain ⟨q3, pr3, s3⟩ := storeA_spec (pc := 110) (r := r) (p := q2) (I := I) (R := R)
      (w := w + 1 + 1 + 1) (idx := 10) (tag := 1) (s := 3) (CodeAt.of_drop (by rfl)) (by first | decide | omega)
      (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
    have q210 : q2 10 = (Q.length : ℤ) + 1 := by simp [hq2]
    have q23 : q2 3 = (v : ℤ) := by
      rw [hq2, Function.update_of_ne (by first | decide | omega), hq1, Function.update_of_ne (by first | decide | omega), p3]
    rw [q210, q23] at s3
    set I1 := Function.update I (16 * ((Q.length : ℤ) + 1) + ((1 : ℕ) : ℤ)) (v : ℤ) with hI1
    obtain ⟨q4, pr4, s4⟩ := storeA_spec (pc := 117) (r := r) (p := q3) (I := I1) (R := R)
      (w := w + 1 + 1 + 1 + 7) (idx := 10) (tag := 2) (s := 4) (CodeAt.of_drop (by rfl)) (by first | decide | omega)
      (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
    have q310 : q3 10 = (Q.length : ℤ) + 1 := by rw [pr3 10 (by first | decide | omega), q210]
    have q34 : q3 4 = (u.val : ℤ) := by
      rw [pr3 4 (by first | decide | omega), hq2, Function.update_of_ne (by first | decide | omega), hq1, Function.update_self]
    rw [q310, q34] at s4
    set I2 := Function.update I1 (16 * ((Q.length : ℤ) + 1) + ((2 : ℕ) : ℤ)) (u.val : ℤ) with hI2
    have s5 := go_dec (pc := 124) (r := r) (p := q4) (I := I2) (R := R) (w := w + 1 + 1 + 1 + 7 + 7)
      (q := 11) (by rfl) (Steps.refl _)
    set q5 := Function.update q4 11 (q4 11 - 1) with hq5
    have s6 := go_dec (pc := 125) (r := r) (p := q5) (I := I2) (R := R)
      (w := w + 1 + 1 + 1 + 7 + 7 + 1) (q := 12) (by rfl) (Steps.refl _)
    set q6 := Function.update q5 12 (q5 12 - 1) with hq6
    have s7 := go_jle_yes (pc := 126) (r := r) (p := q6) (I := I2) (R := R)
      (w := w + 1 + 1 + 1 + 7 + 7 + 1 + 1) (q := 0) (q' := 0) (tg := 107) (by rfl) le_rfl
      (Steps.refl _)
    have s := ((((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6).trans s7
    have base : ∀ j, j < 14 → j ≠ 4 → j ≠ 10 → j ≠ 11 → j ≠ 12 → q6 j = p j := by
      intro j hj j4 j10 j11 j12
      rw [hq6, Function.update_of_ne j12, hq5, Function.update_of_ne j11, pr4 j hj, pr3 j hj, hq2,
        Function.update_of_ne j10, hq1, Function.update_of_ne j4]
    have q610 : q6 10 = (Q.length : ℤ) + 1 := by
      rw [hq6, Function.update_of_ne (by first | decide | omega), hq5, Function.update_of_ne (by first | decide | omega),
        pr4 10 (by first | decide | omega), q310]
    have q411 : q4 11 = a := by
      rw [pr4 11 (by first | decide | omega), pr3 11 (by first | decide | omega), hq2, Function.update_of_ne (by first | decide | omega), hq1,
        Function.update_of_ne (by first | decide | omega), p11]
    have q611 : q6 11 = a - 1 := by
      rw [hq6, Function.update_of_ne (by first | decide | omega), hq5, Function.update_self, q411]
    have q612 : q6 12 = (l.length : ℤ) := by
      rw [hq6, Function.update_self, hq5, Function.update_of_ne (by first | decide | omega), pr4 12 (by first | decide | omega),
        pr3 12 (by first | decide | omega), hq2, Function.update_of_ne (by first | decide | omega), hq1,
        Function.update_of_ne (by first | decide | omega), p12]
      simp
    have qonly : QOnly I I2 := by
      intro b hb
      rw [hI2, Function.update_of_ne (by first | decide | omega), hI1,
        Function.update_of_ne (by first | decide | omega)]
    have hq' : Queue I2 (Q ++ [(v, u.val)]) := hq.snoc v u.val
    obtain ⟨p', I', w', sI, kp, h10, hq'', qo, hw⟩ :=
      ih q6 I2 (Q ++ [(v, u.val)]) (w + 1 + 1 + 1 + 7 + 7 + 1 + 1 + 1) (a - 1)
        (by rw [base 0 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), p0])
        (by rw [base 3 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), p3])
        (by rw [q610]; simp) q611 q612 (by first | decide | omega)
        (fun j x hj => by
          rw [qonly _ (Or.inl (by first | decide | omega))]
          have := hin (j + 1) x (by simpa using hj)
          rwa [show a - ((j + 1 : ℕ) : ℤ) = a - 1 - (j : ℤ) by push_cast; ring] at this) hq'
    have e : Q ++ [(v, u.val)] ++ l.map (fun u => (v, u.val)) =
        Q ++ (u :: l).map (fun u => (v, u.val)) := by simp
    rw [e] at h10 hq''
    refine ⟨p', I', w', s.trans sI, ?_, h10, hq'', ?_, ?_⟩
    · refine ⟨?_, ?_, ?_, ?_⟩
      · rw [kp.1, base 0 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)]
      · rw [kp.2.1, base 1 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)]
      · rw [kp.2.2.1, base 2 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)]
      · rw [kp.2.2.2, base 3 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)]
    · intro b hb
      rw [qo b hb, qonly b hb]
    · simp only [List.length_cons]; omega

/-- The out-edges of vertex number `v`. -/
def outE (G : IncApproxVC.Oblivious.Digraph (Fin n)) (v : ℕ) : List (ℕ × ℕ) :=
  if h : v < n then (nb G ⟨v, h⟩).map (fun u => (v, u.val)) else []

/-- The edges of `G` in the order they are loaded, from vertex `v` on. -/
def loaded (G : IncApproxVC.Oblivious.Digraph (Fin n)) (v d : ℕ) : List (ℕ × ℕ) := (List.range' v d).flatMap (outE G)

lemma loaded_succ (G : IncApproxVC.Oblivious.Digraph (Fin n)) (v d : ℕ) :
    loaded G v (d + 1) = outE G v ++ loaded G (v + 1) d := by
  simp [loaded, List.range'_succ]

set_option maxHeartbeats 1000000 in
/-- The outer loop over the vertices. -/
lemma loadV (G : IncApproxVC.Oblivious.Digraph (Fin n)) :
    ∀ (d v : ℕ) (p : ℕ → ℤ) (I : ℤ → ℤ) (Q : List (ℕ × ℕ)) (w : ℕ), v + d = n →
    p 0 = 0 → p 1 = 1 → p 2 = (n : ℤ) → p 3 = (v : ℤ) → p 10 = (Q.length : ℤ) →
    Input G I → I 16 = (start G 0 : ℤ) → Queue I Q →
    ∃ p' I' w', Steps (mk 93 r p I R w) (mk 129 r p' I' R w') ∧
      p' 0 = 0 ∧ p' 1 = 1 ∧ p' 2 = (n : ℤ) ∧ p' 10 = ((Q ++ loaded G v d).length : ℤ) ∧
      Queue I' (Q ++ loaded G v d) ∧ QOnly I I' ∧
      w' ≤ w + 20 * d + 20 * (loaded G v d).length + 1 := by
  intro d
  induction d with
  | zero =>
    intro v p I Q w hv p0 p1 p2 p3 p10 _ _ hq
    have s := go_jle_yes (pc := 93) (r := r) (p := p) (I := I) (R := R) (w := w) (q := 2)
      (q' := 3) (tg := 129) (by rfl) (by rw [p2, p3]; omega) (Steps.refl _)
    exact ⟨p, I, w + 1, s, p0, p1, p2, by simpa [loaded] using p10, by simpa [loaded] using hq,
      fun _ _ => rfl, by omega⟩
  | succ d ih =>
    intro v p I Q w hv p0 p1 p2 p3 p10 hin h16 hq
    have hvn : v < n := by omega
    have s0 := go_jle_no (pc := 93) (r := r) (p := p) (I := I) (R := R) (w := w) (q := 2)
      (q' := 3) (tg := 129) (by rfl) (by rw [p2, p3]; omega) (Steps.refl _)
    -- fetch the start of the block of `v`
    have fetch : ∃ q w1, Steps (mk 93 r p I R w) (mk 102 r q I R w1) ∧ w1 ≤ w + 8 ∧
        q 5 = (start G v : ℤ) ∧ (∀ j, j < 14 → j ≠ 5 → j ≠ 7 → j ≠ 8 → q j = p j) := by
      by_cases h0 : v = 0
      · have s1 := go_jle_yes (pc := 94) (r := r) (p := p) (I := I) (R := R) (w := w + 1) (q := 3)
          (q' := 0) (tg := 100) (by rfl) (by rw [p3, p0, h0]; simp) (Steps.refl _)
        obtain ⟨q, h5, pr, s2⟩ := loadS_spec (pc := 100) (r := r) (p := p) (I := I) (R := R)
          (w := w + 1 + 1) (d := 5) (j := 1) (CodeAt.of_drop (by rfl))
        refine ⟨q, _, (s0.trans s1).trans s2, by omega, ?_, fun j hj j5 _ _ => pr j hj j5⟩
        rw [h5, h0]; exact h16
      · have s1 := go_jle_no (pc := 94) (r := r) (p := p) (I := I) (R := R) (w := w + 1) (q := 3)
          (q' := 0) (tg := 100) (by rfl) (by rw [p3, p0]; omega) (Steps.refl _)
        have s2 := go_sub (pc := 95) (r := r) (p := p) (I := I) (R := R) (w := w + 1 + 1) (d := 7)
          (a := 0) (b := 3) (by rfl) (Steps.refl _)
        rw [p0, p3] at s2
        set a1 := Function.update p 7 (0 - (v : ℤ)) with ha1
        have s3 := go_pset (pc := 96) (r := r) (p := a1) (I := I) (R := R) (w := w + 1 + 1 + 1)
          (q := 8) (c := 3) (by rfl) (Steps.refl _)
        set a2 := Function.update a1 8 (3 : ℤ) with ha2
        have s4 := go_sub (pc := 97) (r := r) (p := a2) (I := I) (R := R) (w := w + 1 + 1 + 1 + 1)
          (d := 7) (a := 7) (b := 8) (by rfl) (Steps.refl _)
        have a27 : a2 7 = 0 - (v : ℤ) := by
          rw [ha2, Function.update_of_ne (by first | decide | omega), ha1, Function.update_self]
        have a28 : a2 8 = 3 := by simp [ha2]
        rw [a27, a28] at s4
        set a3 := Function.update a2 7 (0 - (v : ℤ) - 3) with ha3
        have s5 := go_ld (pc := 98) (r := r) (p := a3) (I := I) (R := R)
          (w := w + 1 + 1 + 1 + 1 + 1) (d := 5) (a := 7) (by rfl) (Steps.refl _)
        have a37 : I (a3 7) = (start G v : ℤ) := by
          rw [ha3, Function.update_self, show (0 - (v : ℤ) - 3) = -3 - (v : ℤ) by ring]
          exact hin.strt v (by first | decide | omega) hvn
        rw [a37] at s5
        set a4 := Function.update a3 5 (start G v : ℤ) with ha4
        have s6 := go_jle_yes (pc := 99) (r := r) (p := a4) (I := I) (R := R)
          (w := w + 1 + 1 + 1 + 1 + 1 + 1) (q := 0) (q' := 0) (tg := 102) (by rfl) le_rfl
          (Steps.refl _)
        refine ⟨a4, _, (((((s0.trans s1).trans s2).trans s3).trans s4).trans s5).trans s6,
          by omega, by simp [ha4], fun j hj j5 j7 j8 => ?_⟩
        rw [ha4, Function.update_of_ne j5, ha3, Function.update_of_ne j7, ha2,
          Function.update_of_ne j8, ha1, Function.update_of_ne j7]
    obtain ⟨q, w1, sf, hw1, q5, prq⟩ := fetch
    set V : Fin n := ⟨v, hvn⟩ with hV
    set s_ : ℤ := (start G v : ℤ) with hs_
    have q0 : q 0 = 0 := by rw [prq 0 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), p0]
    have q1' : q 1 = 1 := by rw [prq 1 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), p1]
    have t1 := go_sub (pc := 102) (r := r) (p := q) (I := I) (R := R) (w := w1) (d := 7) (a := 0)
      (b := 5) (by rfl) (Steps.refl _)
    rw [q0, q5] at t1
    set b1 := Function.update q 7 (0 - s_) with hb1
    have t2 := go_sub (pc := 103) (r := r) (p := b1) (I := I) (R := R) (w := w1 + 1) (d := 7)
      (a := 7) (b := 1) (by rfl) (Steps.refl _)
    have b17 : b1 7 = 0 - s_ := by simp [hb1]
    have b11 : b1 1 = 1 := by rw [hb1, Function.update_of_ne (by first | decide | omega), q1']
    rw [b17, b11] at t2
    set b2 := Function.update b1 7 (0 - s_ - 1) with hb2
    have t3 := go_ld (pc := 104) (r := r) (p := b2) (I := I) (R := R) (w := w1 + 1 + 1) (d := 6)
      (a := 7) (by rfl) (Steps.refl _)
    have b27 : b2 7 = 0 - s_ - 1 := by simp [hb2]
    have hdeg : I (b2 7) = (od G V : ℤ) := by
      rw [b27, show 0 - s_ - 1 = -1 - s_ by ring]
      exact hin.deg V
    rw [hdeg] at t3
    set b3 := Function.update b2 6 (od G V : ℤ) with hb3
    have t4 := go_sub (pc := 105) (r := r) (p := b3) (I := I) (R := R) (w := w1 + 1 + 1 + 1)
      (d := 11) (a := 7) (b := 1) (by rfl) (Steps.refl _)
    have b37 : b3 7 = 0 - s_ - 1 := by rw [hb3, Function.update_of_ne (by first | decide | omega), b27]
    have b31 : b3 1 = 1 := by
      rw [hb3, Function.update_of_ne (by first | decide | omega), hb2, Function.update_of_ne (by first | decide | omega), b11]
    rw [b37, b31] at t4
    set b4 := Function.update b3 11 (0 - s_ - 1 - 1) with hb4
    have t5 := go_pcopy (pc := 106) (r := r) (p := b4) (I := I) (R := R) (w := w1 + 1 + 1 + 1 + 1)
      (q := 12) (q' := 6) (by rfl) (Steps.refl _)
    have b46 : b4 6 = (od G V : ℤ) := by
      rw [hb4, Function.update_of_ne (by first | decide | omega), hb3, Function.update_self]
    rw [b46] at t5
    set b5 := Function.update b4 12 (od G V : ℤ) with hb5
    have t := (((((sf.trans t1).trans t2).trans t3).trans t4).trans t5)
    have base : ∀ j, j < 14 → j ≠ 5 → j ≠ 6 → j ≠ 7 → j ≠ 8 → j ≠ 11 → j ≠ 12 → b5 j = p j := by
      intro j hj j5 j6 j7 j8 j11 j12
      rw [hb5, Function.update_of_ne j12, hb4, Function.update_of_ne j11, hb3,
        Function.update_of_ne j6, hb2, Function.update_of_ne j7, hb1, Function.update_of_ne j7,
        prq j hj j5 j7 j8]
    obtain ⟨c1, I1, w2, t6, kp, h10, hq1, qo1, hw2⟩ :=
      loadNb (r := r) (R := R) v G (nb G V) b5 I Q (w1 + 1 + 1 + 1 + 1 + 1) (-2 - s_)
        (by rw [base 0 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
              (by first | decide | omega), p0])
        (by rw [base 3 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
              (by first | decide | omega), p3])
        (by rw [base 10 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
              (by first | decide | omega), p10])
        (by
          rw [hb5, Function.update_of_ne (by first | decide | omega), hb4, Function.update_self]; ring)
        (by rw [hb5, Function.update_self, nb_length])
        (by first | decide | omega) (fun j u hj => hin.nbr V j u hj) hq
    have houtE : outE G v = (nb G V).map (fun u => (v, u.val)) := by
      unfold outE; rw [dif_pos hvn]
    rw [← houtE] at h10 hq1
    have t7 := go_inc (pc := 127) (r := r) (p := c1) (I := I1) (R := R) (w := w2) (q := 3)
      (by rfl) (Steps.refl _)
    have c13 : c1 3 = (v : ℤ) := by
      rw [kp.2.2.2, base 3 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
        (by first | decide | omega), p3]
    rw [c13] at t7
    set c2 := Function.update c1 3 ((v : ℤ) + 1) with hc2
    have t8 := go_jle_yes (pc := 128) (r := r) (p := c2) (I := I1) (R := R) (w := w2 + 1) (q := 0)
      (q' := 0) (tg := 93) (by rfl) le_rfl (Steps.refl _)
    have e : Q ++ outE G v ++ loaded G (v + 1) d = Q ++ loaded G v (d + 1) := by
      rw [loaded_succ, List.append_assoc]
    obtain ⟨p', I', w', sI, r0, r1, r2, r10, rq, qo2, rw'⟩ :=
      ih (v + 1) c2 I1 (Q ++ outE G v) (w2 + 1 + 1) (by first | decide | omega)
        (by rw [hc2, Function.update_of_ne (by first | decide | omega), kp.1,
              base 0 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
                (by first | decide | omega), p0])
        (by rw [hc2, Function.update_of_ne (by first | decide | omega), kp.2.1,
              base 1 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
                (by first | decide | omega), p1])
        (by rw [hc2, Function.update_of_ne (by first | decide | omega), kp.2.2.1,
              base 2 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
                (by first | decide | omega), p2])
        (by rw [hc2, Function.update_self]; push_cast; rfl)
        (by rw [hc2, Function.update_of_ne (by first | decide | omega), h10])
        (hin.congr (fun a ha => qo1 a (Or.inl (by first | decide | omega))))
        (by rw [qo1 16 (Or.inr (by first | decide | omega))]; exact h16) hq1
    rw [e] at r10 rq
    refine ⟨p', I', w', ((t.trans t6).trans t7).trans (t8.trans sI), r0, r1, r2, r10, rq,
      fun a ha => (qo2 a ha).trans (qo1 a ha), ?_⟩
    have hl : (loaded G v (d + 1)).length = od G V + (loaded G (v + 1) d).length := by
      rw [loaded_succ, List.length_append, houtE, List.length_map, nb_length]
    rw [nb_length] at hw2
    omega

lemma mem_loaded (G : IncApproxVC.Oblivious.Digraph (Fin n)) (a b : ℕ) :
    (a, b) ∈ loaded G 0 n ↔ (a, b) ∈ G.edges.image pairN := by
  unfold loaded
  rw [← List.range_eq_range', List.mem_flatMap]
  constructor
  · rintro ⟨v, hv, h⟩
    rw [List.mem_range] at hv
    unfold outE at h
    rw [dif_pos hv, List.mem_map] at h
    obtain ⟨u, hu, e⟩ := h
    unfold nb at hu
    rw [Finset.mem_sort, Finset.mem_image] at hu
    obtain ⟨f, hf, rfl⟩ := hu
    rw [Finset.mem_filter] at hf
    rw [Finset.mem_image]
    refine ⟨f, hf.1, ?_⟩
    rw [← e]
    simp [pairN, hf.2]
  · intro h
    rw [Finset.mem_image] at h
    obtain ⟨f, hf, e⟩ := h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
    refine ⟨f.1.val, List.mem_range.2 f.1.isLt, ?_⟩
    unfold outE
    rw [dif_pos f.1.isLt, List.mem_map]
    refine ⟨f.2, ?_, rfl⟩
    unfold nb
    rw [Finset.mem_sort, Finset.mem_image]
    exact ⟨f, Finset.mem_filter.2 ⟨hf, rfl⟩, rfl⟩

lemma loaded_length (G : IncApproxVC.Oblivious.Digraph (Fin n)) : (loaded G 0 n).length = G.edges.card := by
  unfold loaded
  rw [← List.range_eq_range', List.length_flatMap, ← sum_od G, Fin.sum_univ_def]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp at h1
    simp [outE, h1, nb_length]

end IncApproxVC.Dev.C73
end

section
/-! The per-operation invariant and Claim 7.3. -/

namespace IncApproxVC.Dev.C73

open PNormReg IncApproxVC.Oblivious

variable {n : ℕ}

/-- What holds of the memory while the graph has not been loaded. -/
structure PhaseA (G : IncApproxVC.Oblivious.Digraph (Fin n)) (I : ℤ → ℤ) : Prop where
  L : I 48 = 0
  H : I 64 = 0
  zero : ∀ a : ℤ, 0 ≤ a → 3 ≤ a % 16 → a % 16 ≤ 9 → I a = 0
  input : Input G I
  s0 : I 16 = (start G 0 : ℤ)

/-- The common cells. -/
structure Com (n : ℕ) (I : ℤ → ℤ) (Q : List (ℕ × ℕ)) (D : ℤ) : Prop where
  N : I 0 = (n : ℤ)
  D : I 32 = D
  T : I 80 = (Q.length : ℤ)
  queue : Queue I Q
  bound : ∀ e ∈ Q, e.1 < n ∧ e.2 < n

def SC (n : ℕ) (P : List (ℕ × ℕ)) : Prop :=
  ∀ a < n, ∀ b < n, Relation.ReflTransGen (Edge P) a b

lemma side_full {P : List (ℕ × ℕ)} {F : Finset ℕ} (h0 : 0 ∈ F) (hF : F ⊆ Finset.range n)
    (cl : ∀ a b, Edge P a b → a ∈ F → b ∈ F)
    (sound : ∀ x ∈ F, Relation.ReflTransGen (Edge P) 0 x) :
    n ≤ F.card ↔ ∀ x < n, Relation.ReflTransGen (Edge P) 0 x := by
  constructor
  · intro h x hx
    have : F = Finset.range n := Finset.eq_of_subset_of_card_le hF (by simpa using h)
    exact sound x (by rw [this]; exact Finset.mem_range.2 hx)
  · intro h
    have key : ∀ x, Relation.ReflTransGen (Edge P) 0 x → x ∈ F := by
      intro x hx
      induction hx with
      | refl => exact h0
      | tail _ e ih => exact cl _ _ e ih
    have : Finset.range n ⊆ F := fun x hx => key x (h x (Finset.mem_range.1 hx))
    simpa using Finset.card_le_card this

lemma reach_rev {P : List (ℕ × ℕ)} {a b : ℕ} (h : Relation.ReflTransGen (Edge (rev P)) a b) :
    Relation.ReflTransGen (Edge P) b a := by
  induction h with
  | refl => exact .refl
  | tail _ e ih =>
    refine Relation.ReflTransGen.head ?_ ih
    unfold Edge rev at *
    rw [List.mem_map] at e
    obtain ⟨f, hf, e⟩ := e
    obtain ⟨h1, h2⟩ := Prod.mk.inj e
    change f.2 = _ at h1
    change f.1 = _ at h2
    rwa [← h1, ← h2]

lemma reach_rev' {P : List (ℕ × ℕ)} {a b : ℕ} (h : Relation.ReflTransGen (Edge P) a b) :
    Relation.ReflTransGen (Edge (rev P)) b a := by
  have e : rev (rev P) = P := by simp [rev, Function.comp_def]
  rw [← e] at h
  exact reach_rev h

lemma sc_iff {P : List (ℕ × ℕ)} (hn : 0 < n) :
    SC n P ↔ (∀ x < n, Relation.ReflTransGen (Edge P) 0 x) ∧
      (∀ x < n, Relation.ReflTransGen (Edge (rev P)) 0 x) := by
  constructor
  · intro h
    exact ⟨fun x hx => h 0 hn x hx, fun x hx => reach_rev' (h x hx 0 hn)⟩
  · rintro ⟨h1, h2⟩ a ha b hb
    exact (reach_rev (h2 a ha)).trans (h1 b hb)

/-- The answer is right: `1` for strongly connected, `0` otherwise. -/
def Out (x : ℝ) (S : Prop) : Prop := (x = 1 ∧ S) ∨ (x = 0 ∧ ¬ S)

variable {r : ℕ → ℝ} {R : ℤ → ℝ}

lemma ans0 (p : ℕ → ℤ) (I : ℤ → ℤ) (w : ℕ) :
    ∃ t : State, Steps (mk 404 r p I R w) t ∧ t.halted = true ∧ t.cursor = 0 ∧
      t.integerMemory = I ∧ t.core.mem (-1) = 0 ∧ t.work = w + 4 := by
  have s1 := go_pset (pc := 404) (r := r) (p := p) (I := I) (R := R) (w := w) (q := 7) (c := -1)
    (by rfl) (Steps.refl _)
  set p1 := Function.update p 7 (-1 : ℤ) with hp1
  have s2 := go_const (pc := 405) (r := r) (p := p1) (I := I) (R := R) (w := w + 1) (d := 0)
    (c := 0) (by rfl) (Steps.refl _)
  set r1 := Function.update r 0 (0 : ℝ) with hr1
  have s3 := go_store (pc := 406) (r := r1) (p := p1) (I := I) (R := R) (w := w + 1 + 1) (q := 7)
    (i := 0) (by rfl) (Steps.refl _)
  have e1 : p1 7 = -1 := by simp [hp1]
  have e2 : r1 0 = 0 := by simp [hr1]
  rw [e1, e2] at s3
  have s4 := go_halt (pc := 407) (r := r1) (p := p1) (I := I) (R := Function.update R (-1) 0)
    (w := w + 1 + 1 + 1) (by rfl)
  exact ⟨_, ((s1.trans s2).trans s3).trans s4, rfl, rfl, rfl, by simp [mk], rfl⟩

lemma ans1 (p : ℕ → ℤ) (I : ℤ → ℤ) (w : ℕ) :
    ∃ t : State, Steps (mk 400 r p I R w) t ∧ t.halted = true ∧ t.cursor = 0 ∧
      t.integerMemory = I ∧ t.core.mem (-1) = 1 ∧ t.work = w + 4 := by
  have s1 := go_const (pc := 400) (r := r) (p := p) (I := I) (R := R) (w := w) (d := 0)
    (c := 1) (by rfl) (Steps.refl _)
  set r1 := Function.update r 0 (1 : ℝ) with hr1
  have s2 := go_pset (pc := 401) (r := r1) (p := p) (I := I) (R := R) (w := w + 1) (q := 7)
    (c := -1) (by rfl) (Steps.refl _)
  set p1 := Function.update p 7 (-1 : ℤ) with hp1
  have s3 := go_store (pc := 402) (r := r1) (p := p1) (I := I) (R := R) (w := w + 1 + 1) (q := 7)
    (i := 0) (by rfl) (Steps.refl _)
  have e1 : p1 7 = -1 := by simp [hp1]
  have e2 : r1 0 = 1 := by simp [hr1]
  rw [e1, e2] at s3
  have s4 := go_halt (pc := 403) (r := r1) (p := p1) (I := I) (R := Function.update R (-1) 1)
    (w := w + 1 + 1 + 1) (by rfl)
  exact ⟨_, ((s1.trans s2).trans s3).trans s4, rfl, rfl, rfl, by simp [mk], rfl⟩

/-- The answer code. -/
lemma answerC (p : ℕ → ℤ) (I : ℤ → ℤ) (P : List (ℕ × ℕ)) (F G : Finset ℕ) (w : ℕ) (hn : 0 < n)
    (p2 : p 2 = (n : ℤ)) (B : Both n I P F G) :
    ∃ t : State, Steps (mk 392 r p I R w) t ∧ t.halted = true ∧ t.cursor = 0 ∧
      t.integerMemory = I ∧ Out (t.core.mem (-1)) (SC n P) ∧ t.work ≤ w + 12 := by
  obtain ⟨q1, h7, pr1, s1⟩ := loadS_spec (pc := 392) (r := r) (p := p) (I := I) (R := R) (w := w)
    (d := 7) (j := 6) (CodeAt.of_drop (by rfl))
  have q17 : q1 7 = (F.card : ℤ) := by rw [h7]; exact B.fwd.cnt
  obtain ⟨q2, h8, pr2, s2⟩ := loadS_spec (pc := 394) (r := r) (p := q1) (I := I) (R := R)
    (w := w + 2) (d := 8) (j := 7) (CodeAt.of_drop (by rfl))
  have q28 : q2 8 = (G.card : ℤ) := by rw [h8]; exact B.bwd.cnt
  have q27 : q2 7 = (F.card : ℤ) := by rw [pr2 7 (by first | decide | omega) (by first | decide | omega), q17]
  have q22 : q2 2 = (n : ℤ) := by
    rw [pr2 2 (by first | decide | omega) (by first | decide | omega), pr1 2 (by first | decide | omega) (by first | decide | omega), p2]
  have hF := side_full (n := n) B.f0 B.fwd.Fn B.fc B.fwd.sound
  have hG := side_full (n := n) B.g0 B.bwd.Fn B.gc B.bwd.sound
  have fin : (n ≤ F.card ∧ n ≤ G.card) ↔ SC n P := by rw [sc_iff hn, hF, hG]
  have s12 := s1.trans s2
  have no : ¬ (n ≤ F.card ∧ n ≤ G.card) → ∀ (q : ℕ → ℤ) (w' : ℕ),
      Steps (mk 392 r p I R w) (mk 404 r q I R w') → w' ≤ w + 8 →
      ∃ t : State, Steps (mk 392 r p I R w) t ∧ t.halted = true ∧ t.cursor = 0 ∧
        t.integerMemory = I ∧ Out (t.core.mem (-1)) (SC n P) ∧ t.work ≤ w + 12 := by
    intro h q w' s hw
    obtain ⟨t, st, h1, h2, h3, h4, h5⟩ := ans0 (r := r) (R := R) q I w'
    exact ⟨t, s.trans st, h1, h2, h3, Or.inr ⟨h4, fun c => h (fin.2 c)⟩, by omega⟩
  by_cases hf : n ≤ F.card
  swap
  · have s3 := go_jle_no (pc := 396) (r := r) (p := q2) (I := I) (R := R) (w := w + 2 + 2) (q := 2)
      (q' := 7) (tg := 398) (by rfl) (by rw [q22, q27]; omega) (Steps.refl _)
    have s4 := go_jle_yes (pc := 397) (r := r) (p := q2) (I := I) (R := R) (w := w + 2 + 2 + 1)
      (q := 0) (q' := 0) (tg := 404) (by rfl) le_rfl (Steps.refl _)
    exact no (fun h => hf h.1) _ _ ((s12.trans s3).trans s4) (by first | decide | omega)
  have s3 := go_jle_yes (pc := 396) (r := r) (p := q2) (I := I) (R := R) (w := w + 2 + 2) (q := 2)
    (q' := 7) (tg := 398) (by rfl) (by rw [q22, q27]; omega) (Steps.refl _)
  by_cases hg : n ≤ G.card
  swap
  · have s4 := go_jle_no (pc := 398) (r := r) (p := q2) (I := I) (R := R) (w := w + 2 + 2 + 1)
      (q := 2) (q' := 8) (tg := 400) (by rfl) (by rw [q22, q28]; omega) (Steps.refl _)
    have s5 := go_jle_yes (pc := 399) (r := r) (p := q2) (I := I) (R := R)
      (w := w + 2 + 2 + 1 + 1) (q := 0) (q' := 0) (tg := 404) (by rfl) le_rfl (Steps.refl _)
    exact no (fun h => hg h.2) _ _ (((s12.trans s3).trans s4).trans s5) (by first | decide | omega)
  have s4 := go_jle_yes (pc := 398) (r := r) (p := q2) (I := I) (R := R) (w := w + 2 + 2 + 1)
    (q := 2) (q' := 8) (tg := 400) (by rfl) (by rw [q22, q28]; omega) (Steps.refl _)
  obtain ⟨t, st, h1, h2, h3, h4, h5⟩ := ans1 (r := r) (R := R) q2 I (w + 2 + 2 + 1 + 1)
  exact ⟨t, ((s12.trans s3).trans s4).trans st, h1, h2, h3, Or.inl ⟨h4, fin.1 ⟨hf, hg⟩⟩, by omega⟩

/-- From `PROC`: process the pending edges and answer. -/
lemma proc (p : ℕ → ℤ) (I : ℤ → ℤ) (Q : List (ℕ × ℕ)) (D : ℤ) (F G : Finset ℕ) (h w : ℕ)
    (hn : 0 < n) (p0 : p 0 = 0) (p1 : p 1 = 1) (C : Com n I Q D) (L : I 48 = 1)
    (H : I 64 = (h : ℤ)) (hh : h ≤ Q.length) (B : Both n I (Q.take h) F G) :
    ∃ (t : State) (F' G' : Finset ℕ), Steps (mk 131 r p I R w) t ∧ t.halted = true ∧
      t.cursor = 0 ∧ Com n t.integerMemory Q D ∧ t.integerMemory 48 = 1 ∧
      t.integerMemory 64 = (Q.length : ℤ) ∧ Both n t.integerMemory Q F' G' ∧
      Out (t.core.mem (-1)) (SC n Q) ∧
      t.work + Phi Q n F' + Phi (rev Q) n G' ≤
        w + Phi (Q.take h) n F + Phi (rev (Q.take h)) n G + 250 * (Q.length - h) + 20 := by
  obtain ⟨q1, h2, pr1, s1⟩ := loadS_spec (pc := 131) (r := r) (p := p) (I := I) (R := R) (w := w)
    (d := 2) (j := 0) (CodeAt.of_drop (by rfl))
  obtain ⟨q2, h9, pr2, s2⟩ := loadS_spec (pc := 133) (r := r) (p := q1) (I := I) (R := R)
    (w := w + 2) (d := 9) (j := 4) (CodeAt.of_drop (by rfl))
  obtain ⟨q3, h10, pr3, s3⟩ := loadS_spec (pc := 135) (r := r) (p := q2) (I := I) (R := R)
    (w := w + 2 + 2) (d := 10) (j := 5) (CodeAt.of_drop (by rfl))
  have a2 : q3 2 = (n : ℤ) := by
    rw [pr3 2 (by first | decide | omega) (by first | decide | omega), pr2 2 (by first | decide | omega) (by first | decide | omega), h2]; exact C.N
  have a9 : q3 9 = (h : ℤ) := by rw [pr3 9 (by first | decide | omega) (by first | decide | omega), h9]; exact H
  have a10 : q3 10 = (Q.length : ℤ) := by rw [h10]; exact C.T
  have a0 : q3 0 = 0 := by
    rw [pr3 0 (by first | decide | omega) (by first | decide | omega), pr2 0 (by first | decide | omega) (by first | decide | omega), pr1 0 (by first | decide | omega) (by first | decide | omega), p0]
  have a1 : q3 1 = 1 := by
    rw [pr3 1 (by first | decide | omega) (by first | decide | omega), pr2 1 (by first | decide | omega) (by first | decide | omega), pr1 1 (by first | decide | omega) (by first | decide | omega), p1]
  obtain ⟨p', I', F', G', w', s4, _, _, r2, B', safe, hH, bd⟩ :=
    loop (r := r) (R := R) Q C.bound (Q.length - h) q3 I F G h (w + 2 + 2 + 2) (by first | decide | omega) a0 a1 a2
      a9 a10 C.queue B H
  obtain ⟨t, st, h1, h2', h3, h4, h5⟩ := answerC (r := r) (R := R) p' I' Q F' G' w' hn r2 B'
  refine ⟨t, F', G', (((s1.trans s2).trans s3).trans s4).trans st, h1, h2', ?_, ?_, ?_, ?_, h4,
    by omega⟩
  · rw [h3]
    refine
      { N := ?_, D := ?_, T := ?_, queue := ?_, bound := C.bound }
    · rw [safe 0 (by unfold Safe; omega)]; exact C.N
    · rw [safe 32 (by unfold Safe; omega)]; exact C.D
    · rw [safe 80 (by unfold Safe; omega)]; exact C.T
    · intro k e hk
      rw [safe _ (by unfold Safe; omega), safe _ (by unfold Safe; omega)]
      exact C.queue k e hk
  · rw [h3, safe 48 (by unfold Safe; omega)]; exact L
  · rw [h3]; exact hH
  · rw [h3]; exact B'

end IncApproxVC.Dev.C73

namespace IncApproxVC.Dev.C73

open PNormReg IncApproxVC.Oblivious

variable {n : ℕ} {r : ℕ → ℝ} {R : ℤ → ℝ}

/-- Invariant when the graph is loaded. -/
structure LoadedSt (n : ℕ) (t : State) (Q : List (ℕ × ℕ)) (D : ℤ) (F G : Finset ℕ) : Prop where
  com : Com n t.integerMemory Q D
  L : t.integerMemory 48 = 1
  H : t.integerMemory 64 = (Q.length : ℤ)
  both : Both n t.integerMemory Q F G

lemma checkB (p : ℕ → ℤ) (I : ℤ → ℤ) (Q : List (ℕ × ℕ)) (D : ℤ) (F G : Finset ℕ) (h w : ℕ)
    (hn : 0 < n) (p0 : p 0 = 0) (p1 : p 1 = 1) (C : Com n I Q D) (L : I 48 = 1)
    (H : I 64 = (h : ℤ)) (hh : h ≤ Q.length) (B : Both n I (Q.take h) F G) :
    ∃ (t : State) (F' G' : Finset ℕ), Steps (mk 61 r p I R w) t ∧ t.halted = true ∧
      t.cursor = 0 ∧ LoadedSt n t Q D F' G' ∧ Out (t.core.mem (-1)) (SC n Q) ∧
      t.work + Phi Q n F' + Phi (rev Q) n G' ≤
        w + Phi (Q.take h) n F + Phi (rev (Q.take h)) n G + 250 * (Q.length - h) + 30 := by
  obtain ⟨q1, h2, pr1, s1⟩ := loadS_spec (pc := 61) (r := r) (p := p) (I := I) (R := R) (w := w)
    (d := 2) (j := 0) (CodeAt.of_drop (by rfl))
  obtain ⟨q2, h7, pr2, s2⟩ := loadS_spec (pc := 63) (r := r) (p := q1) (I := I) (R := R)
    (w := w + 2) (d := 7) (j := 3) (CodeAt.of_drop (by rfl))
  have a7 : q2 7 = 1 := by rw [h7]; exact L
  have a1 : q2 1 = 1 := by rw [pr2 1 (by first | decide | omega) (by first | decide | omega), pr1 1 (by first | decide | omega) (by first | decide | omega), p1]
  have a0 : q2 0 = 0 := by rw [pr2 0 (by first | decide | omega) (by first | decide | omega), pr1 0 (by first | decide | omega) (by first | decide | omega), p0]
  have s3 := go_jle_yes (pc := 65) (r := r) (p := q2) (I := I) (R := R) (w := w + 2 + 2) (q := 1)
    (q' := 7) (tg := 131) (by rfl) (by rw [a1, a7]) (Steps.refl _)
  obtain ⟨t, F', G', st, h1, h2', h3, h4, h5, h6, h7', bd⟩ :=
    proc (r := r) (R := R) q2 I Q D F G h (w + 2 + 2 + 1) hn a0 a1 C L H hh B
  exact ⟨t, F', G', ((s1.trans s2).trans s3).trans st, h1, h2', ⟨h3, h4, h5, h6⟩, h7', by omega⟩

lemma checkA (G0 : IncApproxVC.Oblivious.Digraph (Fin n)) (p : ℕ → ℤ) (I : ℤ → ℤ)
    (Q : List (ℕ × ℕ)) (D : ℤ) (w : ℕ) (p0 : p 0 = 0) (p1 : p 1 = 1) (C : Com n I Q D)
    (A : PhaseA G0 I) (hD : 0 < D) :
    ∃ t : State, Steps (mk 61 r p I R w) t ∧ t.halted = true ∧ t.cursor = 0 ∧
      t.integerMemory = I ∧ t.core.mem (-1) = 0 ∧ t.work ≤ w + 20 := by
  obtain ⟨q1, h2, pr1, s1⟩ := loadS_spec (pc := 61) (r := r) (p := p) (I := I) (R := R) (w := w)
    (d := 2) (j := 0) (CodeAt.of_drop (by rfl))
  obtain ⟨q2, h7, pr2, s2⟩ := loadS_spec (pc := 63) (r := r) (p := q1) (I := I) (R := R)
    (w := w + 2) (d := 7) (j := 3) (CodeAt.of_drop (by rfl))
  have a7 : q2 7 = 0 := by rw [h7]; exact A.L
  have a1 : q2 1 = 1 := by rw [pr2 1 (by first | decide | omega) (by first | decide | omega), pr1 1 (by first | decide | omega) (by first | decide | omega), p1]
  have s3 := go_jle_no (pc := 65) (r := r) (p := q2) (I := I) (R := R) (w := w + 2 + 2) (q := 1)
    (q' := 7) (tg := 131) (by rfl) (by rw [a1, a7]; omega) (Steps.refl _)
  obtain ⟨q3, h9, pr3, s4⟩ := loadS_spec (pc := 66) (r := r) (p := q2) (I := I) (R := R)
    (w := w + 2 + 2 + 1) (d := 9) (j := 2) (CodeAt.of_drop (by rfl))
  have a9 : q3 9 = D := by rw [h9]; exact C.D
  have a0 : q3 0 = 0 := by
    rw [pr3 0 (by first | decide | omega) (by first | decide | omega), pr2 0 (by first | decide | omega) (by first | decide | omega), pr1 0 (by first | decide | omega) (by first | decide | omega), p0]
  have s5 := go_jle_no (pc := 68) (r := r) (p := q3) (I := I) (R := R) (w := w + 2 + 2 + 1 + 2)
    (q := 9) (q' := 0) (tg := 70) (by rfl) (by rw [a9, a0]; omega) (Steps.refl _)
  have s6 := go_jle_yes (pc := 69) (r := r) (p := q3) (I := I) (R := R)
    (w := w + 2 + 2 + 1 + 2 + 1) (q := 0) (q' := 0) (tg := 404) (by rfl) le_rfl (Steps.refl _)
  obtain ⟨t, st, h1, h2', h3, h4, h5⟩ := ans0 (r := r) (R := R) q3 I (w + 2 + 2 + 1 + 2 + 1 + 1)
  exact ⟨t, (((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans st, h1, h2', h3, h4,
    by omega⟩

set_option maxHeartbeats 1000000 in
lemma checkLoad (G0 : IncApproxVC.Oblivious.Digraph (Fin n)) (p : ℕ → ℤ) (I : ℤ → ℤ)
    (Q : List (ℕ × ℕ)) (D : ℤ) (w : ℕ) (hn : 0 < n) (p0 : p 0 = 0) (p1 : p 1 = 1)
    (C : Com n I Q D) (A : PhaseA G0 I) (hD : D ≤ 0) :
    ∃ (t : State) (F G : Finset ℕ), Steps (mk 61 r p I R w) t ∧ t.halted = true ∧
      t.cursor = 0 ∧ LoadedSt n t (Q ++ loaded G0 0 n) D F G ∧
      Out (t.core.mem (-1)) (SC n (Q ++ loaded G0 0 n)) ∧
      t.work + Phi (Q ++ loaded G0 0 n) n F + Phi (rev (Q ++ loaded G0 0 n)) n G ≤
        w + 60 * n + 20 * (loaded G0 0 n).length + 250 * (Q ++ loaded G0 0 n).length + 80 := by
  obtain ⟨q1, h2, pr1, s1⟩ := loadS_spec (pc := 61) (r := r) (p := p) (I := I) (R := R) (w := w)
    (d := 2) (j := 0) (CodeAt.of_drop (by rfl))
  obtain ⟨q2, h7, pr2, s2⟩ := loadS_spec (pc := 63) (r := r) (p := q1) (I := I) (R := R)
    (w := w + 2) (d := 7) (j := 3) (CodeAt.of_drop (by rfl))
  have a7 : q2 7 = 0 := by rw [h7]; exact A.L
  have a1 : q2 1 = 1 := by rw [pr2 1 (by first | decide | omega) (by first | decide | omega), pr1 1 (by first | decide | omega) (by first | decide | omega), p1]
  have s3 := go_jle_no (pc := 65) (r := r) (p := q2) (I := I) (R := R) (w := w + 2 + 2) (q := 1)
    (q' := 7) (tg := 131) (by rfl) (by rw [a1, a7]; omega) (Steps.refl _)
  obtain ⟨q3, h9, pr3, s4⟩ := loadS_spec (pc := 66) (r := r) (p := q2) (I := I) (R := R)
    (w := w + 2 + 2 + 1) (d := 9) (j := 2) (CodeAt.of_drop (by rfl))
  have a9 : q3 9 = D := by rw [h9]; exact C.D
  have a0 : q3 0 = 0 := by
    rw [pr3 0 (by first | decide | omega) (by first | decide | omega), pr2 0 (by first | decide | omega) (by first | decide | omega), pr1 0 (by first | decide | omega) (by first | decide | omega), p0]
  have a31 : q3 1 = 1 := by rw [pr3 1 (by first | decide | omega) (by first | decide | omega), a1]
  have a32 : q3 2 = (n : ℤ) := by
    rw [pr3 2 (by first | decide | omega) (by first | decide | omega), pr2 2 (by first | decide | omega) (by first | decide | omega), h2]; exact C.N
  have s5 := go_jle_yes (pc := 68) (r := r) (p := q3) (I := I) (R := R) (w := w + 2 + 2 + 1 + 2)
    (q := 9) (q' := 0) (tg := 70) (by rfl) (by rw [a9, a0]; omega) (Steps.refl _)
  obtain ⟨q4, pr4, s6⟩ := storeS_spec (pc := 70) (r := r) (p := q3) (I := I) (R := R)
    (w := w + 2 + 2 + 1 + 2 + 1) (s := 1) (j := 3) (CodeAt.of_drop (by rfl)) (by first | decide | omega)
  rw [a31] at s6
  set I1 := Function.update I ((16 * 3 : ℕ) : ℤ) 1 with hI1
  have b41 : q4 1 = 1 := by rw [pr4 1 (by first | decide | omega), a31]
  have b40 : q4 0 = 0 := by rw [pr4 0 (by first | decide | omega), a0]
  obtain ⟨q5, pr5, s7⟩ := storeA_spec (pc := 72) (r := r) (p := q4) (I := I1) (R := R)
    (w := w + 2 + 2 + 1 + 2 + 1 + 2) (idx := 0) (tag := 7) (s := 1) (CodeAt.of_drop (by rfl))
    (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
  rw [b40, b41] at s7
  set I2 := Function.update I1 (16 * 0 + ((7 : ℕ) : ℤ)) 1 with hI2
  have b51 : q5 1 = 1 := by rw [pr5 1 (by first | decide | omega), b41]
  have b50 : q5 0 = 0 := by rw [pr5 0 (by first | decide | omega), b40]
  obtain ⟨q6, pr6, s8⟩ := storeA_spec (pc := 79) (r := r) (p := q5) (I := I2) (R := R)
    (w := w + 2 + 2 + 1 + 2 + 1 + 2 + 7) (idx := 0) (tag := 8) (s := 1) (CodeAt.of_drop (by rfl))
    (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
  rw [b50, b51] at s8
  set I3 := Function.update I2 (16 * 0 + ((8 : ℕ) : ℤ)) 1 with hI3
  have b61 : q6 1 = 1 := by rw [pr6 1 (by first | decide | omega), b51]
  obtain ⟨q7, pr7, s9⟩ := storeS_spec (pc := 86) (r := r) (p := q6) (I := I3) (R := R)
    (w := w + 2 + 2 + 1 + 2 + 1 + 2 + 7 + 7) (s := 1) (j := 6) (CodeAt.of_drop (by rfl)) (by first | decide | omega)
  rw [b61] at s9
  set I4 := Function.update I3 ((16 * 6 : ℕ) : ℤ) 1 with hI4
  have b71 : q7 1 = 1 := by rw [pr7 1 (by first | decide | omega), b61]
  obtain ⟨q8, pr8, s10⟩ := storeS_spec (pc := 88) (r := r) (p := q7) (I := I4) (R := R)
    (w := w + 2 + 2 + 1 + 2 + 1 + 2 + 7 + 7 + 2) (s := 1) (j := 7) (CodeAt.of_drop (by rfl))
    (by first | decide | omega)
  rw [b71] at s10
  set I5 := Function.update I4 ((16 * 7 : ℕ) : ℤ) 1 with hI5
  have s11 := go_pset (pc := 90) (r := r) (p := q8) (I := I5) (R := R)
    (w := w + 2 + 2 + 1 + 2 + 1 + 2 + 7 + 7 + 2 + 2) (q := 3) (c := 0) (by rfl) (Steps.refl _)
  set q9 := Function.update q8 3 (0 : ℤ) with hq9
  obtain ⟨q10, h10, pr10, s12⟩ := loadS_spec (pc := 91) (r := r) (p := q9) (I := I5) (R := R)
    (w := w + 2 + 2 + 1 + 2 + 1 + 2 + 7 + 7 + 2 + 2 + 1) (d := 10) (j := 5)
    (CodeAt.of_drop (by rfl))
  -- the cells after the marks
  have I5eq : ∀ a : ℤ, a ≠ 48 → a ≠ 7 → a ≠ 8 → a ≠ 96 → a ≠ 112 → I5 a = I a := by
    intro a h1 h2 h3 h4 h5
    rw [hI5, Function.update_of_ne (by simpa using h5), hI4,
      Function.update_of_ne (by simpa using h4), hI3,
      Function.update_of_ne (by simpa using h3), hI2,
      Function.update_of_ne (by simpa using h2), hI1,
      Function.update_of_ne (by simpa using h1)]
  have hT : q10 10 = (Q.length : ℤ) := by
    rw [h10, show ((16 * 5 : ℕ) : ℤ) = 80 by norm_num,
      I5eq 80 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)]
    exact C.T
  have base : ∀ j, j < 14 → j ≠ 3 → j ≠ 10 → q10 j = q3 j := fun j hj j3 j10 => by
    rw [pr10 j hj j10, hq9, Function.update_of_ne j3, pr8 j hj, pr7 j hj, pr6 j hj, pr5 j hj,
      pr4 j hj]
  have c3 : q10 3 = ((0 : ℕ) : ℤ) := by
    rw [pr10 3 (by first | decide | omega) (by first | decide | omega), hq9, Function.update_self]; rfl
  have hs : ∀ v : Fin n, 2 + n ≤ start G0 v.val := fun v => by simp [start]
  have hin5 : Input G0 I5 := A.input.congr (fun a ha =>
    I5eq a (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega))
  have hq5 : Queue I5 Q := by
    intro k e hk
    rw [I5eq _ (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega),
      I5eq _ (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)]
    exact C.queue k e hk
  have h16 : I5 16 = (start G0 0 : ℤ) := by
    rw [I5eq 16 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)]; exact A.s0
  obtain ⟨p', I', w', sL, r0, r1, r2, r10, rq, qo, hw⟩ :=
    loadV (r := r) (R := R) G0 n 0 q10 I5 Q (w + 2 + 2 + 1 + 2 + 1 + 2 + 7 + 7 + 2 + 2 + 1 + 2)
      (by first | decide | omega) (by rw [base 0 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), a0])
      (by rw [base 1 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), a31])
      (by rw [base 2 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), a32]) c3 hT hin5 h16 hq5
  set Q' := Q ++ loaded G0 0 n with hQ'
  obtain ⟨q11, pr11, s13⟩ := storeS_spec (pc := 129) (r := r) (p := p') (I := I') (R := R)
    (w := w') (s := 10) (j := 5) (CodeAt.of_drop (by rfl)) (by first | decide | omega)
  rw [r10] at s13
  set J := Function.update I' ((16 * 5 : ℕ) : ℤ) (Q'.length : ℤ) with hJ
  have Jq : ∀ a : ℤ, a ≠ 80 → (a < 0 ∨ (a % 16 ≠ 1 ∧ a % 16 ≠ 2)) → J a = I5 a := by
    intro a ha hq
    rw [hJ, Function.update_of_ne (by simpa using ha), qo a hq]
  have J80 : J 80 = (Q'.length : ℤ) := by
    rw [hJ, show ((16 * 5 : ℕ) : ℤ) = 80 by norm_num, Function.update_self]
  have hbound : ∀ e ∈ Q', e.1 < n ∧ e.2 < n := by
    intro e he
    rcases List.mem_append.1 he with he | he
    · exact C.bound e he
    · obtain ⟨a, b⟩ := e
      rw [mem_loaded, Finset.mem_image] at he
      obtain ⟨f, _, hf⟩ := he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hf
      exact ⟨f.1.isLt, f.2.isLt⟩
  have CJ : Com n J Q' D := by
    refine { N := ?_, D := ?_, T := J80, queue := ?_, bound := hbound }
    · rw [Jq 0 (by first | decide | omega) (by first | decide | omega), I5eq 0 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)]
      exact C.N
    · rw [Jq 32 (by first | decide | omega) (by first | decide | omega),
        I5eq 32 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)]
      exact C.D
    · intro k e hk
      rw [hJ, Function.update_of_ne (by first | decide | omega),
        Function.update_of_ne (by first | decide | omega)]
      exact rq k e hk
  have J48 : J 48 = 1 := by
    rw [Jq 48 (by first | decide | omega) (by first | decide | omega), hI5, Function.update_of_ne (by norm_num), hI4,
      Function.update_of_ne (by norm_num), hI3, Function.update_of_ne (by norm_num), hI2,
      Function.update_of_ne (by norm_num), hI1,
      show ((16 * 3 : ℕ) : ℤ) = 48 by norm_num, Function.update_self]
  have J64 : J 64 = ((0 : ℕ) : ℤ) := by
    rw [Jq 64 (by first | decide | omega) (by first | decide | omega),
      I5eq 64 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)]
    exact A.H
  -- the empty reachability structures
  have Jz : ∀ (x tag : ℕ), 3 ≤ tag → tag ≤ 8 →
      J (16 * (x : ℤ) + (tag : ℤ)) =
        if x = 0 ∧ (tag = 7 ∨ tag = 8) then 1 else 0 := by
    intro x tag h3 h8
    rw [Jq _ (by first | decide | omega) (by first | decide | omega)]
    by_cases hx : x = 0 ∧ (tag = 7 ∨ tag = 8)
    · rw [if_pos hx]
      obtain ⟨rfl, h | h⟩ := hx
      · subst h
        rw [hI5, Function.update_of_ne (by norm_num), hI4, Function.update_of_ne (by norm_num),
          hI3, Function.update_of_ne (by norm_num), hI2]
        rw [show (16 * ((0 : ℕ) : ℤ) + ((7 : ℕ) : ℤ)) = 16 * 0 + ((7 : ℕ) : ℤ) by norm_num,
          Function.update_self]
      · subst h
        rw [hI5, Function.update_of_ne (by norm_num), hI4, Function.update_of_ne (by norm_num),
          hI3]
        rw [show (16 * ((0 : ℕ) : ℤ) + ((8 : ℕ) : ℤ)) = 16 * 0 + ((8 : ℕ) : ℤ) by norm_num,
          Function.update_self]
    · rw [if_neg hx, I5eq _ (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)]
      exact A.zero _ (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
  have hsingle : ({0} : Finset ℕ) ⊆ Finset.range n := by simpa using hn
  have J96 : J (16 * ((6 : ℕ) : ℤ)) = (({0} : Finset ℕ).card : ℤ) := by
    rw [Jq _ (by norm_num) (by norm_num), hI5, Function.update_of_ne (by norm_num), hI4,
      show (16 * ((6 : ℕ) : ℤ)) = ((16 * 6 : ℕ) : ℤ) by norm_num, Function.update_self]
    simp
  have J112 : J (16 * ((7 : ℕ) : ℤ)) = (({0} : Finset ℕ).card : ℤ) := by
    rw [Jq _ (by norm_num) (by norm_num), hI5,
      show (16 * ((7 : ℕ) : ℤ)) = ((16 * 7 : ℕ) : ℤ) by norm_num, Function.update_self]
    simp
  have sideE : ∀ (mT fT nT oT c : ℕ), 7 ≤ mT ∧ mT ≤ 8 → 5 ≤ fT ∧ fT ≤ 6 →
      J (16 * (c : ℤ)) = (({0} : Finset ℕ).card : ℤ) →
      Side [] n mT fT nT oT c J {0} := by
    intro mT fT nT oT c hm hf hc
    refine
      { Fn := hsingle, En := by simp, lists := ?_, marks := ?_, cnt := hc, sound := ?_ }
    · refine ⟨fun k e hk => by simp at hk, fun x => ?_⟩
      show J (16 * (x : ℤ) + (fT : ℤ)) = 0
      rw [Jz x fT (by first | decide | omega) (by first | decide | omega), if_neg (by first | decide | omega)]
    · intro x
      rw [Jz x mT (by first | decide | omega) (by first | decide | omega)]
      simp [show mT = 7 ∨ mT = 8 by omega]
    · intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx; exact .refl
  have B0 : Both n J (Q'.take 0) {0} {0} := by
    rw [List.take_zero]
    exact
      { fwd := sideE 7 5 3 2 6 (by first | decide | omega) (by first | decide | omega) J96
        bwd := sideE 8 6 4 1 7 (by first | decide | omega) (by first | decide | omega) J112
        fc := fun a b h => by simp [Edge] at h
        gc := fun a b h => by simp [Edge, rev] at h
        f0 := Finset.mem_singleton_self _
        g0 := Finset.mem_singleton_self _ }
  have c0 : q11 0 = 0 := by rw [pr11 0 (by first | decide | omega), r0]
  have c1 : q11 1 = 1 := by rw [pr11 1 (by first | decide | omega), r1]
  obtain ⟨t, F', G', st, h1, h2', h3, h4, h5, h6, h7', bd⟩ :=
    proc (r := r) (R := R) q11 J Q' D {0} {0} 0 (w' + 2) hn c0 c1 CJ J48 J64 (by first | decide | omega) B0
  have s := (((((((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans
    s8).trans s9).trans s10).trans s11).trans s12).trans (sL.trans (s13.trans st))
  refine ⟨t, F', G', s, h1, h2', ⟨h3, h4, h5, h6⟩, h7', ?_⟩
  have hphi : ∀ E : List (ℕ × ℕ), adj [] = adj [] → Phi [] n {0} ≤ 20 * n := by
    intro _ _
    unfold Phi
    have : ∀ x ∈ Finset.range n \ {0}, wt [] x = 20 := fun x _ => by simp [wt, adj, adjR]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
    have := Finset.card_le_card (Finset.sdiff_subset (s := Finset.range n) (t := {0}))
    rw [Finset.card_range] at this
    omega
  have e0 : rev (Q'.take 0) = [] := by simp [rev]
  rw [e0, List.take_zero] at bd
  have := hphi [] rfl
  omega

end IncApproxVC.Dev.C73

namespace IncApproxVC.Dev.C73

open PNormReg IncApproxVC.Oblivious

variable {n : ℕ} {r : ℕ → ℝ} {R : ℤ → ℝ}

/-- `1`: a literal; `2`: an instruction the program must not contain. -/
def cls : Instr → ℕ
  | .core (.const _ _) => 1
  | .core .accept => 2
  | .core .reject => 2
  | .coin _ => 2
  | _ => 0

set_option maxRecDepth 8000 in
lemma prog_no2 : prog.all (fun i => cls i != 2) = true := by rfl

set_option maxRecDepth 8000 in
lemma prog_lit : prog.filter (fun i => cls i == 1) =
    [.core (.const 0 1), .core (.const 0 0)] := by rfl

lemma cls_ne {op : Instr} (h : op ∈ prog) : cls op ≠ 2 := by
  have := List.all_eq_true.1 prog_no2 op h
  simpa using this

lemma admissible_prog : Admissible prog := by
  intro op hop
  have h2 := cls_ne hop
  rcases op with i | _ | _ | _ | _ | _ | _ | _ | _ | _
  · cases i with
    | const d v =>
      have : (Instr.core (.const d v)) ∈ prog.filter (fun i => cls i == 1) :=
        List.mem_filter.2 ⟨hop, rfl⟩
      rw [prog_lit] at this
      simp at this
      rcases this with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
    | accept => exact h2 rfl
    | reject => exact h2 rfl
    | _ => trivial
  all_goals trivial

lemma coinFree_prog : CoinFree prog := by
  intro d h
  exact cls_ne h rfl

/-! ### Operations -/

def writeI (I : ℤ → ℤ) (ints : List ℤ) : ℤ → ℤ := fun z =>
  if -(ints.length : ℤ) ≤ z ∧ z ≤ -1 then ints.getD (-1 - z).toNat 0 else I z

lemma load_eq (s : State) (ints : List ℤ) (hc : s.cursor = 0) :
    load s ints [] = mk 0 (fun _ => 0) (fun _ => 0) (writeI s.integerMemory ints) s.core.mem
      s.work := by
  have : (fun z : ℤ => if -((([] : List ℝ).length : ℤ) + 1) ≤ z ∧ z ≤ -2 then
      ([] : List ℝ).getD (-2 - z).toNat 0 else s.core.mem z) = s.core.mem := by
    funext z
    rw [if_neg (by simp; omega)]
  unfold load mk writeI
  rw [this, hc]

lemma writeI_get (I : ℤ → ℤ) (ints : List ℤ) (i : ℕ) (x : ℤ) (h : ints[i]? = some x) :
    writeI I ints (-1 - (i : ℤ)) = x := by
  have hl := (List.getElem?_eq_some_iff.1 h).1
  unfold writeI
  rw [if_pos (by first | decide | omega), show (-1 - (-1 - (i : ℤ))).toNat = i by omega]
  rw [List.getD_eq_getElem?_getD, h]; rfl

lemma writeI_nonneg (I : ℤ → ℤ) (ints : List ℤ) (z : ℤ) (h : 0 ≤ z) : writeI I ints z = I z := by
  unfold writeI
  rw [if_neg (by first | decide | omega)]

lemma writeI_ins (I : ℤ → ℤ) (e : Fin n × Fin n) (z : ℤ) (h : z ≤ -4 ∨ 0 ≤ z) :
    writeI I (insertWords e) z = I z := by
  unfold writeI
  rw [if_neg (by simp [insertWords]; omega)]

lemma halted_run (t : State) (h : t.halted = true) (k : ℕ) : (step prog noCoins)^[k] t = t := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have : step prog noCoins t = t := by unfold step; rw [if_pos h]
    rw [this, ih]

lemma run_eq {s t : State} (st : Steps s t) (h : t.halted = true) {fuel : ℕ}
    (hf : t.work ≤ fuel) : run prog s noCoins fuel = t := by
  unfold run
  have h1 := st.1
  rw [show fuel = (fuel - (t.work - s.work)) + (t.work - s.work) by omega,
    Function.iterate_add_apply, st.2, halted_run t h]

/-! ### The invariant between operations -/

def pairs (I : IncInstance n) (i : ℕ) : List (ℕ × ℕ) := (I.ins.take i).map pairN

structure InvA (I : IncInstance n) (i : ℕ) (t : State) : Prop where
  com : Com n t.integerMemory (pairs I i) (2 * ((n : ℤ) - (I.G₀.edges.card + i : ℕ)))
  A : PhaseA I.G₀ t.integerMemory
  small : I.G₀.edges.card + i < n
  work : t.work ≤ 100 * (i + 1)

structure InvB (I : IncInstance n) (i : ℕ) (t : State) (Q : List (ℕ × ℕ)) (F G : Finset ℕ) :
    Prop where
  st : LoadedSt n t Q (2 * ((n : ℤ) - (I.G₀.edges.card + i : ℕ))) F G
  edges : ∀ a b, (a, b) ∈ Q ↔ (a, b) ∈ (I.graphAfter i).edges.image pairN
  len : Q.length = I.G₀.edges.card + i
  big : n ≤ I.G₀.edges.card + i
  work : t.work + Phi Q n F + Phi (rev Q) n G ≤ 100 * (i + 1) + 300 * Q.length + 100 * n + 100

structure Inv (I : IncInstance n) (i : ℕ) (t : State) : Prop where
  cursor : t.cursor = 0
  halted : t.halted = true
  phase : InvA I i t ∨ ∃ Q F G, InvB I i t Q F G

lemma graphAfter_succ (I : IncInstance n) (i : ℕ) (h : i < I.ins.length) :
    (I.graphAfter (i + 1)).edges = insert (I.ins[i]) (I.graphAfter i).edges := by
  unfold IncInstance.graphAfter
  rw [List.take_succ_eq_append_getElem h]
  ext e
  simp only [List.toFinset_append, Finset.mem_union, Finset.mem_insert, List.mem_toFinset,
    List.mem_singleton]
  tauto

lemma card_after (I : IncInstance n) (hv : I.Valid) (i : ℕ) (h : i ≤ I.ins.length) :
    (I.graphAfter i).edges.card = I.G₀.edges.card + i := by
  induction i with
  | zero => simp [IncInstance.graphAfter]
  | succ i ih =>
    have hi : i < I.ins.length := by omega
    rw [graphAfter_succ I i hi, Finset.card_insert_of_notMem (hv.2 i hi).2, ih (by first | decide | omega)]
    omega

lemma sc_graph (G : IncApproxVC.Oblivious.Digraph (Fin n)) (Q : List (ℕ × ℕ))
    (h : ∀ a b, (a, b) ∈ Q ↔ (a, b) ∈ G.edges.image pairN) :
    SC n Q ↔ G.IsStronglyConnected := by
  have edge : ∀ u v : Fin n, Edge Q u.val v.val ↔ G.stepIn Finset.univ u v := by
    intro u v
    unfold Edge IncApproxVC.Oblivious.Digraph.stepIn
    rw [h, Finset.mem_image]
    constructor
    · rintro ⟨f, hf, e⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj e
      refine ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩
      have : f = (u, v) := Prod.ext (Fin.ext h1) (Fin.ext h2)
      exact this ▸ hf
    · rintro ⟨_, _, hf⟩
      exact ⟨(u, v), hf, rfl⟩
  have fwd : ∀ u v : Fin n, Relation.ReflTransGen (G.stepIn Finset.univ) u v →
      Relation.ReflTransGen (Edge Q) u.val v.val := by
    intro u v huv
    induction huv with
    | refl => exact .refl
    | tail _ e ih => exact ih.tail ((edge _ _).2 e)
  have bwd : ∀ (u : Fin n) (b : ℕ), Relation.ReflTransGen (Edge Q) u.val b →
      ∃ v : Fin n, v.val = b ∧ Relation.ReflTransGen (G.stepIn Finset.univ) u v := by
    intro u b hub
    induction hub with
    | refl => exact ⟨u, rfl, .refl⟩
    | tail _ e ih =>
      obtain ⟨v, rfl, hv⟩ := ih
      unfold Edge at e
      rw [h, Finset.mem_image] at e
      obtain ⟨f, hf, e⟩ := e
      obtain ⟨h1, h2⟩ := Prod.mk.inj e
      have h1' : f.1 = v := Fin.ext h1
      refine ⟨f.2, h2, hv.tail ⟨Finset.mem_univ _, Finset.mem_univ _, ?_⟩⟩
      rw [← h1']; exact hf
  unfold SC IncApproxVC.Oblivious.Digraph.IsStronglyConnected
    IncApproxVC.Oblivious.Digraph.StronglyConnectedOn
  constructor
  · intro hs u _ v _
    obtain ⟨v', hv', p⟩ := bwd u v.val (hs u.val u.isLt v.val v.isLt)
    rwa [Fin.ext hv'] at p
  · intro hs a ha b hb
    exact fwd ⟨a, ha⟩ ⟨b, hb⟩ (hs _ (Finset.mem_univ _) _ (Finset.mem_univ _))

lemma few_not_sc (G : IncApproxVC.Oblivious.Digraph (Fin n)) (hn : 2 ≤ n)
    (h : G.edges.card < n) : ¬ G.IsStronglyConnected := by
  intro hs
  have out : ∀ u : Fin n, ∃ v, (u, v) ∈ G.edges := by
    intro u
    have : ∃ v : Fin n, v ≠ u := by
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
      exact exists_ne u
    obtain ⟨v, hv⟩ := this
    rcases (hs u (Finset.mem_univ _) v (Finset.mem_univ _)).cases_head with h | ⟨c, hc, _⟩
    · exact absurd h.symm hv
    · exact ⟨c, hc.2.2⟩
  have : (Finset.univ : Finset (Fin n)) ⊆ G.edges.image Prod.fst := by
    intro u _
    obtain ⟨v, hv⟩ := out u
    exact Finset.mem_image.2 ⟨(u, v), hv, rfl⟩
  have := (Finset.card_le_card this).trans Finset.card_image_le
  simp at this
  omega

/-- The answer after operation `i`. -/
def Ans (I : IncInstance n) (i : ℕ) (t : State) : Prop :=
  Out (t.core.mem (-1)) (I.graphAfter i).IsStronglyConnected

set_option maxHeartbeats 1000000 in
/-- From `CHECK` to the end of the operation, when the graph is not loaded yet. -/
lemma finishA (I : IncInstance n) (hv : I.Valid) (hn : 2 ≤ n) (i : ℕ) (hi : i ≤ I.ins.length)
    (p : ℕ → ℤ) (J : ℤ → ℤ) (w : ℕ) (p0 : p 0 = 0) (p1 : p 1 = 1)
    (C : Com n J (pairs I i) (2 * ((n : ℤ) - (I.G₀.edges.card + i : ℕ))))
    (A : PhaseA I.G₀ J) (hw : w + 20 ≤ 100 * (i + 1)) :
    ∃ t : State, Steps (mk 61 r p J R w) t ∧ Inv I i t ∧ Ans I i t := by
  have hcard := card_after I hv i hi
  have hlen : (pairs I i).length = i := by simp [pairs, hi]
  by_cases hD : I.G₀.edges.card + i < n
  · obtain ⟨t, st, h1, h2, h3, h4, h5⟩ :=
      checkA (r := r) (R := R) I.G₀ p J _ _ w p0 p1 C A (by first | decide | omega)
    refine ⟨t, st, ⟨h2, h1, Or.inl ?_⟩, Or.inr ⟨h4, few_not_sc _ hn (by rw [hcard]; exact hD)⟩⟩
    exact ⟨h3 ▸ C, h3 ▸ A, hD, by omega⟩
  · obtain ⟨t, F, G, st, h1, h2, h3, h4, bd⟩ :=
      checkLoad (r := r) (R := R) I.G₀ p J _ _ w (by first | decide | omega) p0 p1 C A (by first | decide | omega)
    have hQ : (pairs I i ++ loaded I.G₀ 0 n).length = I.G₀.edges.card + i := by
      rw [List.length_append, hlen, loaded_length]; omega
    have hE : ∀ a b, (a, b) ∈ pairs I i ++ loaded I.G₀ 0 n ↔
        (a, b) ∈ (I.graphAfter i).edges.image pairN := by
      intro a b
      rw [List.mem_append, mem_loaded]
      unfold IncInstance.graphAfter pairs
      rw [Finset.image_union, Finset.mem_union, or_comm]
      refine or_congr_right ?_
      simp only [List.mem_map, Finset.mem_image, List.mem_toFinset]
    refine ⟨t, st, ⟨h2, h1, Or.inr ⟨_, F, G, ⟨h3, hE, hQ, by omega, ?_⟩⟩⟩, ?_⟩
    · rw [loaded_length] at bd
      omega
    · unfold Ans
      rcases h4 with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨a, (sc_graph _ _ hE).1 b⟩
      · exact Or.inr ⟨a, fun c => b ((sc_graph _ _ hE).2 c)⟩

set_option maxHeartbeats 1000000 in
/-- One insertion. -/
lemma insertOp (I : IncInstance n) (hv : I.Valid) (hn : 2 ≤ n) (i : ℕ) (hi : i < I.ins.length)
    (s : State) (h : Inv I i s) :
    ∃ t : State, Steps (load s (insertWords (I.ins[i])) []) t ∧ Inv I (i + 1) t ∧
      Ans I (i + 1) t := by
  rw [load_eq s _ h.cursor]
  set e := I.ins[i] with he
  set J := writeI s.integerMemory (insertWords e) with hJ
  set R' := s.core.mem
  have hpairs : pairs I (i + 1) = pairs I i ++ [pairN e] := by
    unfold pairs
    rw [List.take_succ_eq_append_getElem hi, List.map_append, he]
    rfl
  have hlen : (pairs I i).length = i := by simp [pairs]; omega
  -- what was stored
  have key : ∃ (Q : List (ℕ × ℕ)), Com n s.integerMemory Q
      (2 * ((n : ℤ) - (I.G₀.edges.card + i : ℕ))) := by
    rcases h.phase with A | ⟨Q, F, G, B⟩
    · exact ⟨_, A.com⟩
    · exact ⟨_, B.st.com⟩
  obtain ⟨Q, C⟩ := key
  have Jnn : ∀ z : ℤ, 0 ≤ z → J z = s.integerMemory z := fun z hz =>
    writeI_ins _ _ _ (Or.inr hz)
  have Ju : J (-2) = (e.1.val : ℤ) := by
    have := writeI_get s.integerMemory (insertWords e) 1 (e.1.val : ℤ) rfl
    exact this
  have Jv : J (-3) = (e.2.val : ℤ) := by
    have := writeI_get s.integerMemory (insertWords e) 2 (e.2.val : ℤ) rfl
    exact this
  have Jt : J (-1) = 1 := by
    have := writeI_get s.integerMemory (insertWords e) 0 1 rfl
    exact this
  set r0 : ℕ → ℝ := fun _ => 0
  set p0 : ℕ → ℤ := fun _ => 0 with hp0
  set w := s.work with hw
  have s1 := go_pset (pc := 0) (r := r0) (p := p0) (I := J) (R := R') (w := w) (q := 1) (c := 1)
    (by rfl) (Steps.refl _)
  set a1 := Function.update p0 1 (1 : ℤ) with ha1
  have s2 := go_pset (pc := 1) (r := r0) (p := a1) (I := J) (R := R') (w := w + 1) (q := 7)
    (c := -1) (by rfl) (Steps.refl _)
  set a2 := Function.update a1 7 (-1 : ℤ) with ha2
  have s3 := go_ld (pc := 2) (r := r0) (p := a2) (I := J) (R := R') (w := w + 1 + 1) (d := 7)
    (a := 7) (by rfl) (Steps.refl _)
  rw [show J (a2 7) = 1 by rw [ha2, Function.update_self, Jt]] at s3
  set a3 := Function.update a2 7 (1 : ℤ) with ha3
  have s4 := go_jle_yes (pc := 3) (r := r0) (p := a3) (I := J) (R := R') (w := w + 1 + 1 + 1)
    (q := 1) (q' := 7) (tg := 32) (by rfl) (by simp [ha3, ha2, ha1]) (Steps.refl _)
  have s5 := go_pset (pc := 32) (r := r0) (p := a3) (I := J) (R := R') (w := w + 1 + 1 + 1 + 1)
    (q := 7) (c := -2) (by rfl) (Steps.refl _)
  set a4 := Function.update a3 7 (-2 : ℤ) with ha4
  have s6 := go_ld (pc := 33) (r := r0) (p := a4) (I := J) (R := R')
    (w := w + 1 + 1 + 1 + 1 + 1) (d := 3) (a := 7) (by rfl) (Steps.refl _)
  rw [show J (a4 7) = (e.1.val : ℤ) by rw [ha4, Function.update_self, Ju]] at s6
  set a5 := Function.update a4 3 (e.1.val : ℤ) with ha5
  have s7 := go_pset (pc := 34) (r := r0) (p := a5) (I := J) (R := R')
    (w := w + 1 + 1 + 1 + 1 + 1 + 1) (q := 7) (c := -3) (by rfl) (Steps.refl _)
  set a6 := Function.update a5 7 (-3 : ℤ) with ha6
  have s8 := go_ld (pc := 35) (r := r0) (p := a6) (I := J) (R := R')
    (w := w + 1 + 1 + 1 + 1 + 1 + 1 + 1) (d := 4) (a := 7) (by rfl) (Steps.refl _)
  rw [show J (a6 7) = (e.2.val : ℤ) by rw [ha6, Function.update_self, Jv]] at s8
  set a7 := Function.update a6 4 (e.2.val : ℤ) with ha7
  obtain ⟨a8, h10, pr8, s9⟩ := loadS_spec (pc := 36) (r := r0) (p := a7) (I := J) (R := R')
    (w := w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (d := 10) (j := 5) (CodeAt.of_drop (by rfl))
  have h10' : a8 10 = (Q.length : ℤ) := by
    rw [h10, show ((16 * 5 : ℕ) : ℤ) = 80 by norm_num, Jnn 80 (by norm_num)]; exact C.T
  have s10 := go_inc (pc := 38) (r := r0) (p := a8) (I := J) (R := R')
    (w := w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2) (q := 10) (by rfl) (Steps.refl _)
  rw [h10'] at s10
  set a9 := Function.update a8 10 ((Q.length : ℤ) + 1) with ha9
  obtain ⟨b1, prb1, s11⟩ := storeA_spec (pc := 39) (r := r0) (p := a9) (I := J) (R := R')
    (w := w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1) (idx := 10) (tag := 1) (s := 3)
    (CodeAt.of_drop (by rfl)) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
  have a910 : a9 10 = (Q.length : ℤ) + 1 := by simp [ha9]
  have a93 : a9 3 = (e.1.val : ℤ) := by
    rw [ha9, Function.update_of_ne (by first | decide | omega), pr8 3 (by first | decide | omega) (by first | decide | omega), ha7,
      Function.update_of_ne (by first | decide | omega), ha6, Function.update_of_ne (by first | decide | omega), ha5,
      Function.update_self]
  rw [a910, a93] at s11
  set J1 := Function.update J (16 * ((Q.length : ℤ) + 1) + ((1 : ℕ) : ℤ)) (e.1.val : ℤ) with hJ1
  obtain ⟨b2, prb2, s12⟩ := storeA_spec (pc := 46) (r := r0) (p := b1) (I := J1) (R := R')
    (w := w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 7) (idx := 10) (tag := 2) (s := 4)
    (CodeAt.of_drop (by rfl)) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
  have b110 : b1 10 = (Q.length : ℤ) + 1 := by rw [prb1 10 (by first | decide | omega), a910]
  have b14 : b1 4 = (e.2.val : ℤ) := by
    rw [prb1 4 (by first | decide | omega), ha9, Function.update_of_ne (by first | decide | omega), pr8 4 (by first | decide | omega) (by first | decide | omega), ha7,
      Function.update_self]
  rw [b110, b14] at s12
  set J2 := Function.update J1 (16 * ((Q.length : ℤ) + 1) + ((2 : ℕ) : ℤ)) (e.2.val : ℤ) with hJ2
  obtain ⟨b3, prb3, s13⟩ := storeS_spec (pc := 53) (r := r0) (p := b2) (I := J2) (R := R')
    (w := w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 7 + 7) (s := 10) (j := 5)
    (CodeAt.of_drop (by rfl)) (by first | decide | omega)
  have b210 : b2 10 = (Q.length : ℤ) + 1 := by rw [prb2 10 (by first | decide | omega), b110]
  rw [b210] at s13
  set J3 := Function.update J2 ((16 * 5 : ℕ) : ℤ) ((Q.length : ℤ) + 1) with hJ3
  obtain ⟨b4, h9, pr4, s14⟩ := loadS_spec (pc := 55) (r := r0) (p := b3) (I := J3) (R := R')
    (w := w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 7 + 7 + 2) (d := 9) (j := 2)
    (CodeAt.of_drop (by rfl))
  have J3old : ∀ a : ℤ, a ≠ 80 → a ≠ 16 * ((Q.length : ℤ) + 1) + 1 →
      a ≠ 16 * ((Q.length : ℤ) + 1) + 2 → J3 a = J a := by
    intro a h1 h2 h3
    rw [hJ3, Function.update_of_ne (by simpa using h1), hJ2,
      Function.update_of_ne (by simpa using h3), hJ1, Function.update_of_ne (by simpa using h2)]
  have h9' : b4 9 = 2 * ((n : ℤ) - (I.G₀.edges.card + i : ℕ)) := by
    rw [h9, show ((16 * 2 : ℕ) : ℤ) = 32 by norm_num,
      J3old 32 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), Jnn 32 (by norm_num)]
    exact C.D
  have s15 := go_dec (pc := 57) (r := r0) (p := b4) (I := J3) (R := R')
    (w := w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 7 + 7 + 2 + 2) (q := 9) (by rfl)
    (Steps.refl _)
  set b5 := Function.update b4 9 (b4 9 - 1) with hb5
  have s16 := go_dec (pc := 58) (r := r0) (p := b5) (I := J3) (R := R')
    (w := w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 7 + 7 + 2 + 2 + 1) (q := 9) (by rfl)
    (Steps.refl _)
  set b6 := Function.update b5 9 (b5 9 - 1) with hb6
  obtain ⟨b7, prb7, s17⟩ := storeS_spec (pc := 59) (r := r0) (p := b6) (I := J3) (R := R')
    (w := w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 7 + 7 + 2 + 2 + 1 + 1) (s := 9) (j := 2)
    (CodeAt.of_drop (by rfl)) (by first | decide | omega)
  have hD' : b6 9 = 2 * ((n : ℤ) - (I.G₀.edges.card + (i + 1) : ℕ)) := by
    rw [hb6, Function.update_self, hb5, Function.update_self, h9']
    push_cast; ring
  rw [hD'] at s17
  set J4 := Function.update J3 ((16 * 2 : ℕ) : ℤ)
    (2 * ((n : ℤ) - (I.G₀.edges.card + (i + 1) : ℕ))) with hJ4
  have sAll := ((((((((((((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans
    s7).trans s8).trans s9).trans s10).trans s11).trans s12).trans s13).trans s14).trans
    s15).trans s16).trans s17)
  have base : ∀ j, j < 14 → j ≠ 3 → j ≠ 4 → j ≠ 7 → j ≠ 9 → j ≠ 10 → b7 j = a1 j := by
    intro j hj j3 j4 j7 j9 j10
    rw [prb7 j hj, hb6, Function.update_of_ne j9, hb5, Function.update_of_ne j9, pr4 j hj j9,
      prb3 j hj, prb2 j hj, prb1 j hj, ha9, Function.update_of_ne j10, pr8 j hj j10, ha7,
      Function.update_of_ne j4, ha6, Function.update_of_ne j7, ha5, Function.update_of_ne j3,
      ha4, Function.update_of_ne j7, ha3, Function.update_of_ne j7, ha2,
      Function.update_of_ne j7]
  have c0 : b7 0 = 0 := by
    rw [base 0 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), ha1,
      Function.update_of_ne (by first | decide | omega)]
  have c1 : b7 1 = 1 := by
    rw [base 1 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), ha1,
      Function.update_self]
  have J4old : ∀ a : ℤ, 0 ≤ a → a ≠ 32 → a ≠ 80 → a ≠ 16 * ((Q.length : ℤ) + 1) + 1 →
      a ≠ 16 * ((Q.length : ℤ) + 1) + 2 → J4 a = s.integerMemory a := by
    intro a h0 h1 h2 h3 h4
    rw [hJ4, Function.update_of_ne (by simpa using h1), J3old a h2 h3 h4, Jnn a h0]
  have hbnd : ∀ f ∈ Q ++ [pairN e], f.1 < n ∧ f.2 < n := by
    intro f hf
    rcases List.mem_append.1 hf with hf | hf
    · exact C.bound f hf
    · rw [List.mem_singleton] at hf; subst hf; exact ⟨e.1.isLt, e.2.isLt⟩
  have C4 : Com n J4 (Q ++ [pairN e]) (2 * ((n : ℤ) - (I.G₀.edges.card + (i + 1) : ℕ))) := by
    refine { N := ?_, D := ?_, T := ?_, queue := ?_, bound := hbnd }
    · rw [J4old 0 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)]; exact C.N
    · rw [hJ4, show ((16 * 2 : ℕ) : ℤ) = 32 by norm_num, Function.update_self]
    · rw [hJ4, Function.update_of_ne (by norm_num), hJ3,
        show ((16 * 5 : ℕ) : ℤ) = 80 by norm_num, Function.update_self]
      simp
    · have q0 : Queue J Q := by
        intro k f hk
        rw [Jnn _ (by first | decide | omega), Jnn _ (by first | decide | omega)]
        exact C.queue k f hk
      have q2 := q0.snoc e.1.val e.2.val
      intro k f hk
      have hk' : k < Q.length + 1 := by
        have := (List.getElem?_eq_some_iff.1 hk).1
        simpa using this
      have := q2 k f hk
      rw [hJ4, Function.update_of_ne (by first | decide | omega),
        Function.update_of_ne (by first | decide | omega), hJ3,
        Function.update_of_ne (by first | decide | omega),
        Function.update_of_ne (by first | decide | omega)]
      exact this
  rcases h.phase with A | ⟨Q0, F, G, B⟩
  · have hQ : Q = pairs I i := by
      have h1 : Q.length = (pairs I i).length := by
        have := C.T.symm.trans A.com.T
        exact_mod_cast this
      refine List.ext_getElem h1 (fun k hk hk' => ?_)
      have e1 := C.queue k _ (List.getElem?_eq_getElem hk)
      have e2 := A.com.queue k _ (List.getElem?_eq_getElem hk')
      have f1 := e1.1.symm.trans e2.1
      have f2 := e1.2.symm.trans e2.2
      exact Prod.ext (by exact_mod_cast f1) (by exact_mod_cast f2)
    rw [hQ, ← hpairs] at C4
    have hl : Q.length = i := by rw [hQ]; exact hlen
    have A4 : PhaseA I.G₀ J4 := by
      refine { L := ?_, H := ?_, zero := ?_, input := ?_, s0 := ?_ }
      · rw [J4old 48 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)]; exact A.A.L
      · rw [J4old 64 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)]; exact A.A.H
      · intro a h0 h3 h9
        rw [J4old a h0 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)]
        exact A.A.zero a h0 h3 h9
      · refine A.A.input.congr (fun a ha => ?_)
        rw [hJ4, Function.update_of_ne (by first | decide | omega), J3old a (by first | decide | omega) (by first | decide | omega)
          (by first | decide | omega)]
        exact writeI_ins _ _ _ (Or.inl ha)
      · rw [J4old 16 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)]; exact A.A.s0
    have hwk := A.work
    obtain ⟨t, st, inv, ans⟩ := finishA (r := r0) (R := R') I hv hn (i + 1) (by first | decide | omega) b7 J4
      (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 7 + 7 + 2 + 2 + 1 + 1 + 2) c0 c1 C4 A4
      (by first | decide | omega)
    exact ⟨t, sAll.trans st, inv, ans⟩
  · have hQ : Q = Q0 := by
      have h1 : Q.length = Q0.length := by
        have := C.T.symm.trans B.st.com.T
        exact_mod_cast this
      refine List.ext_getElem h1 (fun k hk hk' => ?_)
      have e1 := C.queue k _ (List.getElem?_eq_getElem hk)
      have e2 := B.st.com.queue k _ (List.getElem?_eq_getElem hk')
      have f1 := e1.1.symm.trans e2.1
      have f2 := e1.2.symm.trans e2.2
      exact Prod.ext (by exact_mod_cast f1) (by exact_mod_cast f2)
    subst hQ
    have keep : ∀ a : ℤ, 0 ≤ a → a % 16 ≠ 1 ∧ a % 16 ≠ 2 → a ≠ 32 → a ≠ 80 →
        J4 a = s.integerMemory a := fun a h0 h1 h2 h3 =>
      J4old a h0 h2 h3 (by first | decide | omega) (by first | decide | omega)
    have hS : ∀ (E : List (ℕ × ℕ)) (mT fT nT oT c : ℕ) (X : Finset ℕ), 7 ≤ mT ∧ mT ≤ 8 →
        5 ≤ fT ∧ fT ≤ 6 → 3 ≤ nT ∧ nT ≤ 4 → 1 ≤ oT ∧ oT ≤ 2 → 6 ≤ c ∧ c ≤ 7 →
        E.length = Q.length → Side E n mT fT nT oT c s.integerMemory X →
        Side E n mT fT nT oT c J4 X := by
      intro E mT fT nT oT c X hm hf hnT ho hc hlenE S
      refine { Fn := S.Fn, En := S.En, lists := ?_, marks := fun z => ?_, cnt := ?_,
               sound := S.sound }
      · constructor
        · intro k f hk
          have := (List.getElem?_eq_some_iff.1 hk).1
          rw [J4old _ (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)]
          exact S.lists.other k f hk
        · intro z
          rw [keep _ (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)]
          exact (S.lists.chain z).congr (fun k _ =>
            keep _ (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega))
      · rw [keep _ (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)]
        exact S.marks z
      · rw [keep _ (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)]
        exact S.cnt
    have hbothQ : (Q ++ [pairN e]).take Q.length = Q := by simp
    have B4 : Both n J4 ((Q ++ [pairN e]).take Q.length) F G := by
      rw [hbothQ]
      exact
        { fwd := hS Q 7 5 3 2 6 F (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
            rfl B.st.both.fwd
          bwd := hS (rev Q) 8 6 4 1 7 G (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
            (by first | decide | omega) (by simp [rev]) B.st.both.bwd
          fc := B.st.both.fc, gc := B.st.both.gc, f0 := B.st.both.f0, g0 := B.st.both.g0 }
    have L4 : J4 48 = 1 := by
      rw [keep 48 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)]; exact B.st.L
    have H4 : J4 64 = (Q.length : ℤ) := by
      rw [keep 64 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)]; exact B.st.H
    obtain ⟨t, F', G', st, h1, h2, h3, h4, bd⟩ := checkB (r := r0) (R := R') b7 J4 _ _ F G
      Q.length (w + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 7 + 7 + 2 + 2 + 1 + 1 + 2)
      (by first | decide | omega) c0 c1 C4 L4 H4 (by simp) B4
    have hE : ∀ a b, (a, b) ∈ Q ++ [pairN e] ↔
        (a, b) ∈ (I.graphAfter (i + 1)).edges.image pairN := by
      intro a b
      rw [graphAfter_succ I i hi, Finset.image_insert, Finset.mem_insert, List.mem_append,
        List.mem_singleton, B.edges, or_comm]
    have hlen' : (Q ++ [pairN e]).length = I.G₀.edges.card + (i + 1) := by
      rw [List.length_append, B.len]; rfl
    rw [hbothQ] at bd
    have hbig := B.big
    refine ⟨t, sAll.trans st, ⟨h2, h1, Or.inr ⟨_, F', G', ⟨h3, hE, hlen', by omega, ?_⟩⟩⟩, ?_⟩
    · have hwk := B.work
      have e1 : (Q ++ [pairN e]).length = Q.length + 1 := by simp
      omega
    · unfold Ans
      rcases h4 with ⟨a, b⟩ | ⟨a, b⟩
      · exact Or.inl ⟨a, (sc_graph _ _ hE).1 b⟩
      · exact Or.inr ⟨a, fun c => b ((sc_graph _ _ hE).2 c)⟩

end IncApproxVC.Dev.C73

namespace IncApproxVC.Dev.C73

open PNormReg IncApproxVC.Oblivious

variable {n : ℕ}

lemma halts_small (hn : n ≤ 1) (G0 : IncApproxVC.Oblivious.Digraph (Fin n)) :
    ∃ t : State, Steps (load (initState [] []) (words G0) []) t ∧ t.halted = true ∧
      t.work ≤ 10 := by
  rw [load_eq _ _ rfl]
  set J := writeI (initState [] []).integerMemory (words G0) with hJ
  set R := (initState [] []).core.mem
  have Jt : J (-1) = 0 := writeI_get _ _ 0 0 (words_tag G0)
  have Jn : J (-2) = (n : ℤ) := writeI_get _ _ 1 _ (words_n G0)
  set r0 : ℕ → ℝ := fun _ => 0
  set p0 : ℕ → ℤ := fun _ => 0 with hp0
  change ∃ t : State, Steps (mk 0 r0 p0 J R 0) t ∧ t.halted = true ∧ t.work ≤ 10
  have s1 := go_pset (pc := 0) (r := r0) (p := p0) (I := J) (R := R) (w := 0) (q := 1) (c := 1)
    (by rfl) (Steps.refl _)
  set a1 := Function.update p0 1 (1 : ℤ) with ha1
  have s2 := go_pset (pc := 1) (r := r0) (p := a1) (I := J) (R := R) (w := 0 + 1)
    (q := 7) (c := -1) (by rfl) (Steps.refl _)
  set a2 := Function.update a1 7 (-1 : ℤ) with ha2
  have s3 := go_ld (pc := 2) (r := r0) (p := a2) (I := J) (R := R) (w := 0 + 1 + 1)
    (d := 7) (a := 7) (by rfl) (Steps.refl _)
  rw [show J (a2 7) = 0 by rw [ha2, Function.update_self, Jt]] at s3
  set a3 := Function.update a2 7 (0 : ℤ) with ha3
  have s4 := go_jle_no (pc := 3) (r := r0) (p := a3) (I := J) (R := R) (w := 0 + 1 + 1 + 1)
    (q := 1) (q' := 7) (tg := 32) (by rfl) (by simp [ha3, ha2, ha1]) (Steps.refl _)
  have s5 := go_pset (pc := 4) (r := r0) (p := a3) (I := J) (R := R)
    (w := 0 + 1 + 1 + 1 + 1) (q := 7) (c := -2) (by rfl) (Steps.refl _)
  set a4 := Function.update a3 7 (-2 : ℤ) with ha4
  have s6 := go_ld (pc := 5) (r := r0) (p := a4) (I := J) (R := R)
    (w := 0 + 1 + 1 + 1 + 1 + 1) (d := 2) (a := 7) (by rfl) (Steps.refl _)
  rw [show J (a4 7) = (n : ℤ) by rw [ha4, Function.update_self, Jn]] at s6
  set a5 := Function.update a4 2 (n : ℤ) with ha5
  have s7 := go_jle_yes (pc := 6) (r := r0) (p := a5) (I := J) (R := R)
    (w := 0 + 1 + 1 + 1 + 1 + 1 + 1) (q := 2) (q' := 1) (tg := 408) (by rfl)
    (by
      rw [ha5, Function.update_self, Function.update_of_ne (by first | decide | omega), ha4,
        Function.update_of_ne (by first | decide | omega), ha3, Function.update_of_ne (by first | decide | omega), ha2,
        Function.update_of_ne (by first | decide | omega), ha1, Function.update_self]
      exact_mod_cast hn) (Steps.refl _)
  have s8 := go_halt (pc := 408) (r := r0) (p := a5) (I := J) (R := R)
    (w := 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (by rfl)
  exact ⟨_, ((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8, rfl,
    by simp [mk]⟩

set_option maxHeartbeats 1000000 in
/-- The initialization. -/
lemma initOp (I : IncInstance n) (hv : I.Valid) (hn : 2 ≤ n) :
    ∃ t : State, Steps (load (initState [] []) (words I.G₀) []) t ∧ Inv I 0 t := by
  rw [load_eq _ _ rfl]
  set G0 := I.G₀ with hG0
  set J := writeI (initState [] []).integerMemory (words G0) with hJ
  set R := (initState [] []).core.mem
  have hz : ∀ a : ℤ, 0 ≤ a → J a = 0 := by
    intro a ha
    rw [hJ, writeI_nonneg _ _ _ ha]
    simp [initState]
  have Jin : Input G0 J := input_of_words G0 J (fun i x h => writeI_get _ _ i x h)
  have Jt : J (-1) = 0 := writeI_get _ _ 0 0 (words_tag G0)
  have Jn : J (-2) = (n : ℤ) := writeI_get _ _ 1 _ (words_n G0)
  have Js : J (-3) = (start G0 0 : ℤ) := by
    have := writeI_get (initState [] []).integerMemory (words G0) 2 _ (words_start G0 0 (by first | decide | omega))
    exact this
  set r0 : ℕ → ℝ := fun _ => 0
  set p0 : ℕ → ℤ := fun _ => 0 with hp0
  change ∃ t : State, Steps (mk 0 r0 p0 J R 0) t ∧ Inv I 0 t
  have s1 := go_pset (pc := 0) (r := r0) (p := p0) (I := J) (R := R) (w := 0) (q := 1) (c := 1)
    (by rfl) (Steps.refl _)
  set a1 := Function.update p0 1 (1 : ℤ) with ha1
  have s2 := go_pset (pc := 1) (r := r0) (p := a1) (I := J) (R := R) (w := 0 + 1)
    (q := 7) (c := -1) (by rfl) (Steps.refl _)
  set a2 := Function.update a1 7 (-1 : ℤ) with ha2
  have s3 := go_ld (pc := 2) (r := r0) (p := a2) (I := J) (R := R) (w := 0 + 1 + 1)
    (d := 7) (a := 7) (by rfl) (Steps.refl _)
  rw [show J (a2 7) = 0 by rw [ha2, Function.update_self, Jt]] at s3
  set a3 := Function.update a2 7 (0 : ℤ) with ha3
  have s4 := go_jle_no (pc := 3) (r := r0) (p := a3) (I := J) (R := R) (w := 0 + 1 + 1 + 1)
    (q := 1) (q' := 7) (tg := 32) (by rfl) (by simp [ha3, ha2, ha1]) (Steps.refl _)
  have s5 := go_pset (pc := 4) (r := r0) (p := a3) (I := J) (R := R)
    (w := 0 + 1 + 1 + 1 + 1) (q := 7) (c := -2) (by rfl) (Steps.refl _)
  set a4 := Function.update a3 7 (-2 : ℤ) with ha4
  have s6 := go_ld (pc := 5) (r := r0) (p := a4) (I := J) (R := R)
    (w := 0 + 1 + 1 + 1 + 1 + 1) (d := 2) (a := 7) (by rfl) (Steps.refl _)
  rw [show J (a4 7) = (n : ℤ) by rw [ha4, Function.update_self, Jn]] at s6
  set a5 := Function.update a4 2 (n : ℤ) with ha5
  have a51 : a5 1 = 1 := by
    rw [ha5, Function.update_of_ne (by first | decide | omega), ha4, Function.update_of_ne (by first | decide | omega), ha3,
      Function.update_of_ne (by first | decide | omega), ha2, Function.update_of_ne (by first | decide | omega), ha1,
      Function.update_self]
  have a50 : a5 0 = 0 := by
    simp [ha5, ha4, ha3, ha2, ha1, hp0]
  have a52 : a5 2 = (n : ℤ) := by rw [ha5, Function.update_self]
  have s7 := go_jle_no (pc := 6) (r := r0) (p := a5) (I := J) (R := R)
    (w := 0 + 1 + 1 + 1 + 1 + 1 + 1) (q := 2) (q' := 1) (tg := 408) (by rfl)
    (by rw [a51, a52]; omega) (Steps.refl _)
  obtain ⟨b1, prb1, s8⟩ := storeS_spec (pc := 7) (r := r0) (p := a5) (I := J) (R := R)
    (w := 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (s := 2) (j := 0) (CodeAt.of_drop (by rfl)) (by first | decide | omega)
  rw [a52] at s8
  set J1 := Function.update J ((16 * 0 : ℕ) : ℤ) (n : ℤ) with hJ1
  have s9 := go_pset (pc := 9) (r := r0) (p := b1) (I := J1) (R := R)
    (w := 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2) (q := 7) (c := -3) (by rfl) (Steps.refl _)
  set b2 := Function.update b1 7 (-3 : ℤ) with hb2
  have s10 := go_ld (pc := 10) (r := r0) (p := b2) (I := J1) (R := R)
    (w := 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1) (d := 3) (a := 7) (by rfl) (Steps.refl _)
  have J1neg : ∀ a : ℤ, a < 0 → J1 a = J a := fun a ha => by
    rw [hJ1, Function.update_of_ne (by first | decide | omega)]
  rw [show J1 (b2 7) = (start G0 0 : ℤ) by
    rw [hb2, Function.update_self, J1neg _ (by first | decide | omega), Js]] at s10
  set b3 := Function.update b2 3 (start G0 0 : ℤ) with hb3
  obtain ⟨b4, prb4, s11⟩ := storeS_spec (pc := 11) (r := r0) (p := b3) (I := J1) (R := R)
    (w := 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1) (s := 3) (j := 1) (CodeAt.of_drop (by rfl))
    (by first | decide | omega)
  rw [show b3 3 = (start G0 0 : ℤ) by rw [hb3, Function.update_self]] at s11
  set J2 := Function.update J1 ((16 * 1 : ℕ) : ℤ) (start G0 0 : ℤ) with hJ2
  have J2neg : ∀ a : ℤ, a < 0 → J2 a = J a := fun a ha => by
    rw [hJ2, Function.update_of_ne (by first | decide | omega), J1neg a ha]
  have b40 : b4 0 = 0 := by
    rw [prb4 0 (by first | decide | omega), hb3, Function.update_of_ne (by first | decide | omega), hb2,
      Function.update_of_ne (by first | decide | omega), prb1 0 (by first | decide | omega), a50]
  have b41 : b4 1 = 1 := by
    rw [prb4 1 (by first | decide | omega), hb3, Function.update_of_ne (by first | decide | omega), hb2,
      Function.update_of_ne (by first | decide | omega), prb1 1 (by first | decide | omega), a51]
  have b42 : b4 2 = (n : ℤ) := by
    rw [prb4 2 (by first | decide | omega), hb3, Function.update_of_ne (by first | decide | omega), hb2,
      Function.update_of_ne (by first | decide | omega), prb1 2 (by first | decide | omega), a52]
  -- the start of the last block
  set V : Fin n := ⟨n - 1, by omega⟩ with hV
  set sl : ℤ := (start G0 (n - 1) : ℤ) with hsl
  have t1 := go_sub (pc := 13) (r := r0) (p := b4) (I := J2) (R := R)
    (w := 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 2) (d := 7) (a := 0) (b := 2) (by rfl)
    (Steps.refl _)
  rw [b40, b42] at t1
  set c1 := Function.update b4 7 (0 - (n : ℤ)) with hc1
  have t2 := go_pset (pc := 14) (r := r0) (p := c1) (I := J2) (R := R)
    (w := 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1) (q := 8) (c := 2) (by rfl)
    (Steps.refl _)
  set c2 := Function.update c1 8 (2 : ℤ) with hc2
  have t3 := go_sub (pc := 15) (r := r0) (p := c2) (I := J2) (R := R)
    (w := 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1) (d := 7) (a := 7) (b := 8)
    (by rfl) (Steps.refl _)
  have c27 : c2 7 = 0 - (n : ℤ) := by
    rw [hc2, Function.update_of_ne (by first | decide | omega), hc1, Function.update_self]
  have c28 : c2 8 = 2 := by rw [hc2, Function.update_self]
  rw [c27, c28] at t3
  set c3 := Function.update c2 7 (0 - (n : ℤ) - 2) with hc3
  have t4 := go_ld (pc := 16) (r := r0) (p := c3) (I := J2) (R := R)
    (w := 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1) (d := 3) (a := 7) (by rfl)
    (Steps.refl _)
  have hlast : J2 (c3 7) = sl := by
    rw [hc3, Function.update_self, J2neg _ (by first | decide | omega),
      show (0 - (n : ℤ) - 2) = -3 - ((n - 1 : ℕ) : ℤ) by omega]
    exact Jin.strt (n - 1) (by first | decide | omega) (by first | decide | omega)
  rw [hlast] at t4
  set c4 := Function.update c3 3 sl with hc4
  have t5 := go_sub (pc := 17) (r := r0) (p := c4) (I := J2) (R := R)
    (w := 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1 + 1) (d := 7) (a := 0)
    (b := 3) (by rfl) (Steps.refl _)
  have c40 : c4 0 = 0 := by
    rw [hc4, Function.update_of_ne (by first | decide | omega), hc3, Function.update_of_ne (by first | decide | omega), hc2,
      Function.update_of_ne (by first | decide | omega), hc1, Function.update_of_ne (by first | decide | omega), b40]
  have c41 : c4 1 = 1 := by
    rw [hc4, Function.update_of_ne (by first | decide | omega), hc3, Function.update_of_ne (by first | decide | omega), hc2,
      Function.update_of_ne (by first | decide | omega), hc1, Function.update_of_ne (by first | decide | omega), b41]
  have c43 : c4 3 = sl := by rw [hc4, Function.update_self]
  rw [c40, c43] at t5
  set d1 := Function.update c4 7 (0 - sl) with hd1
  have t6 := go_sub (pc := 18) (r := r0) (p := d1) (I := J2) (R := R)
    (w := 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1) (d := 7) (a := 7)
    (b := 1) (by rfl) (Steps.refl _)
  have d17 : d1 7 = 0 - sl := by rw [hd1, Function.update_self]
  have d11 : d1 1 = 1 := by rw [hd1, Function.update_of_ne (by first | decide | omega), c41]
  rw [d17, d11] at t6
  set d2 := Function.update d1 7 (0 - sl - 1) with hd2
  have t7 := go_ld (pc := 19) (r := r0) (p := d2) (I := J2) (R := R)
    (w := 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1) (d := 4)
    (a := 7) (by rfl) (Steps.refl _)
  have hsN : 2 + n ≤ start G0 (n - 1) := by simp [start]
  have hdeg : J2 (d2 7) = (od G0 V : ℤ) := by
    rw [hd2, Function.update_self, J2neg _ (by first | decide | omega), show 0 - sl - 1 = -1 - sl by ring]
    exact Jin.deg V
  rw [hdeg] at t7
  set d3 := Function.update d2 4 (od G0 V : ℤ) with hd3
  have t8 := go_sub (pc := 20) (r := r0) (p := d3) (I := J2) (R := R)
    (w := 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (d := 7)
    (a := 7) (b := 4) (by rfl) (Steps.refl _)
  have d37 : d3 7 = 0 - sl - 1 := by
    rw [hd3, Function.update_of_ne (by first | decide | omega), hd2, Function.update_self]
  have d34 : d3 4 = (od G0 V : ℤ) := by rw [hd3, Function.update_self]
  rw [d37, d34] at t8
  set d4 := Function.update d3 7 (0 - sl - 1 - (od G0 V : ℤ)) with hd4
  have t9 := go_sub (pc := 21) (r := r0) (p := d4) (I := J2) (R := R)
    (w := 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (d := 7)
    (a := 7) (b := 1) (by rfl) (Steps.refl _)
  have d47 : d4 7 = 0 - sl - 1 - (od G0 V : ℤ) := by rw [hd4, Function.update_self]
  have d41 : d4 1 = 1 := by
    rw [hd4, Function.update_of_ne (by first | decide | omega), hd3, Function.update_of_ne (by first | decide | omega), hd2,
      Function.update_of_ne (by first | decide | omega), d11]
  rw [d47, d41] at t9
  set d5 := Function.update d4 7 (0 - sl - 1 - (od G0 V : ℤ) - 1) with hd5
  have t10 := go_ld (pc := 22) (r := r0) (p := d5) (I := J2) (R := R)
    (w := 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)
    (d := 5) (a := 7) (by rfl) (Steps.refl _)
  have hindeg : J2 (d5 7) = (idg G0 V : ℤ) := by
    rw [hd5, Function.update_self, J2neg _ (by first | decide | omega),
      show 0 - sl - 1 - (od G0 V : ℤ) - 1 = -2 - sl - (od G0 V : ℤ) by ring]
    exact Jin.ideg V
  rw [hindeg] at t10
  set d6 := Function.update d5 5 (idg G0 V : ℤ) with hd6
  have d6get : ∀ j, j ≠ 5 → j ≠ 7 → j ≠ 4 → d6 j = c4 j := fun j j5 j7 j4 => by
    rw [hd6, Function.update_of_ne j5, hd5, Function.update_of_ne j7, hd4,
      Function.update_of_ne j7, hd3, Function.update_of_ne j4, hd2, Function.update_of_ne j7,
      hd1, Function.update_of_ne j7]
  have d62 : d6 2 = (n : ℤ) := by
    rw [d6get 2 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), hc4, Function.update_of_ne (by first | decide | omega), hc3,
      Function.update_of_ne (by first | decide | omega), hc2, Function.update_of_ne (by first | decide | omega), hc1,
      Function.update_of_ne (by first | decide | omega), b42]
  have d63 : d6 3 = sl := by rw [d6get 3 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), c43]
  have d64 : d6 4 = (od G0 V : ℤ) := by
    rw [hd6, Function.update_of_ne (by first | decide | omega), hd5, Function.update_of_ne (by first | decide | omega), hd4,
      Function.update_of_ne (by first | decide | omega), d34]
  have d65 : d6 5 = (idg G0 V : ℤ) := by rw [hd6, Function.update_self]
  -- D = 5n - (s + d + e)
  have u1 := go_add (pc := 23) (r := r0) (p := d6) (I := J2) (R := R)
    (w := 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)
    (d := 9) (a := 2) (b := 2) (by rfl) (Steps.refl _)
  rw [d62] at u1
  set e1 := Function.update d6 9 ((n : ℤ) + n) with he1
  have u2 := go_add (pc := 24) (r := r0) (p := e1) (I := J2) (R := R)
    (w := 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
      + 1) (d := 9) (a := 9) (b := 9) (by rfl) (Steps.refl _)
  rw [show e1 9 = (n : ℤ) + n by rw [he1, Function.update_self]] at u2
  set e2 := Function.update e1 9 ((n : ℤ) + n + ((n : ℤ) + n)) with he2
  have u3 := go_add (pc := 25) (r := r0) (p := e2) (I := J2) (R := R)
    (w := 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
      + 1 + 1) (d := 9) (a := 9) (b := 2) (by rfl) (Steps.refl _)
  rw [show e2 9 = (n : ℤ) + n + ((n : ℤ) + n) by rw [he2, Function.update_self],
    show e2 2 = (n : ℤ) by
      rw [he2, Function.update_of_ne (by first | decide | omega), he1, Function.update_of_ne (by first | decide | omega), d62]] at u3
  set e3 := Function.update e2 9 ((n : ℤ) + n + ((n : ℤ) + n) + n) with he3
  have e3get : ∀ j, j ≠ 9 → e3 j = d6 j := fun j j9 => by
    rw [he3, Function.update_of_ne j9, he2, Function.update_of_ne j9, he1,
      Function.update_of_ne j9]
  have u4 := go_sub (pc := 26) (r := r0) (p := e3) (I := J2) (R := R)
    (w := 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
      + 1 + 1 + 1) (d := 9) (a := 9) (b := 3) (by rfl) (Steps.refl _)
  rw [show e3 9 = (n : ℤ) + n + ((n : ℤ) + n) + n by rw [he3, Function.update_self],
    show e3 3 = sl by rw [e3get 3 (by first | decide | omega), d63]] at u4
  set e4 := Function.update e3 9 ((n : ℤ) + n + ((n : ℤ) + n) + n - sl) with he4
  have u5 := go_sub (pc := 27) (r := r0) (p := e4) (I := J2) (R := R)
    (w := 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
      + 1 + 1 + 1 + 1) (d := 9) (a := 9) (b := 4) (by rfl) (Steps.refl _)
  rw [show e4 9 = (n : ℤ) + n + ((n : ℤ) + n) + n - sl by rw [he4, Function.update_self],
    show e4 4 = (od G0 V : ℤ) by
      rw [he4, Function.update_of_ne (by first | decide | omega), e3get 4 (by first | decide | omega), d64]] at u5
  set e5 := Function.update e4 9 ((n : ℤ) + n + ((n : ℤ) + n) + n - sl - (od G0 V : ℤ)) with he5
  have u6 := go_sub (pc := 28) (r := r0) (p := e5) (I := J2) (R := R)
    (w := 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
      + 1 + 1 + 1 + 1 + 1) (d := 9) (a := 9) (b := 5) (by rfl) (Steps.refl _)
  rw [show e5 9 = (n : ℤ) + n + ((n : ℤ) + n) + n - sl - (od G0 V : ℤ) by
      rw [he5, Function.update_self],
    show e5 5 = (idg G0 V : ℤ) by
      rw [he5, Function.update_of_ne (by first | decide | omega), he4, Function.update_of_ne (by first | decide | omega),
        e3get 5 (by first | decide | omega), d65]] at u6
  set e6 := Function.update e5 9
    ((n : ℤ) + n + ((n : ℤ) + n) + n - sl - (od G0 V : ℤ) - (idg G0 V : ℤ)) with he6
  have hD : (n : ℤ) + n + ((n : ℤ) + n) + n - sl - (od G0 V : ℤ) - (idg G0 V : ℤ) =
      2 * ((n : ℤ) - (I.G₀.edges.card + 0 : ℕ)) := by
    have := last_block G0 (show 0 < n by omega)
    rw [← hV] at this
    rw [hsl, ← hG0]
    push_cast
    omega
  have e69 : e6 9 = 2 * ((n : ℤ) - (I.G₀.edges.card + 0 : ℕ)) := by
    rw [he6, Function.update_self, hD]
  obtain ⟨f1, prf1, u7⟩ := storeS_spec (pc := 29) (r := r0) (p := e6) (I := J2) (R := R)
    (w := 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
      + 1 + 1 + 1 + 1 + 1 + 1) (s := 9) (j := 2) (CodeAt.of_drop (by rfl)) (by first | decide | omega)
  rw [e69] at u7
  set J3 := Function.update J2 ((16 * 2 : ℕ) : ℤ)
    (2 * ((n : ℤ) - (I.G₀.edges.card + 0 : ℕ))) with hJ3
  have u8 := go_jle_yes (pc := 31) (r := r0) (p := f1) (I := J3) (R := R)
    (w := 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
      + 1 + 1 + 1 + 1 + 1 + 1 + 2) (q := 0) (q' := 0) (tg := 61) (by rfl) le_rfl (Steps.refl _)
  have sA := (((((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans
    s8).trans s9).trans s10).trans s11
  have sB := (((((((((t1.trans t2).trans t3).trans t4).trans t5).trans t6).trans t7).trans
    t8).trans t9).trans t10)
  have sC := (((((((u1.trans u2).trans u3).trans u4).trans u5).trans u6).trans u7).trans u8)
  have sAll := (sA.trans sB).trans sC
  have fget : ∀ j, j < 14 → j ≠ 9 → f1 j = d6 j := fun j hj j9 => by
    rw [prf1 j hj, he6, Function.update_of_ne j9, he5, Function.update_of_ne j9, he4,
      Function.update_of_ne j9, e3get j j9]
  have f0 : f1 0 = 0 := by
    rw [fget 0 (by first | decide | omega) (by first | decide | omega), d6get 0 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), c40]
  have f11 : f1 1 = 1 := by
    rw [fget 1 (by first | decide | omega) (by first | decide | omega), d6get 1 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega), c41]
  have J3other : ∀ a : ℤ, 0 ≤ a → a ≠ 0 → a ≠ 16 → a ≠ 32 → J3 a = 0 := by
    intro a h0 h1 h2 h3
    rw [hJ3, Function.update_of_ne (by simpa using h3), hJ2,
      Function.update_of_ne (by simpa using h2), hJ1, Function.update_of_ne (by simpa using h1),
      hz a h0]
  have J3neg : ∀ a : ℤ, a < 0 → J3 a = J a := fun a ha => by
    rw [hJ3, Function.update_of_ne (by first | decide | omega), J2neg a ha]
  have hpairs : pairs I 0 = [] := by simp [pairs]
  have C : Com n J3 (pairs I 0) (2 * ((n : ℤ) - (I.G₀.edges.card + 0 : ℕ))) := by
    rw [hpairs]
    refine { N := ?_, D := ?_, T := ?_, queue := ?_, bound := by simp }
    · rw [hJ3, Function.update_of_ne (by norm_num), hJ2, Function.update_of_ne (by norm_num),
        hJ1, show ((16 * 0 : ℕ) : ℤ) = 0 by norm_num, Function.update_self]
    · rw [hJ3, show ((16 * 2 : ℕ) : ℤ) = 32 by norm_num, Function.update_self]
    · rw [J3other 80 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)]; simp
    · intro k f hk; simp at hk
  have A : PhaseA I.G₀ J3 := by
    refine { L := ?_, H := ?_, zero := ?_, input := ?_, s0 := ?_ }
    · exact J3other 48 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
    · exact J3other 64 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
    · intro a h0 h3 h9
      exact J3other a h0 (by first | decide | omega) (by first | decide | omega) (by first | decide | omega)
    · rw [← hG0]
      exact Jin.congr (fun a ha => J3neg a (by first | decide | omega))
    · rw [hJ3, Function.update_of_ne (by norm_num), hJ2,
        show ((16 * 1 : ℕ) : ℤ) = 16 by norm_num, Function.update_self]
  obtain ⟨t, st, inv, _⟩ := finishA (r := r0) (R := R) I hv hn 0 (by first | decide | omega) f1 J3
    (0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1 + 1 + 2 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1
      + 1 + 1 + 1 + 1 + 1 + 1 + 2 + 1) f0 f11 C A (by first | decide | omega)
  exact ⟨t, sAll.trans st, inv⟩

end IncApproxVC.Dev.C73

namespace IncApproxVC.Oblivious

open PNormReg IncApproxVC.Dev.C73

theorem chk_claim_7_3 :
    ∃ C : ℝ, 0 < C ∧ ∃ P : PNormReg.Program, PNormReg.Admissible P ∧ CoinFree P ∧
      ∀ n : ℕ, ∀ I : IncInstance n, I.Valid →
        let T : ℝ := C * (I.finalEdgeCount : ℝ) * (1 + Real.log I.finalEdgeCount) ^ C + C
        let mops := insertionOps [0, (n : ℤ)] [] I
        (∀ i, i ≤ I.ins.length → (runOps P noCoins ⌊T⌋₊ mops (i + 1)).halted = true) ∧
        ((runOps P noCoins ⌊T⌋₊ mops (I.ins.length + 1)).work : ℝ) ≤ T ∧
        ∀ i, 1 ≤ i → i ≤ I.ins.length →
          ((runOps P noCoins ⌊T⌋₊ mops (i + 1)).core.mem (-1) = 1 ∧
              (I.graphAfter i).IsStronglyConnected) ∨
            ((runOps P noCoins ⌊T⌋₊ mops (i + 1)).core.mem (-1) = 0 ∧
              ¬ (I.graphAfter i).IsStronglyConnected) := by
  refine ⟨1000, by norm_num, prog, admissible_prog, coinFree_prog, fun n I hv => ?_⟩
  intro T mops
  set M := I.finalEdgeCount with hM
  have hMd : M = I.G₀.edges.card + I.ins.length := rfl
  have hT : (500 * M + 200 : ℝ) ≤ T := by
    show (500 * M + 200 : ℝ) ≤ 1000 * (M : ℝ) * (1 + Real.log M) ^ (1000 : ℝ) + 1000
    have h1 : (1 : ℝ) ≤ (1 + Real.log M) ^ (1000 : ℝ) := by
      refine Real.one_le_rpow ?_ (by norm_num)
      have := Real.log_natCast_nonneg M
      linarith
    have h2 : (1000 * (M : ℝ)) * 1 ≤ 1000 * (M : ℝ) * (1 + Real.log M) ^ (1000 : ℝ) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have : (0 : ℝ) ≤ M := by positivity
    linarith
  set fuel := ⌊T⌋₊ with hfuel
  have hfl : 500 * M + 200 ≤ fuel := by
    refine Nat.le_floor ?_
    exact_mod_cast hT
  have hwT : ∀ w : ℕ, w ≤ 500 * M + 200 → (w : ℝ) ≤ T := by
    intro w hw
    have : (w : ℝ) ≤ (500 * M + 200 : ℝ) := by exact_mod_cast hw
    exact this.trans hT
  have hops : mops = (words I.G₀, []) :: I.ins.map (fun e => (insertWords e, [])) := rfl
  have run1 : runOps prog noCoins fuel mops 1 =
      PNormReg.run prog (load (initState [] []) (words I.G₀) []) noCoins fuel := by
    rw [hops]; rfl
  have runS : ∀ i (hi : i < I.ins.length), runOps prog noCoins fuel mops (i + 1 + 1) =
      PNormReg.run prog (load (runOps prog noCoins fuel mops (i + 1)) (insertWords (I.ins[i])) [])
        noCoins fuel := by
    intro i hi
    unfold runOps
    rw [List.take_succ_eq_append_getElem (show i + 1 < mops.length by rw [hops]; simpa using hi),
      List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have : mops[i + 1]'(by rw [hops]; simpa using hi) = (insertWords (I.ins[i]), []) := by
      simp [hops]
    rw [this]
  by_cases hn : 2 ≤ n
  swap
  · have hl : I.ins.length = 0 := by
      by_contra h
      have h0 : 0 < I.ins.length := by omega
      have := (hv.2 0 h0).1
      have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 (by first | decide | omega)
      exact (hv.2 0 h0).1 (Subsingleton.elim _ _)
    obtain ⟨t, st, h1, h2⟩ := halts_small (n := n) (by first | decide | omega) I.G₀
    have e : runOps prog noCoins fuel mops 1 = t := by
      rw [run1]; exact run_eq st h1 (by first | decide | omega)
    refine ⟨fun i hi => ?_, ?_, fun i h1i hi => by omega⟩
    · have : i = 0 := by omega
      subst this
      rw [e]; exact h1
    · rw [hl, e]
      exact hwT _ (by first | decide | omega)
  · have bound : ∀ i ≤ I.ins.length, ∀ t : State, Inv I i t → t.work ≤ 500 * M + 200 := by
      intro i hi t h
      rcases h.phase with A | ⟨Q, F, G, B⟩
      · have := A.work
        have := A.small
        omega
      · have := B.work
        have := B.len
        have := B.big
        omega
    have all : ∀ i, i ≤ I.ins.length → Inv I i (runOps prog noCoins fuel mops (i + 1)) ∧
        (1 ≤ i → Ans I i (runOps prog noCoins fuel mops (i + 1))) := by
      intro i
      induction i with
      | zero =>
        intro _
        obtain ⟨t, st, inv⟩ := initOp I hv hn
        have := bound 0 (by first | decide | omega) t inv
        have e : runOps prog noCoins fuel mops 1 = t := by
          rw [run1]; exact run_eq st inv.halted (by first | decide | omega)
        rw [e]
        exact ⟨inv, fun h => by omega⟩
      | succ i ih =>
        intro hi
        have hi' : i < I.ins.length := by omega
        obtain ⟨t, st, inv, ans⟩ := insertOp I hv hn i hi' _ (ih (by first | decide | omega)).1
        have := bound (i + 1) hi t inv
        have e : runOps prog noCoins fuel mops (i + 1 + 1) = t := by
          rw [runS i hi']; exact run_eq st inv.halted (by first | decide | omega)
        rw [e]
        exact ⟨inv, fun _ => ans⟩
    refine ⟨fun i hi => (all i hi).1.halted, ?_, fun i h1i hi => (all i hi).2 h1i⟩
    exact hwT _ (bound _ le_rfl _ (all _ le_rfl).1)

end IncApproxVC.Oblivious
end

theorem solution : type_of% @IncApproxVC.Oblivious.chk_claim_7_3 := @IncApproxVC.Oblivious.chk_claim_7_3
