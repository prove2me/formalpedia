-- Prove2me | Definitions.hex_5b.hex_54.Def_TFIMPhaseDiagram_Classical_M11L_G_SBMB
-- name    : TFIMPhaseDiagram_Classical_M11L_G_SBMB
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T23:00:01.242949+00:00
-- url     : https://prove2.me/theorems/5b545238-dd1a-532d-a58a-358dae7d26ea
-- title:
--   Theorem 11 program verification, module G_SBMB
-- statement:
--   Library module `G_SBMB` of the machine-checked verification of the real-RAM program behind Theorem 11 (computational phase diagram of the transverse-field Ising model): the Proposition 15 cycle sampler, the main program, Hoare-style step-exact specifications of its blocks and loops, the law of the block-Glauber chain it runs, and the probabilistic accuracy analysis. The module consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   A computational phase diagram for the transverse field Ising model, Theorem 11 (proof, pp. 10-11), Propositions 8, 15, 16 and Theorem 12

import Definitions.hex_9e.hex_67.Def_TFIMPhaseDiagram_Classical_M11L_G_SB0b
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.S15P
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15
attribute [local instance] Classical.propDecidable

def Agree (P : RAMProgram) : Prop := ∀ k, 2 ≤ k → k < 433 → P[k]? = prog[k]?

lemma getP {P : RAMProgram} (hP : Agree P) {k : ℕ} {ins : RAMInstruction} (h : prog[k]? = some ins)
    (h2 : 2 ≤ k := by decide) (h3 : k < 433 := by decide) : P[k]? = some ins := by
  rw [hP k h2 h3]; exact h

lemma bodyP {P : RAMProgram} (hP : Agree P) (A is B : List RAMInstruction) (hsplit : prog = A ++ (is ++ B))
    (a : ℕ) (hA : A.length = a) (h2 : 2 ≤ a) (h3 : a + is.length ≤ 433) :
    (P.drop a).take is.length = is := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_take, List.getElem?_drop]
  split_ifs with hj
  · rw [hP (a + j) (by omega) (by omega), ← hA, get_split prog A is B hsplit j hj]
  · exact (List.getElem?_eq_none (by omega)).symm

lemma runP {P : RAMProgram} (hP : Agree P) (ω : Tape) (A is B : List RAMInstruction)
    (hsplit : prog = A ++ (is ++ B)) (hstr : ∀ ins ∈ is, straight ins) (m : ℕ) (hl : is.length = m)
    (a : ℕ) (hA : A.length = a) (h2 : 2 ≤ a) (h3 : a + m ≤ 433) (t : ℕ) (s : State) (n : ℕ)
    (hs : s.pc = a) :
    exec P ω t s (m + n) = exec P ω (t + m) (runList is ω t s) n := by
  subst hl
  rw [exec_add, exec_block P ω a is (bodyP hP A is B hsplit a hA h2 h3) hstr t s hs]

section PhaseH
variable {M : ℕ}

def tagN : CycleParameters M → ℕ
  | .ordinary _ => 0
  | .parity _ _ => 1

lemma Lof_ge (K : CycleParameters M) (hM : 3 ≤ M) : 10 ≤ Lof K := by
  cases K <;> simp [Lof] <;> omega

structure HdrN (M : ℕ) (K : CycleParameters M) (hb : ℕ) (N : ℕ → ℕ) : Prop where
  n0 : N 0 = M
  n1 : N 1 = tagN K
  n2 : N 2 = 1
  n3 : N 3 = 0
  n4 : N 4 = Lof K
  n5 : N 5 = hb
  n6 : N 6 = hb + Lof K
  n7 : N 7 = F0of K
  n13 : N 13 = 9
  n14 : N 14 = hb + Lof K + 9 * M + 9
  n16 : N 16 = 2
  n17 : N 17 = 3
  n18 : N 18 = 4
  n19 : N 19 = 5
  n20 : N 20 = 6
  n21 : N 21 = 7
  n22 : N 22 = 8

set_option maxHeartbeats 4000000 in
lemma phaseH {P : RAMProgram} (hP : Agree P) (K : CycleParameters M) (w : Fin M → Field) (hM : 3 ≤ M)
    (ω : Tape) (t0 : ℕ) (s0 : State) (hb : ℕ) (hb10 : 10 ≤ hb) (hpc : s0.pc = 2) (h24 : s0.N 24 = hb)
    (hinp : ∀ i < Lof K, s0.R (hb + i) = (cycleInput K w).getD i 0) :
    let s := exec P ω t0 s0 32
    s.pc = 38 ∧ HdrN M K hb s.N ∧ (∀ x, 1 ≤ x → s.R x = s0.R x) ∧ (∀ r, 24 ≤ r → s.N r = s0.N r) := by
  intro s
  have hL := Lof_ge K hM
  have hR0 : s0.R hb = M := by have := hinp 0 (by omega); rw [Nat.add_zero] at this; rw [this, inp_0]
  have hR1 : s0.R (hb + 1) = tagOf K := by rw [hinp 1 (by omega), inp_1]
  have hfl0 : ⌊(M:ℝ)⌋₊ = M := Nat.floor_natCast M
  have hfl1 : ⌊tagOf K⌋₊ = tagN K := by cases K <;> simp [tagOf, tagN]
  have hne : hb + 1 ≠ 0 := by omega
  have e : s = exec P ω t0 s0 (15 + 17) := rfl
  rw [runP hP ω _ _ _ split_hdr0 str_hdr0 15 len_hdr0 2 prelen_hdr0 le_rfl (by norm_num) t0 s0 17 hpc] at e
  set s1 := runList b_hdr0 ω t0 s0 with hs1
  have hs1pc : s1.pc = 17 := by rw [hs1, runList_pc ω _ _ _ str_hdr0, len_hdr0, hpc]
  have hs1R : s1.R = Function.update s0.R 0 (tagOf K) := by
    rw [hs1]; simp only [b_hdr0, runList, stepI]
    simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false, h24, hne,
      hR1, Function.update_idem]
  have hs1N : s1.N = fun r => if r = 22 then 8 else if r = 21 then 7 else if r = 20 then 6 else
      if r = 19 then 5 else if r = 18 then 4 else if r = 17 then 3 else if r = 16 then 2 else
      if r = 13 then 9 else if r = 1 then tagN K else if r = 9 then hb + 1 else if r = 0 then M else
      if r = 3 then 0 else if r = 2 then 1 else s0.N r := by
    rw [hs1]; simp only [b_hdr0, runList, stepI]
    funext r
    simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false, h24, hne,
      hR0, hR1, hfl0, hfl1]
  have hfr : ∀ r, 24 ≤ r → s1.N r = s0.N r := by
    intro r hr; rw [hs1N]; simp only; repeat rw [if_neg (by omega)]
  cases K with
  | ordinary k =>
    have hlt : s1.N 1 < s1.N 2 := by rw [hs1N]; simp [tagN]
    rw [show (17:ℕ) = 1 + 16 from rfl, exec_add, exec_one,
      step_nblt P ω _ s1 1 2 22 (by rw [hs1pc]; exact getP hP get_hdr1), if_pos hlt] at e
    rw [runP hP ω _ _ _ split_hdrOrd0 str_hdrOrd0 4 len_hdrOrd0 22 prelen_hdrOrd0 (by norm_num) (by norm_num)
      _ _ 12 rfl] at e
    rw [show (12:ℕ) = 12 + 0 from rfl, runP hP ω _ _ _ split_hdrCommon0 str_hdrCommon0 12 len_hdrCommon0 26
      prelen_hdrCommon0 (by norm_num) (by norm_num) _ _ 0
      (by rw [runList_pc ω _ _ _ str_hdrOrd0, len_hdrOrd0])] at e
    rw [exec_zero] at e
    rw [e]
    simp only [b_hdrOrd0, b_hdrCommon0, runList, stepI]
    refine ⟨trivial, ?_, ?_, ?_⟩
    · constructor <;> simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false, hs1N] <;>
        (try simp only [Lof, F0of, tagN]) <;> (first | omega | rfl)
    · intro x hx; rw [hs1R, Function.update_apply, if_neg (by omega)]
    · intro r hr
      simp only [Function.update_apply]
      repeat rw [if_neg (by omega)]
      exact hfr r hr
  | parity η p =>
    have hlt : ¬ s1.N 1 < s1.N 2 := by rw [hs1N]; simp [tagN]
    rw [show (17:ℕ) = 1 + 16 from rfl, exec_add, exec_one,
      step_nblt P ω _ s1 1 2 22 (by rw [hs1pc]; exact getP hP get_hdr1), if_neg hlt] at e
    rw [show (16:ℕ) = 3 + 13 from rfl, runP hP ω _ _ _ split_hdrPar0 str_hdrPar0 3 len_hdrPar0 18
      prelen_hdrPar0 (by norm_num) (by norm_num) _ _ 13 (by simp [hs1pc])] at e
    rw [show (13:ℕ) = 1 + 12 from rfl, exec_add, exec_one] at e
    rw [step_jmp P ω _ _ 26 (by rw [runList_pc ω _ _ _ str_hdrPar0, len_hdrPar0]; simp only [hs1pc]; exact getP hP get_hdrPar1)
      (by simp [b_hdrPar0, runList, stepI, hs1N, Function.update_apply])
      (by simp [b_hdrPar0, runList, stepI, hs1N, Function.update_apply])] at e
    rw [show (12:ℕ) = 12 + 0 from rfl, runP hP ω _ _ _ split_hdrCommon0 str_hdrCommon0 12 len_hdrCommon0 26
      prelen_hdrCommon0 (by norm_num) (by norm_num) _ _ 0 rfl] at e
    rw [exec_zero] at e
    rw [e]
    simp only [b_hdrPar0, b_hdrCommon0, runList, stepI]
    refine ⟨trivial, ?_, ?_, ?_⟩
    · constructor <;> simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false, hs1N] <;>
        (try simp only [Lof, F0of, tagN]) <;> (first | omega | rfl)
    · intro x hx; rw [hs1R, Function.update_apply, if_neg (by omega)]
    · intro r hr
      simp only [Function.update_apply]
      repeat rw [if_neg (by omega)]
      exact hfr r hr

end PhaseH

section Phase3
variable {M : ℕ}

def p01 (p : Bool) : ℝ := if p then 1 else 0
def cv (M : ℕ) (η : ℝ) : ℝ :=
  Real.log ((Real.exp (η / M) + Real.exp (0 - η / M)) / (Real.exp (η / M) - Real.exp (0 - η / M))) / 2

structure CC where
  mu : ℝ
  q : ℝ
  as : ℝ
  bs : ℝ
  ad : ℝ
  bd : ℝ

def ccOf : CycleParameters M → CC
  | .ordinary _ => ⟨0, 0, 1, 0, 1, 0⟩
  | .parity η p => if 0 < η then ⟨0, p01 p, 1, 0, 1, 0⟩ else ⟨p01 p, 0, 0, 1, 0, p01 p⟩

def Cof (hb : ℕ) (K : CycleParameters M) : ℕ := hb + Lof K + 9 * M + 9
def XPof (hb : ℕ) (K : CycleParameters M) : ℕ := match K with
  | .ordinary _ => hb + 2
  | .parity _ _ => Cof hb K
def XSof : CycleParameters M → ℕ
  | .ordinary _ => 1
  | .parity _ _ => 0
def Xof (K : CycleParameters M) (j : ℕ) : ℝ := match K with
  | .ordinary k => if h : j < M then k ⟨j, h⟩ else 0
  | .parity η _ => if 0 < η then cv M η else 0

structure Fr (M : ℕ) (K : CycleParameters M) (hb : ℕ) (s0 s : State) : Prop where
  fr : ∀ x, 10 ≤ x → x < hb + Lof K → s.R x = s0.R x
  nfr : ∀ r, 24 ≤ r → s.N r = s0.N r

structure Mem3 (K : CycleParameters M) (w : Fin M → Field) (hb : ℕ) (s0 s : State) : Prop where
  hN : HdrN M K hb s.N
  n11 : s.N 11 = XPof hb K
  n12 : s.N 12 = XSof K
  cp : ∀ i < Lof K, s.R (hb + i) = (cycleInput K w).getD i 0
  c1 : s.R (Cof hb K + 1) = (ccOf K).mu
  c2 : s.R (Cof hb K + 2) = (ccOf K).q
  c3 : s.R (Cof hb K + 3) = (ccOf K).as
  c4 : s.R (Cof hb K + 4) = (ccOf K).bs
  c5 : s.R (Cof hb K + 5) = (ccOf K).ad
  c6 : s.R (Cof hb K + 6) = (ccOf K).bd
  x : ∀ j < M, s.R (XPof hb K + XSof K * j) = Xof K j
  f : Fr M K hb s0 s

structure SPre (K : CycleParameters M) (w : Fin M → Field) (hb ob : ℕ) (s0 : State) : Prop where
  pc : s0.pc = 2
  n24 : s0.N 24 = hb
  n25 : s0.N 25 = ob
  inp : ∀ i < Lof K, s0.R (hb + i) = (cycleInput K w).getD i 0
  ob10 : 10 ≤ ob
  obhb : ob + M ≤ hb

set_option maxHeartbeats 8000000 in
lemma phase3 {P : RAMProgram} (hP : Agree P) (K : CycleParameters M) (w : Fin M → Field) (hM : 3 ≤ M)
    (hv : ValidCycle K w) (ω : Tape) (t0 : ℕ) (s0 : State) (hb ob : ℕ) (hpre : SPre K w hb ob s0) :
    let s := exec P ω t0 s0 70
    s.pc = 144 ∧ Mem3 K w hb s0 s := by
  intro s
  have hb10 : 10 ≤ hb := by have := hpre.ob10; have := hpre.obhb; omega
  obtain ⟨hpc2, hN, hR2, hN2⟩ := phaseH hP K w hM ω t0 s0 hb hb10 hpre.pc hpre.n24 hpre.inp
  set s2 := exec P ω t0 s0 32 with hs2
  have hL := Lof_ge K hM
  have hC : Cof hb K = hb + Lof K + 9 * M + 9 := rfl
  have hcp : ∀ i < Lof K, s2.R (hb + i) = (cycleInput K w).getD i 0 := by
    intro i hi; rw [hR2 _ (by omega)]; exact hpre.inp i hi
  have e : s = exec P ω (t0 + 32) s2 38 := by
    show exec P ω t0 s0 (32 + 38) = _; rw [exec_add]
  have hCs : ∀ c : ℕ, c < 10 → ∀ y, (c = Cof hb K + y ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
  have hCs' : ∀ c : ℕ, c < 10 → ∀ y, (Cof hb K + y = c ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
  cases K with
  | ordinary k =>
    rw [show (38:ℕ) = 1 + (37 + 0) from rfl, exec_add, exec_one,
      step_nblt P ω _ s2 1 2 107 (by rw [hpc2]; exact getP hP get_caseTest0),
      if_pos (by rw [hN.n1, hN.n2]; simp [tagN])] at e
    rw [runP hP ω _ _ _ split_sord0 str_sord0 37 len_sord0 107 prelen_sord0 (by norm_num) (by norm_num)
      _ _ 0 rfl, exec_zero] at e
    rw [e]
    have hLK : Lof (CycleParameters.ordinary k : CycleParameters M) = 3 * M + 2 := rfl
    simp only [b_sord0, runList, stepI]
    refine ⟨trivial, ?_⟩
    constructor
    case hN =>
      constructor <;> simp [Function.update_apply, hN.n0, hN.n1, hN.n2, hN.n3, hN.n4, hN.n5, hN.n6, hN.n7,
        hN.n13, hN.n14, hN.n16, hN.n17, hN.n18, hN.n19, hN.n20, hN.n21, hN.n22]
    case n11 => simp [Function.update_apply, hN.n5, hN.n16]; rfl
    case n12 => simp [Function.update_apply]; rfl
    case f =>
      constructor
      · intro x hx1 hx2
        simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false,
          hN.n14, hN.n2, hN.n16, hN.n17, hN.n18, hN.n19, hN.n20]
        repeat rw [if_neg (by omega)]
        exact hR2 x (by omega)
      · intro r hr; simp only [Function.update_apply]; repeat rw [if_neg (by omega)]
        exact hN2 r hr
    case cp =>
      intro i hi
      simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false,
        hN.n14, hN.n2, hN.n16, hN.n17, hN.n18, hN.n19, hN.n20]
      repeat rw [if_neg (by omega)]
      exact hcp i hi
    case x =>
      intro j hj
      have hx : XPof hb (CycleParameters.ordinary k : CycleParameters M) + XSof (CycleParameters.ordinary k : CycleParameters M) * j = hb + (2 + j) := by
        simp [XPof, XSof]; omega
      rw [hx]
      simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false,
        hN.n14, hN.n2, hN.n16, hN.n17, hN.n18, hN.n19, hN.n20]
      repeat rw [if_neg (by omega)]
      rw [hcp (2 + j) (by omega)]
      have := inp_K k w ⟨j, hj⟩
      simp only at this
      rw [this]
      simp [Xof, hj]
    all_goals simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false, hN.n14,
      hN.n2, hN.n16, hN.n17, hN.n18, hN.n19, hN.n20]
    all_goals try (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
    all_goals first | rfl | simp [ccOf]
  | parity η p =>
    have hLK : Lof (CycleParameters.parity η p : CycleParameters M) = 2 * M + 4 := rfl
    have hη := hv.1
    have hRe2 : s2.R (hb + 2) = η := by rw [hcp 2 (by omega)]; exact (inp_eta η p w).1
    have hRe3 : s2.R (hb + 3) = p01 p := by rw [hcp 3 (by omega)]; exact (inp_eta η p w).2
    rw [show (38:ℕ) = 1 + (5 + 32) from rfl, exec_add, exec_one,
      step_nblt P ω _ s2 1 2 107 (by rw [hpc2]; exact getP hP get_caseTest0),
      if_neg (by rw [hN.n1, hN.n2]; simp [tagN]), hpc2,
      runP hP ω _ _ _ split_parLoad0 str_parLoad0 5 len_parLoad0 39 prelen_parLoad0 (by norm_num) (by norm_num)
        _ _ _ rfl] at e
    set s3 := runList b_parLoad0 ω (t0 + 32 + 1) ⟨38 + 1, s2.R, s2.N⟩ with hs3
    have hs3pc : s3.pc = 44 := by rw [hs3, runList_pc ω _ _ _ str_parLoad0, len_parLoad0]
    have hs3N : s3.N = Function.update (Function.update s2.N 9 (s2.N 5 + s2.N 16)) 9 (s2.N 5 + s2.N 17) := by
      rw [hs3]; simp only [b_parLoad0, runList, stepI]; simp [Function.update_idem]
    have hs3R : ∀ a, a ≠ 0 → a ≠ 1 → a ≠ 2 → s3.R a = s2.R a := by
      intro a h0 h1 h2
      rw [hs3]; simp only [b_parLoad0, runList, stepI]
      simp [Function.update_apply, h0, h1, h2]
    have hs3R1 : s3.R 1 = η := by
      rw [hs3]; simp only [b_parLoad0, runList, stepI]
      simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false, hN.n5, hN.n16]
      exact hRe2
    have hs3R2 : s3.R 2 = p01 p := by
      rw [hs3]; simp only [b_parLoad0, runList, stepI]
      simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false, hN.n5, hN.n17]
      exact hRe3
    have hs3R0 : s3.R 0 = 0 := by
      rw [hs3]; simp only [b_parLoad0, runList, stepI]; simp
    have hN3 : HdrN M (CycleParameters.parity η p) hb s3.N := by
      rw [hs3N]; constructor <;> simp [Function.update_apply, hN.n0, hN.n1, hN.n2, hN.n3, hN.n4, hN.n5, hN.n6,
        hN.n7, hN.n13, hN.n14, hN.n16, hN.n17, hN.n18, hN.n19, hN.n20, hN.n21, hN.n22]
    have hN3fr : ∀ r, 24 ≤ r → s3.N r = s0.N r := by
      intro r hr; rw [hs3N]; simp only [Function.update_apply]; repeat rw [if_neg (by omega)]
      exact hN2 r hr
    by_cases hpos : 0 < η
    · rw [show (32:ℕ) = 1 + (30 + (1 + 0)) from rfl, exec_add, exec_one,
        step_rblt P ω _ s3 0 1 76 (by rw [hs3pc]; exact getP hP get_parTest0),
        if_pos (by rw [hs3R0, hs3R1]; exact hpos),
        runP hP ω _ _ _ split_spos0 str_spos0 30 len_spos0 76 prelen_spos0 (by norm_num) (by norm_num)
          _ _ _ rfl, exec_add, exec_one] at e
      set s4 := runList b_spos0 ω (t0 + 32 + 1 + 5 + 1) ⟨76, s3.R, s3.N⟩ with hs4
      have hs4N : ∀ r, r ≠ 9 → r ≠ 11 → r ≠ 12 → s4.N r = s3.N r := by
        intro r h9 h11 h12
        rw [hs4]; simp only [b_spos0, runList, stepI]
        simp only [Function.update_apply, h9, h11, h12, if_false]
      rw [step_jmp P ω _ _ 144 (by rw [runList_pc ω _ _ _ str_spos0, len_spos0]; exact getP hP (k := 106) get_sposJmp0)
        (by rw [hs4N 3 (by decide) (by decide) (by decide)]; exact hN3.n3)
        (by rw [hs4N 2 (by decide) (by decide) (by decide)]; exact hN3.n2), exec_zero] at e
      rw [e]
      refine ⟨rfl, ?_⟩
      rw [hs4]
      simp (config := {decide := true}) only [b_spos0, runList, stepI, Function.update_apply, ite_true, ite_false,
        hN3.n14, hN3.n2, hN3.n3, hN3.n16, hN3.n17, hN3.n18, hN3.n19, hN3.n20, hN3.n0, hs3R1, hs3R2, Nat.add_assoc,
        hCs 0 (by decide), hCs 1 (by decide), hCs 2 (by decide), hCs 3 (by decide), hCs 4 (by decide), hCs 5 (by decide), hCs 6 (by decide), hCs 7 (by decide), hCs 8 (by decide), hCs 9 (by decide), hCs' 0 (by decide), hCs' 1 (by decide), hCs' 2 (by decide), hCs' 3 (by decide), hCs' 4 (by decide), hCs' 5 (by decide), hCs' 6 (by decide), hCs' 7 (by decide), hCs' 8 (by decide), hCs' 9 (by decide)]
      constructor
      case hN =>
        constructor <;> simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false] <;>
          first | exact hN3.n0 | exact hN3.n1 | exact hN3.n2 | exact hN3.n3 | exact hN3.n4 | exact hN3.n5 |
            exact hN3.n6 | exact hN3.n7 | exact hN3.n13 | exact hN3.n14 | exact hN3.n16 | exact hN3.n17 |
            exact hN3.n18 | exact hN3.n19 | exact hN3.n20 | exact hN3.n21 | exact hN3.n22
      case n11 => simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; show _ = Cof hb _; omega
      case n12 => simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; rfl
      case f =>
        constructor
        · intro x hx1 hx2
          simp only [Function.update_apply]
          (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
          rw [hs3R _ (by omega) (by omega) (by omega)]; exact hR2 x (by omega)
        · intro r hr; simp only [Function.update_apply]; repeat rw [if_neg (by omega)]
          exact hN3fr r hr
      all_goals simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false, Nat.add_assoc, hCs 0 (by decide), hCs 1 (by decide), hCs 2 (by decide), hCs 3 (by decide), hCs 4 (by decide), hCs 5 (by decide), hCs 6 (by decide), hCs 7 (by decide), hCs 8 (by decide), hCs 9 (by decide), hCs' 0 (by decide), hCs' 1 (by decide), hCs' 2 (by decide), hCs' 3 (by decide), hCs' 4 (by decide), hCs' 5 (by decide), hCs' 6 (by decide), hCs' 7 (by decide), hCs' 8 (by decide), hCs' 9 (by decide)]
      all_goals try (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      case cp => intro i hi; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [hs3R _ (by omega) (by omega) (by omega)]; exact hcp i hi
      case x =>
        intro j hj
        have hx : XPof hb (CycleParameters.parity η p : CycleParameters M) + XSof (CycleParameters.parity η p : CycleParameters M) * j = Cof hb (CycleParameters.parity η p : CycleParameters M) := by simp [XPof, XSof]
        rw [hx]; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
        simp [Xof, hpos, cv]
      all_goals first | rfl | simp [ccOf, hpos]
    · rw [show (32:ℕ) = 1 + (30 + (1 + 0)) from rfl, exec_add, exec_one,
        step_rblt P ω _ s3 0 1 76 (by rw [hs3pc]; exact getP hP get_parTest0),
        if_neg (by rw [hs3R0, hs3R1]; exact hpos), hs3pc,
        runP hP ω _ _ _ split_szero0 str_szero0 30 len_szero0 45 prelen_szero0 (by norm_num) (by norm_num)
          _ _ _ rfl, exec_add, exec_one] at e
      set s4 := runList b_szero0 ω (t0 + 32 + 1 + 5 + 1) ⟨44 + 1, s3.R, s3.N⟩ with hs4
      have hs4N : ∀ r, r ≠ 9 → r ≠ 11 → r ≠ 12 → r ≠ 3 → s4.N r = s3.N r := by
        intro r h9 h11 h12 h3
        rw [hs4]; simp only [b_szero0, runList, stepI]
        simp only [Function.update_apply, h9, h11, h12, h3, if_false]
      have hs4N3 : s4.N 3 = 0 := by rw [hs4]; simp only [b_szero0, runList, stepI]; simp
      rw [step_jmp P ω _ _ 144 (by rw [runList_pc ω _ _ _ str_szero0, len_szero0]; exact getP hP (k := 75) get_szeroJmp0)
        hs4N3 (by rw [hs4N 2 (by decide) (by decide) (by decide) (by decide)]; exact hN3.n2), exec_zero] at e
      rw [e]
      refine ⟨rfl, ?_⟩
      rw [hs4]
      simp (config := {decide := true}) only [b_szero0, runList, stepI, Function.update_apply, ite_true, ite_false,
        hN3.n14, hN3.n2, hN3.n3, hN3.n16, hN3.n17, hN3.n18, hN3.n19, hN3.n20, hN3.n0, hs3R1, hs3R2, Nat.add_assoc,
        hCs 0 (by decide), hCs 1 (by decide), hCs 2 (by decide), hCs 3 (by decide), hCs 4 (by decide), hCs 5 (by decide), hCs 6 (by decide), hCs 7 (by decide), hCs 8 (by decide), hCs 9 (by decide), hCs' 0 (by decide), hCs' 1 (by decide), hCs' 2 (by decide), hCs' 3 (by decide), hCs' 4 (by decide), hCs' 5 (by decide), hCs' 6 (by decide), hCs' 7 (by decide), hCs' 8 (by decide), hCs' 9 (by decide)]
      constructor
      case hN =>
        constructor <;> simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false] <;>
          first | rfl | exact hN3.n0 | exact hN3.n1 | exact hN3.n2 | exact hN3.n3 | exact hN3.n4 | exact hN3.n5 |
            exact hN3.n6 | exact hN3.n7 | exact hN3.n13 | exact hN3.n14 | exact hN3.n16 | exact hN3.n17 |
            exact hN3.n18 | exact hN3.n19 | exact hN3.n20 | exact hN3.n21 | exact hN3.n22
      case n11 => simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; show _ = Cof hb _; omega
      case n12 => simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]; rfl
      case f =>
        constructor
        · intro x hx1 hx2
          simp only [Function.update_apply]
          (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
          rw [hs3R _ (by omega) (by omega) (by omega)]; exact hR2 x (by omega)
        · intro r hr; simp only [Function.update_apply]; repeat rw [if_neg (by omega)]
          exact hN3fr r hr
      all_goals simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false, Nat.add_assoc, hCs 0 (by decide), hCs 1 (by decide), hCs 2 (by decide), hCs 3 (by decide), hCs 4 (by decide), hCs 5 (by decide), hCs 6 (by decide), hCs 7 (by decide), hCs 8 (by decide), hCs 9 (by decide), hCs' 0 (by decide), hCs' 1 (by decide), hCs' 2 (by decide), hCs' 3 (by decide), hCs' 4 (by decide), hCs' 5 (by decide), hCs' 6 (by decide), hCs' 7 (by decide), hCs' 8 (by decide), hCs' 9 (by decide)]
      all_goals try (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      case cp => intro i hi; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [hs3R _ (by omega) (by omega) (by omega)]; exact hcp i hi
      case x =>
        intro j hj
        have hx : XPof hb (CycleParameters.parity η p : CycleParameters M) + XSof (CycleParameters.parity η p : CycleParameters M) * j = Cof hb (CycleParameters.parity η p : CycleParameters M) := by simp [XPof, XSof]
        rw [hx]; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
        simp [Xof, hpos]
      all_goals first | rfl | simp [ccOf, hpos]

end Phase3

end TFIMPhaseDiagram.Classical.S15P

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.S15P
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15
attribute [local instance] Classical.propDecidable

section Phase4
variable {M : ℕ}

def wv (w : Fin M → Field) (j : ℕ) : Field := if h : j < M then w ⟨j, h⟩ else .plus

def P0v (f : Field) : ℝ := (1 - ftag f * ftag f) * Real.exp (fval f) + ftag f * (ftag f + 1) / 2
def P1v (f : Field) : ℝ := (1 - ftag f * ftag f) * Real.exp (0 - fval f) + ftag f * (ftag f - 1) / 2
def ESv (K : CycleParameters M) (j : ℕ) : ℝ := (ccOf K).as * Real.exp (Xof K j) + (ccOf K).bs
def EDv (K : CycleParameters M) (j : ℕ) : ℝ := (ccOf K).ad * Real.exp (0 - Xof K j) + (ccOf K).bd

structure BaseN (M : ℕ) (K : CycleParameters M) (hb : ℕ) (N : ℕ → ℕ) : Prop where
  n0 : N 0 = M
  n2 : N 2 = 1
  n3 : N 3 = 0
  n4 : N 4 = Lof K
  n5 : N 5 = hb
  n6 : N 6 = hb + Lof K
  n13 : N 13 = 9
  n14 : N 14 = Cof hb K
  n16 : N 16 = 2
  n17 : N 17 = 3
  n18 : N 18 = 4
  n19 : N 19 = 5
  n20 : N 20 = 6
  n21 : N 21 = 7
  n22 : N 22 = 8

def Aof (hb : ℕ) (K : CycleParameters M) : ℕ := hb + Lof K

structure Inv4 (K : CycleParameters M) (w : Fin M → Field) (hb : ℕ) (s0 : State) (k : ℕ) (s : State) : Prop where
  bN : BaseN M K hb s.N
  n8 : s.N 8 = k
  n7 : s.N 7 = hb + F0of K + 2 * k
  n10 : s.N 10 = Aof hb K + 9 * k
  n11 : s.N 11 = XPof hb K + XSof K * k
  n12 : s.N 12 = XSof K
  r1 : s.R 1 = (ccOf K).as
  r2 : s.R 2 = (ccOf K).bs
  r3 : s.R 3 = (ccOf K).ad
  r4 : s.R 4 = (ccOf K).bd
  cp : ∀ i < Lof K, s.R (hb + i) = (cycleInput K w).getD i 0
  c1 : s.R (Cof hb K + 1) = (ccOf K).mu
  c2 : s.R (Cof hb K + 2) = (ccOf K).q
  x : ∀ j < M, s.R (XPof hb K + XSof K * j) = Xof K j
  rec0 : ∀ j < k, s.R (Aof hb K + 9 * j) = P0v (wv w j)
  rec1 : ∀ j < k, s.R (Aof hb K + 9 * j + 1) = P1v (wv w j)
  rec2 : ∀ j < k, s.R (Aof hb K + 9 * j + 2) = ESv K j
  rec3 : ∀ j < k, s.R (Aof hb K + 9 * j + 3) = EDv K j
  f : Fr M K hb s0 s

lemma XP_bound (hb : ℕ) (K : CycleParameters M) (hM : 3 ≤ M) (j : ℕ) (hj : j < M) :
    XPof hb K + XSof K * j < Aof hb K ∨ XPof hb K + XSof K * j = Cof hb K := by
  cases K with
  | ordinary k => left; simp [XPof, XSof, Aof, Lof]; omega
  | parity η p => right; simp [XPof, XSof]

lemma F0_bound (K : CycleParameters M) (j : ℕ) (hj : j < M) : F0of K + 2 * j + 1 < Lof K := by
  cases K <;> simp [F0of, Lof] <;> omega

lemma BaseN.upd {hb : ℕ} {K : CycleParameters M} {N : ℕ → ℕ} (h : BaseN M K hb N) (r v : ℕ)
    (hr : r = 1 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 ∨ r = 11 ∨ r = 12 ∨ r = 23) :
    BaseN M K hb (Function.update N r v) := by
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
  exact ⟨by simp [h.n0], by simp [h.n2], by simp [h.n3], by simp [h.n4], by simp [h.n5], by simp [h.n6],
    by simp [h.n13], by simp [h.n14], by simp [h.n16], by simp [h.n17], by simp [h.n18], by simp [h.n19],
    by simp [h.n20], by simp [h.n21], by simp [h.n22]⟩

lemma BaseN.ofHdr {hb : ℕ} {K : CycleParameters M} {N : ℕ → ℕ} (h : HdrN M K hb N) : BaseN M K hb N :=
  ⟨h.n0, h.n2, h.n3, h.n4, h.n5, h.n6, h.n13, h.n14, h.n16, h.n17, h.n18, h.n19, h.n20, h.n21, h.n22⟩

variable {hb : ℕ} {s0 : State}

set_option maxHeartbeats 4000000 in
lemma setupPre_eff (K : CycleParameters M) (w : Fin M → Field) (ω : Tape) (t : ℕ) (s : State)
    (hM : 3 ≤ M) (hb10 : 10 ≤ hb) (hs : Mem3 K w hb s0 s) :
    Inv4 K w hb s0 0 ⟨155, (runList b_setupPre0 ω t ⟨144, s.R, s.N⟩).R, (runList b_setupPre0 ω t ⟨144, s.R, s.N⟩).N⟩ := by
  obtain ⟨hN, h11, h12, hcp, hc1, hc2, hc3, hc4, hc5, hc6, hx, hf⟩ := hs
  have hL := Lof_ge K hM
  have hC : Cof hb K = hb + Lof K + 9 * M + 9 := rfl
  have hA : Aof hb K = hb + Lof K := rfl
  simp only [b_setupPre0, runList, stepI]
  have hXP : hb ≤ XPof hb K := by cases K <;> simp [XPof, Cof] <;> omega
  constructor
  case bN => (repeat (apply BaseN.upd _ _ _ (by decide))); exact BaseN.ofHdr hN
  all_goals try simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false, hN.n14,
    hN.n17, hN.n18, hN.n19, hN.n20, hN.n5, hN.n6, hN.n7, hN.n3]
  case f =>
    constructor
    · intro x hx1 hx2; simp only [Function.update_apply]; (repeat rw [if_neg (by omega)]); exact hf.fr x hx1 hx2
    · intro r hr; simp only [Function.update_apply]; (repeat rw [if_neg (by omega)]); exact hf.nfr r hr
  case n7 => omega
  case n10 => omega
  case n11 => simp [h11]
  case n12 => exact h12
  case r1 => exact hc3
  case r2 => exact hc4
  case r3 => exact hc5
  case r4 => exact hc6
  case cp => intro i hi; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); exact hcp i hi
  case c1 => (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); exact hc1
  case c2 => (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); exact hc2
  case x => intro j hj; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); exact hx j hj
  case rec0 => intro j hj; omega
  case rec1 => intro j hj; omega
  case rec2 => intro j hj; omega
  case rec3 => intro j hj; omega

set_option maxHeartbeats 8000000 in
lemma setup_step (K : CycleParameters M) (w : Fin M → Field) (ω : Tape) (t k : ℕ) (s : State)
    (hM : 3 ≤ M) (hb10 : 10 ≤ hb) (hs : Inv4 K w hb s0 k s) (hk : k < M) :
    Inv4 K w hb s0 (k + 1) ⟨155, (runList b_setupBody0 ω t ⟨157, s.R, s.N⟩).R,
      (runList b_setupBody0 ω t ⟨157, s.R, s.N⟩).N⟩ := by
  have hbN := hs.bN
  have hL := Lof_ge K hM
  have hC : Cof hb K = hb + Lof K + 9 * M + 9 := rfl
  have hA : Aof hb K = hb + Lof K := rfl
  have hA20 : 20 ≤ Aof hb K := by omega
  have hXP : hb ≤ XPof hb K := by cases K <;> simp [XPof, Cof] <;> omega
  have hF := F0_bound K k hk
  have hfld := inp_field K w ⟨k, hk⟩
  have hwk : wv w k = w ⟨k, hk⟩ := by simp [wv, hk]
  have ht : s.R (hb + ((F0of K + 2 * k))) = ftag (wv w k) := by
    rw [show hb + ((F0of K + 2 * k)) = hb + (F0of K + 2 * k) by omega,
      hs.cp _ (by omega), hwk]; exact hfld.1
  have hv : s.R (hb + ((F0of K + (2 * k + 1)))) = fval (wv w k) := by
    rw [show hb + ((F0of K + (2 * k + 1))) = hb + (F0of K + 2 * k + 1) by omega,
      hs.cp _ (by omega), hwk]; exact hfld.2
  have hX : s.R (XPof hb K + XSof K * k) = Xof K k := hs.x k hk
  have hXk := XP_bound hb K hM k hk
  have hAs : ∀ c : ℕ, c < 10 → ∀ y, (c = Aof hb K + y ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
  have hAs' : ∀ c : ℕ, c < 10 → ∀ y, (Aof hb K + y = c ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
  have hLs : ∀ c : ℕ, c < 10 → ∀ y, (c = Lof K + y ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
  have hLs' : ∀ c : ℕ, c < 10 → ∀ y, (Lof K + y = c ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
  have hXs : ∀ c : ℕ, c < 10 → (XPof hb K + XSof K * k = c ↔ False) := fun c hc => ⟨fun h => by omega, False.elim⟩
  have hXa0 : (XPof hb K + XSof K * k = Aof hb K + 9 * k ↔ False) := ⟨fun h => by rcases hXk with h' | h' <;> omega, False.elim⟩
  have hXa1 : (XPof hb K + XSof K * k = Aof hb K + (9 * k + 1) ↔ False) :=
    ⟨fun h => by rcases hXk with h' | h' <;> omega, False.elim⟩
  simp (config := {decide := true}) only [b_setupBody0, runList, stepI, Function.update_apply, ite_true, ite_false,
    hbN.n2, hbN.n3, hbN.n13, hbN.n16, hbN.n17, hs.n7, hs.n10, hs.n11, hs.n12, hs.n8, Nat.add_zero, Nat.add_assoc,
    hs.r1, hs.r2, hs.r3, hs.r4, ht, hv, hX, hXa0, hXa1, hAs 0 (by decide), hAs 1 (by decide), hAs 2 (by decide), hAs 3 (by decide), hAs 4 (by decide), hAs 5 (by decide), hAs 6 (by decide), hAs 7 (by decide), hAs 8 (by decide), hAs 9 (by decide), hAs' 0 (by decide), hAs' 1 (by decide), hAs' 2 (by decide), hAs' 3 (by decide), hAs' 4 (by decide), hAs' 5 (by decide), hAs' 6 (by decide), hAs' 7 (by decide), hAs' 8 (by decide), hAs' 9 (by decide), hLs 0 (by decide), hLs 1 (by decide), hLs 2 (by decide), hLs 3 (by decide), hLs 4 (by decide), hLs 5 (by decide), hLs 6 (by decide), hLs 7 (by decide), hLs 8 (by decide), hLs 9 (by decide), hLs' 0 (by decide), hLs' 1 (by decide), hLs' 2 (by decide), hLs' 3 (by decide), hLs' 4 (by decide), hLs' 5 (by decide), hLs' 6 (by decide), hLs' 7 (by decide), hLs' 8 (by decide), hLs' 9 (by decide), hXs 0 (by decide), hXs 1 (by decide), hXs 2 (by decide), hXs 3 (by decide), hXs 4 (by decide), hXs 5 (by decide), hXs 6 (by decide), hXs 7 (by decide), hXs 8 (by decide), hXs 9 (by decide)]
  constructor
  case bN => (repeat (apply BaseN.upd _ _ _ (by decide))); exact hbN
  all_goals try simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false,
    Nat.add_zero, Nat.add_assoc, hAs 0 (by decide), hAs 1 (by decide), hAs 2 (by decide), hAs 3 (by decide), hAs 4 (by decide), hAs 5 (by decide), hAs 6 (by decide), hAs 7 (by decide), hAs 8 (by decide), hAs 9 (by decide), hAs' 0 (by decide), hAs' 1 (by decide), hAs' 2 (by decide), hAs' 3 (by decide), hAs' 4 (by decide), hAs' 5 (by decide), hAs' 6 (by decide), hAs' 7 (by decide), hAs' 8 (by decide), hAs' 9 (by decide), hLs 0 (by decide), hLs 1 (by decide), hLs 2 (by decide), hLs 3 (by decide), hLs 4 (by decide), hLs 5 (by decide), hLs 6 (by decide), hLs 7 (by decide), hLs 8 (by decide), hLs 9 (by decide), hLs' 0 (by decide), hLs' 1 (by decide), hLs' 2 (by decide), hLs' 3 (by decide), hLs' 4 (by decide), hLs' 5 (by decide), hLs' 6 (by decide), hLs' 7 (by decide), hLs' 8 (by decide), hLs' 9 (by decide), hXs 0 (by decide), hXs 1 (by decide), hXs 2 (by decide), hXs 3 (by decide), hXs 4 (by decide), hXs 5 (by decide), hXs 6 (by decide), hXs 7 (by decide), hXs 8 (by decide), hXs 9 (by decide)]
  all_goals try (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
  case f =>
    constructor
    · intro x hx1 hx2; simp only [Function.update_apply]; (repeat rw [if_neg (by omega)]); exact hs.f.fr x hx1 hx2
    · intro r hr; simp only [Function.update_apply]; (repeat rw [if_neg (by omega)]); exact hs.f.nfr r hr
  case n7 => ring
  case n10 => ring
  case n11 => ring
  case n12 => exact hs.n12
  case r1 => exact hs.r1
  case r2 => exact hs.r2
  case r3 => exact hs.r3
  case r4 => exact hs.r4
  case cp => intro i hi; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); first | exact hs.cp i hi | (rw [← Nat.add_assoc]; exact hs.cp i hi)
  case c1 => exact hs.c1
  case c2 => exact hs.c2
  case x => intro j hj; have := XP_bound hb K hM j hj; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); exact hs.x j hj
  case rec0 =>
    intro j hj
    by_cases hjk : j = k
    · subst hjk
      (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      simp [P0v]
    · (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      exact hs.rec0 j (by omega)
  case rec1 =>
    intro j hj
    by_cases hjk : j = k
    · subst hjk
      (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      simp [P1v]
    · (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [← Nat.add_assoc]; exact hs.rec1 j (by omega)
  case rec2 =>
    intro j hj
    by_cases hjk : j = k
    · subst hjk
      (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      simp [ESv]
    · (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [← Nat.add_assoc]; exact hs.rec2 j (by omega)
  case rec3 =>
    intro j hj
    by_cases hjk : j = k
    · subst hjk
      (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      simp [EDv]
    · (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [← Nat.add_assoc]; exact hs.rec3 j (by omega)

end Phase4

section Phase5
variable {M : ℕ}

def ESf (K : CycleParameters M) (j : ℕ) : ℝ :=
  if j + 1 = M then (1 - (ccOf K).q) * ESv K j + (ccOf K).q * EDv K j else ESv K j
def EDf (K : CycleParameters M) (j : ℕ) : ℝ :=
  if j + 1 = M then ((1 - (ccOf K).q) * EDv K j + (ccOf K).q * ESv K j) * (1 - (ccOf K).mu) else EDv K j

structure Quad where
  b00 : ℝ
  b10 : ℝ
  b01 : ℝ
  b11 : ℝ

def bstep (mu P0 P1 ES ED : ℝ) (q : Quad) : Quad :=
  ⟨P0 * (ED * ((1 - mu) * q.b10 + mu * q.b11) + ES * q.b00),
   P1 * (ED * ((1 - mu) * q.b00 + mu * q.b01) + ES * q.b10),
   P0 * (ED * ((1 - mu) * q.b11) + ES * q.b01),
   P1 * (ED * ((1 - mu) * q.b01) + ES * q.b11)⟩

def BU (K : CycleParameters M) (w : Fin M → Field) (k : ℕ) : Quad :=
  if k < M then bstep (ccOf K).mu (P0v (wv w k)) (P1v (wv w k)) (ESf K k) (EDf K k) (BU K w (k + 1))
  else ⟨1, (ccOf K).mu, (ccOf K).mu, 1⟩
termination_by M - k

lemma BU_M (K : CycleParameters M) (w : Fin M → Field) : BU K w M = ⟨1, (ccOf K).mu, (ccOf K).mu, 1⟩ := by
  rw [BU]; simp

lemma BU_lt (K : CycleParameters M) (w : Fin M → Field) (k : ℕ) (hk : k < M) :
    BU K w k = bstep (ccOf K).mu (P0v (wv w k)) (P1v (wv w k)) (ESf K k) (EDf K k) (BU K w (k + 1)) := by
  rw [BU]; simp [hk]

variable {hb : ℕ} {s0 : State}

structure Inv6 (K : CycleParameters M) (w : Fin M → Field) (hb : ℕ) (s0 : State) (j : ℕ) (s : State) : Prop where
  bN : BaseN M K hb s.N
  n8 : s.N 8 = j
  n10 : s.N 10 = Aof hb K + 9 * (M - j)
  r1 : s.R 1 = (ccOf K).mu
  r2 : s.R 2 = 1 - (ccOf K).mu
  rec0 : ∀ k < M, s.R (Aof hb K + 9 * k) = P0v (wv w k)
  rec1 : ∀ k < M, s.R (Aof hb K + 9 * k + 1) = P1v (wv w k)
  rec2 : ∀ k < M, s.R (Aof hb K + 9 * k + 2) = ESf K k
  rec3 : ∀ k < M, s.R (Aof hb K + 9 * k + 3) = EDf K k
  b00 : ∀ k, M - j ≤ k → k ≤ M → s.R (Aof hb K + 9 * k + 4) = (BU K w k).b00
  b10 : ∀ k, M - j ≤ k → k ≤ M → s.R (Aof hb K + 9 * k + 5) = (BU K w k).b10
  b01 : ∀ k, M - j ≤ k → k ≤ M → s.R (Aof hb K + 9 * k + 6) = (BU K w k).b01
  b11 : ∀ k, M - j ≤ k → k ≤ M → s.R (Aof hb K + 9 * k + 7) = (BU K w k).b11

  f : Fr M K hb s0 s

set_option maxHeartbeats 8000000 in
lemma fixup_eff (K : CycleParameters M) (w : Fin M → Field) (ω : Tape) (t : ℕ) (s : State)
    (hM : 3 ≤ M) (hb10 : 10 ≤ hb) (hs : Inv4 K w hb s0 M s) :
    Inv6 K w hb s0 0 ⟨237, (runList b_fixup0 ω t ⟨202, s.R, s.N⟩).R, (runList b_fixup0 ω t ⟨202, s.R, s.N⟩).N⟩ := by
  have hbN := hs.bN
  have hL := Lof_ge K hM
  have hC : Cof hb K = hb + Lof K + 9 * M + 9 := rfl
  have hA : Aof hb K = hb + Lof K := rfl
  have hM1 : Aof hb K + 9 * M - 9 = Aof hb K + 9 * (M - 1) := by omega
  have hES : s.R (Aof hb K + 9 * (M - 1) + 2) = ESv K (M - 1) := hs.rec2 (M - 1) (by omega)
  have hED : s.R (Aof hb K + 9 * (M - 1) + 3) = EDv K (M - 1) := hs.rec3 (M - 1) (by omega)
  have hA20 : 20 ≤ Aof hb K := by omega
  have hAs : ∀ c : ℕ, c < 10 → ∀ y, (c = Aof hb K + y ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
  have hAs' : ∀ c : ℕ, c < 10 → ∀ y, (Aof hb K + y = c ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
  have hCs : ∀ c : ℕ, c < 10 → ∀ y, (c = Cof hb K + y ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
  have hCs' : ∀ c : ℕ, c < 10 → ∀ y, (Cof hb K + y = c ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
  simp (config := {decide := true}) only [b_fixup0, runList, stepI, Function.update_apply, ite_true, ite_false,
    hbN.n2, hbN.n3, hbN.n13, hbN.n14, hbN.n16, hbN.n17, hbN.n18, hbN.n19, hbN.n20, hbN.n21, hs.n10, hs.n8, hM1,
    Nat.add_assoc, hAs 0 (by decide), hAs 1 (by decide), hAs 2 (by decide), hAs 3 (by decide), hAs 4 (by decide), hAs 5 (by decide), hAs 6 (by decide), hAs 7 (by decide), hAs 8 (by decide), hAs 9 (by decide), hAs' 0 (by decide), hAs' 1 (by decide), hAs' 2 (by decide), hAs' 3 (by decide), hAs' 4 (by decide), hAs' 5 (by decide), hAs' 6 (by decide), hAs' 7 (by decide), hAs' 8 (by decide), hAs' 9 (by decide), hCs 0 (by decide), hCs 1 (by decide), hCs 2 (by decide), hCs 3 (by decide), hCs 4 (by decide), hCs 5 (by decide), hCs 6 (by decide), hCs 7 (by decide), hCs 8 (by decide), hCs 9 (by decide), hCs' 0 (by decide), hCs' 1 (by decide), hCs' 2 (by decide), hCs' 3 (by decide), hCs' 4 (by decide), hCs' 5 (by decide), hCs' 6 (by decide), hCs' 7 (by decide), hCs' 8 (by decide), hCs' 9 (by decide)]
  constructor
  case bN => (repeat (apply BaseN.upd _ _ _ (by decide))); exact hbN
  all_goals try simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false,
    hbN.n2, hbN.n3, hbN.n13, hbN.n14, hbN.n16, hbN.n17, hbN.n18, hbN.n19, hbN.n20, hbN.n21, hs.n10, hs.n8, hM1,
    Nat.add_assoc, hAs 0 (by decide), hAs 1 (by decide), hAs 2 (by decide), hAs 3 (by decide), hAs 4 (by decide), hAs 5 (by decide), hAs 6 (by decide), hAs 7 (by decide), hAs 8 (by decide), hAs 9 (by decide), hAs' 0 (by decide), hAs' 1 (by decide), hAs' 2 (by decide), hAs' 3 (by decide), hAs' 4 (by decide), hAs' 5 (by decide), hAs' 6 (by decide), hAs' 7 (by decide), hAs' 8 (by decide), hAs' 9 (by decide), hCs 0 (by decide), hCs 1 (by decide), hCs 2 (by decide), hCs 3 (by decide), hCs 4 (by decide), hCs 5 (by decide), hCs 6 (by decide), hCs 7 (by decide), hCs 8 (by decide), hCs 9 (by decide), hCs' 0 (by decide), hCs' 1 (by decide), hCs' 2 (by decide), hCs' 3 (by decide), hCs' 4 (by decide), hCs' 5 (by decide), hCs' 6 (by decide), hCs' 7 (by decide), hCs' 8 (by decide), hCs' 9 (by decide)]
  all_goals try (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
  case f =>
    constructor
    · intro x hx1 hx2; simp only [Function.update_apply]; (repeat rw [if_neg (by omega)]); exact hs.f.fr x hx1 hx2
    · intro r hr; simp only [Function.update_apply]; (repeat rw [if_neg (by omega)]); exact hs.f.nfr r hr
  case n10 => omega
  case r1 => exact hs.c1
  case r2 => rw [hs.c1]
  case rec0 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_zero (9 * k), ← Nat.add_assoc]; simpa using hs.rec0 k hk
  case rec1 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.rec1 k hk
  case rec2 =>
    intro k hk
    by_cases hkm : k = M - 1
    · subst hkm; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [hs.c2, ← Nat.add_assoc, ← Nat.add_assoc, hES, hED]
      simp [ESf, show M - 1 + 1 = M by omega]
    · (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc, hs.rec2 k hk]
      simp [ESf, show k + 1 ≠ M by omega]
  case rec3 =>
    intro k hk
    by_cases hkm : k = M - 1
    · subst hkm; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [hs.c2, hs.c1, ← Nat.add_assoc, ← Nat.add_assoc, hES, hED]
      simp [EDf, show M - 1 + 1 = M by omega]
    · (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc, hs.rec3 k hk]
      simp [EDf, show k + 1 ≠ M by omega]
  case b00 => intro k hk1 hk2; obtain rfl : k = M := by omega
              (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [BU_M]
  case b10 => intro k hk1 hk2; obtain rfl : k = M := by omega
              (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [BU_M, hs.c1]
  case b01 => intro k hk1 hk2; obtain rfl : k = M := by omega
              (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [BU_M, hs.c1]
  case b11 => intro k hk1 hk2; obtain rfl : k = M := by omega
              (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [BU_M]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
lemma back_step (K : CycleParameters M) (w : Fin M → Field) (ω : Tape) (t j : ℕ) (s : State)
    (hM : 3 ≤ M) (hb10 : 10 ≤ hb) (hs : Inv6 K w hb s0 j s) (hj : j < M) :
    Inv6 K w hb s0 (j + 1) ⟨237, (runList b_backBody0 ω t ⟨239, s.R, s.N⟩).R,
      (runList b_backBody0 ω t ⟨239, s.R, s.N⟩).N⟩ := by
  have hbN := hs.bN
  have hL := Lof_ge K hM
  have hA : Aof hb K = hb + Lof K := rfl
  have hA20 : 20 ≤ Aof hb K := by omega
  have hAs : ∀ c : ℕ, c < 10 → ∀ y, (c = Aof hb K + y ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
  have hAs' : ∀ c : ℕ, c < 10 → ∀ y, (Aof hb K + y = c ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
  set k := M - j - 1 with hk
  have hk9 : Aof hb K + 9 * (M - j) - 9 = Aof hb K + 9 * k := by omega
  have hkM : k < M := by omega
  have hk1 : M - j = k + 1 := by omega
  have hP0 : s.R (Aof hb K + 9 * k) = P0v (wv w k) := hs.rec0 k hkM
  have hP1 : s.R (Aof hb K + (9 * k + 1)) = P1v (wv w k) := by rw [← Nat.add_assoc]; exact hs.rec1 k hkM
  have hES : s.R (Aof hb K + (9 * k + 2)) = ESf K k := by rw [← Nat.add_assoc]; exact hs.rec2 k hkM
  have hED : s.R (Aof hb K + (9 * k + 3)) = EDf K k := by rw [← Nat.add_assoc]; exact hs.rec3 k hkM
  have hB0 : s.R (Aof hb K + (9 * (k + 1) + 4)) = (BU K w (k + 1)).b00 := by
    rw [← Nat.add_assoc]; exact hs.b00 (k + 1) (by omega) (by omega)
  have hB1 : s.R (Aof hb K + (9 * (k + 1) + 5)) = (BU K w (k + 1)).b10 := by
    rw [← Nat.add_assoc]; exact hs.b10 (k + 1) (by omega) (by omega)
  have hB2 : s.R (Aof hb K + (9 * (k + 1) + 6)) = (BU K w (k + 1)).b01 := by
    rw [← Nat.add_assoc]; exact hs.b01 (k + 1) (by omega) (by omega)
  have hB3 : s.R (Aof hb K + (9 * (k + 1) + 7)) = (BU K w (k + 1)).b11 := by
    rw [← Nat.add_assoc]; exact hs.b11 (k + 1) (by omega) (by omega)
  have hn10 : s.N 10 = Aof hb K + 9 * (k + 1) := by rw [hs.n10, hk1]
  have hk9' : Aof hb K + 9 * (k + 1) - 9 = Aof hb K + 9 * k := by omega
  simp (config := {decide := true}) only [b_backBody0, runList, stepI, Function.update_apply, ite_true, ite_false,
    hbN.n2, hbN.n3, hbN.n13, hbN.n16, hbN.n17, hbN.n18, hbN.n19, hbN.n20, hbN.n21, hn10, hs.n8, hk9', Nat.add_zero,
    Nat.add_assoc, hs.r1, hs.r2, hP0, hP1, hES, hED, hB0, hB1, hB2, hB3, hAs 0 (by decide), hAs 1 (by decide), hAs 2 (by decide), hAs 3 (by decide), hAs 4 (by decide), hAs 5 (by decide), hAs 6 (by decide), hAs 7 (by decide), hAs 8 (by decide), hAs 9 (by decide), hAs' 0 (by decide), hAs' 1 (by decide), hAs' 2 (by decide), hAs' 3 (by decide), hAs' 4 (by decide), hAs' 5 (by decide), hAs' 6 (by decide), hAs' 7 (by decide), hAs' 8 (by decide), hAs' 9 (by decide)]
  constructor
  case bN => (repeat (apply BaseN.upd _ _ _ (by decide))); exact hbN
  all_goals try simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false,
    Nat.add_zero, Nat.add_assoc, hAs 0 (by decide), hAs 1 (by decide), hAs 2 (by decide), hAs 3 (by decide), hAs 4 (by decide), hAs 5 (by decide), hAs 6 (by decide), hAs 7 (by decide), hAs 8 (by decide), hAs 9 (by decide), hAs' 0 (by decide), hAs' 1 (by decide), hAs' 2 (by decide), hAs' 3 (by decide), hAs' 4 (by decide), hAs' 5 (by decide), hAs' 6 (by decide), hAs' 7 (by decide), hAs' 8 (by decide), hAs' 9 (by decide)]
  all_goals try (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
  case f =>
    constructor
    · intro x hx1 hx2; simp only [Function.update_apply]; (repeat rw [if_neg (by omega)]); exact hs.f.fr x hx1 hx2
    · intro r hr; simp only [Function.update_apply]; (repeat rw [if_neg (by omega)]); exact hs.f.nfr r hr
  case n10 => omega
  case r1 => exact hs.r1
  case r2 => exact hs.r2
  case rec0 => intro k' hk'; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); exact hs.rec0 k' hk'
  case rec1 => intro k' hk'; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.rec1 k' hk'
  case rec2 => intro k' hk'; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.rec2 k' hk'
  case rec3 => intro k' hk'; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.rec3 k' hk'
  case b00 =>
    intro k' h1 h2
    by_cases hkk : k' = k
    · subst hkk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [BU_lt K w _ hkM]; rfl
    · (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [← Nat.add_assoc]; exact hs.b00 k' (by omega) h2
  case b10 =>
    intro k' h1 h2
    by_cases hkk : k' = k
    · subst hkk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [BU_lt K w _ hkM]; rfl
    · (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [← Nat.add_assoc]; exact hs.b10 k' (by omega) h2
  case b01 =>
    intro k' h1 h2
    by_cases hkk : k' = k
    · subst hkk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [BU_lt K w _ hkM]; rfl
    · (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [← Nat.add_assoc]; exact hs.b01 k' (by omega) h2
  case b11 =>
    intro k' h1 h2
    by_cases hkk : k' = k
    · subst hkk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [BU_lt K w _ hkM]; rfl
    · (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
      rw [← Nat.add_assoc]; exact hs.b11 k' (by omega) h2

end Phase5

section Loops

lemma loopIter_inv (body : List RAMInstruction) (ω : Tape) (h t0 lim : ℕ) (Inv : ℕ → State → Prop)
    (hstep : ∀ j (s : State), Inv j s → j < lim →
      Inv (j + 1) ⟨h, (runList body ω (t0 + j * (body.length + 2) + 1) ⟨h + 2, s.R, s.N⟩).R,
        (runList body ω (t0 + j * (body.length + 2) + 1) ⟨h + 2, s.R, s.N⟩).N⟩) :
    ∀ i j (s : State), Inv j s → j + i ≤ lim →
      Inv (j + i) (loopIter body ω h i (t0 + j * (body.length + 2)) s) := by
  intro i
  induction i with
  | zero => intro j s hs _; simpa [loopIter] using hs
  | succ i ih =>
    intro j s hs hji
    simp only [loopIter]
    have h1 := hstep j s hs (by omega)
    have := ih (j + 1) _ h1 (by omega)
    rw [show j + 1 + i = j + (i + 1) by omega,
      show t0 + (j + 1) * (body.length + 2) = t0 + j * (body.length + 2) + body.length + 2 by ring] at this
    exact this

lemma state_eta (s : State) : s = ⟨s.pc, s.R, s.N⟩ := rfl

end Loops

section Phase6
variable {M : ℕ}

def T4 (M : ℕ) : ℕ := 70 + 11 + (M * (44 + 2) + 2)
def T6 (M : ℕ) : ℕ := T4 M + 35 + (M * (67 + 2) + 2)

lemma Inv4.of_RN {K : CycleParameters M} {w : Fin M → Field} {hb : ℕ} {s0 : State} {k : ℕ} {s s' : State}
    (h : Inv4 K w hb s0 k s) (hR : s'.R = s.R) (hN : s'.N = s.N) : Inv4 K w hb s0 k s' := by
  obtain ⟨a, b, c, d, e, f, g, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ⟨f1, f2⟩⟩ := h
  rw [← hR, ← hN] at *
  exact ⟨a, b, c, d, e, f, g, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, ⟨f1, f2⟩⟩

lemma Inv6.of_RN {K : CycleParameters M} {w : Fin M → Field} {hb : ℕ} {s0 : State} {k : ℕ} {s s' : State}
    (h : Inv6 K w hb s0 k s) (hR : s'.R = s.R) (hN : s'.N = s.N) : Inv6 K w hb s0 k s' := by
  obtain ⟨a, b, c, d, e, f, g, h1, h2, h3, h4, h5, h6, ⟨f1, f2⟩⟩ := h
  rw [← hR, ← hN] at *
  exact ⟨a, b, c, d, e, f, g, h1, h2, h3, h4, h5, h6, ⟨f1, f2⟩⟩

lemma phase4 {P : RAMProgram} (hP : Agree P) (K : CycleParameters M) (w : Fin M → Field) (hM : 3 ≤ M)
    (hv : ValidCycle K w) (ω : Tape) (t0 : ℕ) (s0 : State) (hb ob : ℕ) (hpre : SPre K w hb ob s0) :
    let s := exec P ω t0 s0 (T4 M)
    s.pc = 202 ∧ Inv4 K w hb s0 M s := by
  intro s
  have hb10 : 10 ≤ hb := by have := hpre.ob10; have := hpre.obhb; omega
  have hp3 := phase3 hP K w hM hv ω t0 s0 hb ob hpre
  set s3 := exec P ω t0 s0 70 with hs3
  have hpc3 : s3.pc = 144 := hp3.1
  have hm3 : Mem3 K w hb s0 s3 := hp3.2
  have e : s = exec P ω (t0 + 70) s3 (11 + (M * (b_setupBody0.length + 2) + 2)) := by
    rw [len_setupBody0]; show exec P ω t0 s0 (T4 M) = _; rw [show T4 M = 70 + (11 + (M * (44 + 2) + 2)) by unfold T4; ring, exec_add]
  rw [runP hP ω _ _ _ split_setupPre0 str_setupPre0 11 len_setupPre0 144 prelen_setupPre0 (by norm_num)
    (by norm_num) _ _ _ hpc3] at e
  have hs3' : s3 = ⟨144, s3.R, s3.N⟩ := by rw [state_eta s3, hpc3]
  rw [hs3'] at e
  set s4 := runList b_setupPre0 ω (t0 + 70) ⟨144, s3.R, s3.N⟩ with hs4
  have hinv0 : Inv4 K w hb s0 0 ⟨155, s4.R, s4.N⟩ := setupPre_eff K w ω _ s3 hM hb10 hm3
  have hpc4 : s4.pc = 155 := by rw [hs4, runList_pc ω _ _ _ str_setupPre0, len_setupPre0]
  have hs4' : s4 = ⟨155, s4.R, s4.N⟩ := by rw [state_eta s4, hpc4]
  rw [hs4'] at e
  have hall : ∀ i ≤ M, Inv4 K w hb s0 i (loopIter b_setupBody0 ω 155 i (t0 + 70 + 11) ⟨155, s4.R, s4.N⟩) := by
    intro i hi
    have := loopIter_inv b_setupBody0 ω 155 (t0 + 70 + 11) M (Inv4 K w hb s0)
      (fun j s hs hj => setup_step K w ω _ j s hM hb10 hs hj) i 0 _ hinv0 (by omega)
    simpa using this
  have hloop := loop_run P ω 155 202 8 0 b_setupBody0 (getP hP get_setupHead0) (getP hP get_setupHead1)
    (bodyP hP _ _ _ split_setupBody0 157 prelen_setupBody0 (by norm_num) (by rw [len_setupBody0]; norm_num))
    str_setupBody0 (by rw [len_setupBody0]; exact getP hP get_setupJmp0) M (t0 + 70 + 11) _ rfl
    (fun i hi => ⟨(hall i hi).bN.n3, (hall i hi).bN.n2⟩)
    (fun i hi => by rw [(hall i hi.le).n8, (hall i hi.le).bN.n0]; exact hi)
    (by rw [(hall _ le_rfl).n8, (hall _ le_rfl).bN.n0]; exact lt_irrefl _)
  rw [e, hloop]
  exact ⟨rfl, (hall M le_rfl).of_RN rfl rfl⟩

lemma phase6 {P : RAMProgram} (hP : Agree P) (K : CycleParameters M) (w : Fin M → Field) (hM : 3 ≤ M)
    (hv : ValidCycle K w) (ω : Tape) (t0 : ℕ) (s0 : State) (hb ob : ℕ) (hpre : SPre K w hb ob s0) :
    let s := exec P ω t0 s0 (T6 M)
    s.pc = 307 ∧ Inv6 K w hb s0 M s := by
  intro s
  have hb10 : 10 ≤ hb := by have := hpre.ob10; have := hpre.obhb; omega
  have hp4 := phase4 hP K w hM hv ω t0 s0 hb ob hpre
  set s4 := exec P ω t0 s0 (T4 M) with hs4
  have hpc4 : s4.pc = 202 := hp4.1
  have e : s = exec P ω (t0 + T4 M) s4 (35 + (M * (b_backBody0.length + 2) + 2)) := by
    rw [len_backBody0]; show exec P ω t0 s0 (T6 M) = _; rw [show T6 M = T4 M + (35 + (M * (67 + 2) + 2)) by unfold T6; ring, exec_add]
  rw [runP hP ω _ _ _ split_fixup0 str_fixup0 35 len_fixup0 202 prelen_fixup0 (by norm_num)
    (by norm_num) _ _ _ hpc4] at e
  have hs4' : s4 = ⟨202, s4.R, s4.N⟩ := by rw [state_eta s4, hpc4]
  rw [hs4'] at e
  set s5 := runList b_fixup0 ω (t0 + T4 M) ⟨202, s4.R, s4.N⟩ with hs5
  have hinv0 : Inv6 K w hb s0 0 ⟨237, s5.R, s5.N⟩ := fixup_eff K w ω _ s4 hM hb10 hp4.2
  have hpc5 : s5.pc = 237 := by rw [hs5, runList_pc ω _ _ _ str_fixup0, len_fixup0]
  have hs5' : s5 = ⟨237, s5.R, s5.N⟩ := by rw [state_eta s5, hpc5]
  rw [hs5'] at e
  have hall : ∀ i ≤ M, Inv6 K w hb s0 i (loopIter b_backBody0 ω 237 i (t0 + T4 M + 35) ⟨237, s5.R, s5.N⟩) := by
    intro i hi
    have := loopIter_inv b_backBody0 ω 237 (t0 + T4 M + 35) M (Inv6 K w hb s0)
      (fun j s hs hj => back_step K w ω _ j s hM hb10 hs hj) i 0 _ hinv0 (by omega)
    simpa using this
  have hloop := loop_run P ω 237 307 8 0 b_backBody0 (getP hP get_backHead0) (getP hP get_backHead1)
    (bodyP hP _ _ _ split_backBody0 239 prelen_backBody0 (by norm_num) (by rw [len_backBody0]; norm_num))
    str_backBody0 (by rw [len_backBody0]; exact getP hP get_backJmp0) M (t0 + T4 M + 35) _ rfl
    (fun i hi => ⟨(hall i hi).bN.n3, (hall i hi).bN.n2⟩)
    (fun i hi => by rw [(hall i hi.le).n8, (hall i hi.le).bN.n0]; exact hi)
    (by rw [(hall _ le_rfl).n8, (hall _ le_rfl).bN.n0]; exact lt_irrefl _)
  rw [e, hloop]
  exact ⟨rfl, (hall M le_rfl).of_RN rfl rfl⟩

end Phase6

end TFIMPhaseDiagram.Classical.S15P

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.S15P
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15
attribute [local instance] Classical.propDecidable

section Phase7
variable {M : ℕ}

def b2r (b : Bool) : ℝ := if b then 1 else 0

lemma floor_ind (d : ℝ) : (0:ℝ) - ((Int.floor (d / (d * d + 1)) : ℤ) : ℝ) = b2r (decide (d < 0)) := by
  have hpos : 0 < d * d + 1 := by nlinarith
  unfold b2r
  by_cases hd : d < 0
  · rw [decide_eq_true hd, if_pos rfl]
    have h1 : Int.floor (d / (d * d + 1)) = -1 := by
      rw [Int.floor_eq_iff]
      constructor
      · rw [le_div_iff₀ hpos]; push_cast; nlinarith
      · rw [div_lt_iff₀ hpos]; push_cast; nlinarith
    rw [h1]; norm_num
  · rw [decide_eq_false hd, if_neg (by simp)]
    have h1 : Int.floor (d / (d * d + 1)) = 0 := by
      rw [Int.floor_eq_iff]
      push Not at hd
      constructor
      · push_cast; exact div_nonneg hd hpos.le
      · rw [div_lt_iff₀ hpos]; push_cast; nlinarith
    rw [h1]; norm_num

def tauP (M : ℕ) (k : ℕ) : ℕ :=
  if k = 0 then T6 M + 11 else T6 M + 25 + 89 * (k - 1) + 66

def xP (mu : ℝ) (σ : ℕ → Bool) : ℕ → ℝ
  | 0 => (1 - mu) * b2r (σ 0)
  | j + 1 => xP mu σ j + mu * ((b2r (σ j) - b2r (σ (j + 1))) * (b2r (σ j) - b2r (σ (j + 1)))) * (1 - xP mu σ j)

def cP (K : CycleParameters M) (w : Fin M → Field) (k : ℕ) (σ : ℕ → Bool) : ℝ :=
  let mu := (ccOf K).mu
  if k = 0 then ((1 - mu) * (BU K w 0).b11 + mu * (BU K w 0).b10) /
      ((1 - mu) * (BU K w 0).b11 + mu * (BU K w 0).b10 + (BU K w 0).b00)
  else
    let a := b2r (σ (k - 1))
    let x := xP mu σ (k - 1)
    let phiA := (1 - a) * P0v (wv w (k - 1)) + a * P1v (wv w (k - 1))
    let gT := x + mu * ((1 - a) * (1 - x))
    let gF := x + mu * (a * (1 - x))
    let num := phiA * ((a * ESf K (k - 1) + (1 - a) * EDf K (k - 1)) * (1 - mu * x * (1 - a))) *
      ((1 - gT) * (BU K w k).b10 + gT * (BU K w k).b11)
    let den := phiA * (((1 - a) * ESf K (k - 1) + a * EDf K (k - 1)) * (1 - mu * x * a)) *
      ((1 - gF) * (BU K w k).b00 + gF * (BU K w k).b01)
    num / (num + den)

lemma xP_congr (mu : ℝ) (σ σ' : ℕ → Bool) (j : ℕ) (h : ∀ i ≤ j, σ i = σ' i) : xP mu σ j = xP mu σ' j := by
  induction j with
  | zero => simp [xP, h 0 le_rfl]
  | succ j ih => simp only [xP]; rw [ih (fun i hi => h i (by omega)), h j (by omega), h (j+1) le_rfl]

lemma cP_congr (K : CycleParameters M) (w : Fin M → Field) (k : ℕ) (σ σ' : ℕ → Bool)
    (h : ∀ i < k, σ i = σ' i) : cP K w k σ = cP K w k σ' := by
  unfold cP
  split_ifs with hk
  · rfl
  · simp only
    rw [h (k - 1) (by omega), xP_congr _ σ σ' (k - 1) (fun i hi => h i (by omega))]

def seqU (K : CycleParameters M) (w : Fin M → Field) (u : ℕ → ℝ) (k : ℕ) : Bool :=
  decide (u k - cP K w k (fun j => if h : j < k then seqU K w u j else false) < 0)
termination_by k

lemma seqU_eq (K : CycleParameters M) (w : Fin M → Field) (u : ℕ → ℝ) (k : ℕ) :
    seqU K w u k = decide (u k - cP K w k (seqU K w u) < 0) := by
  rw [seqU]
  congr 3
  apply cP_congr
  intro i hi
  simp [hi]

def dU (K : CycleParameters M) (w : Fin M → Field) (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  u k - cP K w k (seqU K w u)

end Phase7

section Phase7b
variable {M : ℕ}

structure Inv8 (K : CycleParameters M) (w : Fin M → Field) (u : ℕ → ℝ) (hb : ℕ) (s0 : State) (i : ℕ) (s : State) : Prop where
  bN : BaseN M K hb s.N
  n8 : s.N 8 = i + 1
  n10 : s.N 10 = Aof hb K + 9 * i
  r1 : s.R 1 = (ccOf K).mu
  r8 : s.R 8 = b2r (seqU K w u i)
  r9 : s.R 9 = xP (ccOf K).mu (seqU K w u) i
  rec0 : ∀ k < M, s.R (Aof hb K + 9 * k) = P0v (wv w k)
  rec1 : ∀ k < M, s.R (Aof hb K + 9 * k + 1) = P1v (wv w k)
  rec2 : ∀ k < M, s.R (Aof hb K + 9 * k + 2) = ESf K k
  rec3 : ∀ k < M, s.R (Aof hb K + 9 * k + 3) = EDf K k
  b00 : ∀ k ≤ M, s.R (Aof hb K + 9 * k + 4) = (BU K w k).b00
  b10 : ∀ k ≤ M, s.R (Aof hb K + 9 * k + 5) = (BU K w k).b10
  b01 : ∀ k ≤ M, s.R (Aof hb K + 9 * k + 6) = (BU K w k).b01
  b11 : ∀ k ≤ M, s.R (Aof hb K + 9 * k + 7) = (BU K w k).b11
  ob : ∀ k ≤ i, s.R (Aof hb K + 9 * k + 8) = dU K w u k
  f : Fr M K hb s0 s

lemma Inv8.of_RN {K : CycleParameters M} {w : Fin M → Field} {u : ℕ → ℝ} {hb : ℕ} {s0 : State} {k : ℕ} {s s' : State}
    (h : Inv8 K w u hb s0 k s) (hR : s'.R = s.R) (hN : s'.N = s.N) : Inv8 K w u hb s0 k s' := by
  obtain ⟨a, b, c, d, e, f, g, h1, h2, h3, h4, h5, h6, h7, h8, ⟨f1, f2⟩⟩ := h
  rw [← hR, ← hN] at *
  exact ⟨a, b, c, d, e, f, g, h1, h2, h3, h4, h5, h6, h7, h8, ⟨f1, f2⟩⟩

variable {hb : ℕ} {s0 : State}

set_option maxHeartbeats 8000000 in
lemma fwd0_eff (K : CycleParameters M) (w : Fin M → Field) (ω : Tape) (u : ℕ → ℝ) (t : ℕ) (s : State)
    (hM : 3 ≤ M) (hb10 : 10 ≤ hb) (hs : Inv6 K w hb s0 M s) (hu : (ω (t + 11)).2 = u 0) :
    Inv8 K w u hb s0 0 ⟨332, (runList b_fwd00 ω t ⟨307, s.R, s.N⟩).R,
      (runList b_fwd00 ω t ⟨307, s.R, s.N⟩).N⟩ := by
  have hbN := hs.bN
  have hL := Lof_ge K hM
  have hA : Aof hb K = hb + Lof K := rfl
  have hA20 : 20 ≤ Aof hb K := by omega
  have hAs : ∀ c : ℕ, c < 10 → ∀ y, (c = Aof hb K + y ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
  have hAs' : ∀ c : ℕ, c < 10 → ∀ y, (Aof hb K + y = c ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
  have hn10 : s.N 10 = Aof hb K := by rw [hs.n10]; simp
  have hB0 : s.R (Aof hb K + 4) = (BU K w 0).b00 := by simpa using hs.b00 0 (by omega) (by omega)
  have hB1 : s.R (Aof hb K + 5) = (BU K w 0).b10 := by simpa using hs.b10 0 (by omega) (by omega)
  have hB3 : s.R (Aof hb K + 7) = (BU K w 0).b11 := by simpa using hs.b11 0 (by omega) (by omega)
  have hc0 : ∀ σ : ℕ → Bool, cP K w 0 σ = ((1 - (ccOf K).mu) * (BU K w 0).b11 + (ccOf K).mu * (BU K w 0).b10) /
      ((1 - (ccOf K).mu) * (BU K w 0).b11 + (ccOf K).mu * (BU K w 0).b10 + (BU K w 0).b00) := by
    intro σ; simp [cP]
  have hs0 : seqU K w u 0 = decide (u 0 - ((1 - (ccOf K).mu) * (BU K w 0).b11 + (ccOf K).mu * (BU K w 0).b10) /
      ((1 - (ccOf K).mu) * (BU K w 0).b11 + (ccOf K).mu * (BU K w 0).b10 + (BU K w 0).b00) < 0) := by
    rw [seqU_eq, hc0]
  simp (config := {decide := true}) only [b_fwd00, runList, stepI, Function.update_apply, ite_true, ite_false,
    hbN.n2, hbN.n3, hbN.n13, hbN.n16, hbN.n17, hbN.n18, hbN.n19, hbN.n20, hbN.n21, hbN.n22, hn10, hs.n8, Nat.add_zero,
    Nat.add_assoc, hs.r1, hs.r2, hB0, hB1, hB3, hu, hAs 0 (by decide), hAs 1 (by decide), hAs 2 (by decide), hAs 3 (by decide), hAs 4 (by decide), hAs 5 (by decide), hAs 6 (by decide), hAs 7 (by decide), hAs 8 (by decide), hAs 9 (by decide), hAs' 0 (by decide), hAs' 1 (by decide), hAs' 2 (by decide), hAs' 3 (by decide), hAs' 4 (by decide), hAs' 5 (by decide), hAs' 6 (by decide), hAs' 7 (by decide), hAs' 8 (by decide), hAs' 9 (by decide)]
  constructor
  case bN => (repeat (apply BaseN.upd _ _ _ (by decide))); exact hbN
  all_goals try simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false,
    Nat.add_zero, Nat.add_assoc, hAs 0 (by decide), hAs 1 (by decide), hAs 2 (by decide), hAs 3 (by decide), hAs 4 (by decide), hAs 5 (by decide), hAs 6 (by decide), hAs 7 (by decide), hAs 8 (by decide), hAs 9 (by decide), hAs' 0 (by decide), hAs' 1 (by decide), hAs' 2 (by decide), hAs' 3 (by decide), hAs' 4 (by decide), hAs' 5 (by decide), hAs' 6 (by decide), hAs' 7 (by decide), hAs' 8 (by decide), hAs' 9 (by decide)]
  all_goals try (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
  case f =>
    constructor
    · intro x hx1 hx2; simp only [Function.update_apply]; (repeat rw [if_neg (by omega)]); exact hs.f.fr x hx1 hx2
    · intro r hr; simp only [Function.update_apply]; (repeat rw [if_neg (by omega)]); exact hs.f.nfr r hr
  case n10 => rw [hn10]; simp
  case r1 => exact hs.r1
  case r8 => simp only [add_zero]; rw [floor_ind, hs0]
  case r9 => rw [floor_ind]; simp only [xP]; rw [hs0]
  case rec0 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); exact hs.rec0 k hk
  case rec1 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.rec1 k hk
  case rec2 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.rec2 k hk
  case rec3 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.rec3 k hk
  case b00 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.b00 k (by omega) hk
  case b10 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.b10 k (by omega) hk
  case b01 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.b01 k (by omega) hk
  case b11 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.b11 k (by omega) hk
  case ob =>
    intro k hk
    obtain rfl : k = 0 := by omega
    simp only [Nat.mul_zero, Nat.zero_add, ite_true]
    unfold dU; rw [hc0]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 16000000 in
lemma fwd_step (K : CycleParameters M) (w : Fin M → Field) (ω : Tape) (u : ℕ → ℝ) (i : ℕ) (s : State) (t : ℕ)
    (hu : (ω (t + 65)).2 = u (i + 1))
    (hM : 3 ≤ M) (hb10 : 10 ≤ hb) (hs : Inv8 K w u hb s0 i s) (hi : i + 1 < M) :
    Inv8 K w u hb s0 (i + 1) ⟨332, (runList b_fwdBody0 ω t ⟨334, s.R, s.N⟩).R,
      (runList b_fwdBody0 ω t ⟨334, s.R, s.N⟩).N⟩ := by
  have hbN := hs.bN
  have hL := Lof_ge K hM
  have hA : Aof hb K = hb + Lof K := rfl
  have hA20 : 20 ≤ Aof hb K := by omega
  have hAs : ∀ c : ℕ, c < 10 → ∀ y, (c = Aof hb K + y ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
  have hAs' : ∀ c : ℕ, c < 10 → ∀ y, (Aof hb K + y = c ↔ False) := fun c hc y => ⟨fun h => by omega, False.elim⟩
  have hP0 : s.R (Aof hb K + 9 * i) = P0v (wv w i) := hs.rec0 i (by omega)
  have hP1 : s.R (Aof hb K + (9 * i + 1)) = P1v (wv w i) := by rw [← Nat.add_assoc]; exact hs.rec1 i (by omega)
  have hES : s.R (Aof hb K + (9 * i + 2)) = ESf K i := by rw [← Nat.add_assoc]; exact hs.rec2 i (by omega)
  have hED : s.R (Aof hb K + (9 * i + 3)) = EDf K i := by rw [← Nat.add_assoc]; exact hs.rec3 i (by omega)
  have hB0 : s.R (Aof hb K + (9 * i + (9 + 4))) = (BU K w (i + 1)).b00 := by
    rw [show Aof hb K + (9 * i + (9 + 4)) = Aof hb K + 9 * (i + 1) + 4 by ring]; exact hs.b00 (i + 1) (by omega)
  have hB1 : s.R (Aof hb K + (9 * i + (9 + 5))) = (BU K w (i + 1)).b10 := by
    rw [show Aof hb K + (9 * i + (9 + 5)) = Aof hb K + 9 * (i + 1) + 5 by ring]; exact hs.b10 (i + 1) (by omega)
  have hB2 : s.R (Aof hb K + (9 * i + (9 + 6))) = (BU K w (i + 1)).b01 := by
    rw [show Aof hb K + (9 * i + (9 + 6)) = Aof hb K + 9 * (i + 1) + 6 by ring]; exact hs.b01 (i + 1) (by omega)
  have hB3 : s.R (Aof hb K + (9 * i + (9 + 7))) = (BU K w (i + 1)).b11 := by
    rw [show Aof hb K + (9 * i + (9 + 7)) = Aof hb K + 9 * (i + 1) + 7 by ring]; exact hs.b11 (i + 1) (by omega)
  have hdP : ∀ d : ℝ, d = dU K w u (i + 1) →
      (0:ℝ) - ((Int.floor (d / (d * d + 1)) : ℤ) : ℝ) = b2r (seqU K w u (i + 1)) := by
    intro d hd; rw [floor_ind, hd, seqU_eq]; rfl
  simp (config := {decide := true}) only [b_fwdBody0, runList, stepI, Function.update_apply, ite_true, ite_false,
    hbN.n2, hbN.n3, hbN.n13, hbN.n16, hbN.n17, hbN.n18, hbN.n19, hbN.n20, hbN.n21, hbN.n22, hs.n10, hs.n8, Nat.add_zero,
    Nat.add_assoc, Nat.reduceAdd, hu, hs.r1, hs.r8, hs.r9, hP0, hP1, hES, hED, hB0, hB1, hB2, hB3, hAs 0 (by decide), hAs 1 (by decide), hAs 2 (by decide), hAs 3 (by decide), hAs 4 (by decide), hAs 5 (by decide), hAs 6 (by decide), hAs 7 (by decide), hAs 8 (by decide), hAs 9 (by decide), hAs' 0 (by decide), hAs' 1 (by decide), hAs' 2 (by decide), hAs' 3 (by decide), hAs' 4 (by decide), hAs' 5 (by decide), hAs' 6 (by decide), hAs' 7 (by decide), hAs' 8 (by decide), hAs' 9 (by decide)]
  constructor
  case bN => (repeat (apply BaseN.upd _ _ _ (by decide))); exact hbN
  all_goals try simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false,
    Nat.add_zero, Nat.add_assoc, hAs 0 (by decide), hAs 1 (by decide), hAs 2 (by decide), hAs 3 (by decide), hAs 4 (by decide), hAs 5 (by decide), hAs 6 (by decide), hAs 7 (by decide), hAs 8 (by decide), hAs 9 (by decide), hAs' 0 (by decide), hAs' 1 (by decide), hAs' 2 (by decide), hAs' 3 (by decide), hAs' 4 (by decide), hAs' 5 (by decide), hAs' 6 (by decide), hAs' 7 (by decide), hAs' 8 (by decide), hAs' 9 (by decide)]
  all_goals try (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
  case f =>
    constructor
    · intro x hx1 hx2; simp only [Function.update_apply]; (repeat rw [if_neg (by omega)]); exact hs.f.fr x hx1 hx2
    · intro r hr; simp only [Function.update_apply]; (repeat rw [if_neg (by omega)]); exact hs.f.nfr r hr
  case n10 => ring
  case r1 => exact hs.r1
  case r8 =>
    simp only [add_zero]
    rw [hdP _ (by unfold dU cP; simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, if_false])]
  case r9 =>
    rw [hdP _ (by unfold dU cP; simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, if_false])]
    rfl
  case rec0 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); exact hs.rec0 k hk
  case rec1 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.rec1 k hk
  case rec2 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.rec2 k hk
  case rec3 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.rec3 k hk
  case b00 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.b00 k hk
  case b10 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.b10 k hk
  case b01 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.b01 k hk
  case b11 => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.b11 k hk
  case ob =>
    intro k hk
    by_cases hki : k = i + 1
    · subst hki
      rw [if_pos (by ring)]
      unfold dU cP; simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, if_false]
    · (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.ob k (by omega)

end Phase7b

section Phase8
variable {M : ℕ}

def T8 (M : ℕ) : ℕ := T6 M + 25 + ((M - 1) * (87 + 2) + 2)
def T9 (M : ℕ) : ℕ := T8 M + 3 + (M * (5 + 2) + 2)

def uOf (ω : Tape) (t0 M : ℕ) : ℕ → ℝ := fun k => (ω (t0 + tauP M k)).2

lemma phase8 {P : RAMProgram} (hP : Agree P) (K : CycleParameters M) (w : Fin M → Field) (hM : 3 ≤ M)
    (hv : ValidCycle K w) (ω : Tape) (t0 : ℕ) (s0 : State) (hb ob : ℕ) (hpre : SPre K w hb ob s0) :
    let s := exec P ω t0 s0 (T8 M)
    s.pc = 422 ∧ Inv8 K w (uOf ω t0 M) hb s0 (M - 1) s := by
  intro s
  have hb10 : 10 ≤ hb := by have := hpre.ob10; have := hpre.obhb; omega
  have hp6 := phase6 hP K w hM hv ω t0 s0 hb ob hpre
  set s6 := exec P ω t0 s0 (T6 M) with hs6
  have hpc6 : s6.pc = 307 := hp6.1
  have e : s = exec P ω (t0 + T6 M) s6 (25 + ((M - 1) * (b_fwdBody0.length + 2) + 2)) := by
    rw [len_fwdBody0]; show exec P ω t0 s0 (T8 M) = _
    rw [show T8 M = T6 M + (25 + ((M - 1) * (87 + 2) + 2)) by unfold T8; ring, exec_add]
  rw [runP hP ω _ _ _ split_fwd00 str_fwd00 25 len_fwd00 307 prelen_fwd00 (by norm_num)
    (by norm_num) _ _ _ hpc6] at e
  have hs6' : s6 = ⟨307, s6.R, s6.N⟩ := by rw [state_eta s6, hpc6]
  rw [hs6'] at e
  set s7 := runList b_fwd00 ω (t0 + T6 M) ⟨307, s6.R, s6.N⟩ with hs7
  have hinv0 : Inv8 K w (uOf ω t0 M) hb s0 0 ⟨332, s7.R, s7.N⟩ :=
    fwd0_eff K w ω (uOf ω t0 M) (t0 + T6 M) s6 hM hb10 hp6.2
      (by show _ = (ω (t0 + tauP M 0)).2; rw [show tauP M 0 = T6 M + 11 from if_pos rfl, Nat.add_assoc])
  have hpc7 : s7.pc = 332 := by rw [hs7, runList_pc ω _ _ _ str_fwd00, len_fwd00]
  have hs7' : s7 = ⟨332, s7.R, s7.N⟩ := by rw [state_eta s7, hpc7]
  rw [hs7'] at e
  have hall : ∀ i ≤ M - 1, Inv8 K w (uOf ω t0 M) hb s0 i
      (loopIter b_fwdBody0 ω 332 i (t0 + T6 M + 25) ⟨332, s7.R, s7.N⟩) := by
    intro i hi
    have := loopIter_inv b_fwdBody0 ω 332 (t0 + T6 M + 25) (M - 1) (Inv8 K w (uOf ω t0 M) hb s0)
      (fun j s hs hj => fwd_step K w ω (uOf ω t0 M) j s _
        (by simp only [uOf, tauP, if_neg (Nat.succ_ne_zero j), len_fwdBody0]; congr 2; omega)
        hM hb10 hs (by omega)) i 0 _ hinv0 (by omega)
    simpa using this
  have hloop := loop_run P ω 332 422 8 0 b_fwdBody0 (getP hP get_fwdHead0) (getP hP get_fwdHead1)
    (bodyP hP _ _ _ split_fwdBody0 334 prelen_fwdBody0 (by norm_num) (by rw [len_fwdBody0]; norm_num))
    str_fwdBody0 (by rw [len_fwdBody0]; exact getP hP get_fwdJmp0) (M - 1) (t0 + T6 M + 25) _ rfl
    (fun i hi => ⟨(hall i hi).bN.n3, (hall i hi).bN.n2⟩)
    (fun i hi => by rw [(hall i hi.le).n8, (hall i hi.le).bN.n0]; omega)
    (by rw [(hall _ le_rfl).n8, (hall _ le_rfl).bN.n0]; omega)
  rw [e, hloop]
  exact ⟨rfl, (hall (M - 1) le_rfl).of_RN rfl rfl⟩

end Phase8

section Phase9
variable {M : ℕ}

structure Inv9 (K : CycleParameters M) (w : Fin M → Field) (u : ℕ → ℝ) (hb ob : ℕ) (s0 : State) (j : ℕ)
    (s : State) : Prop where
  bN : BaseN M K hb s.N
  n8 : s.N 8 = j
  n10 : s.N 10 = Aof hb K + 9 * j + 8
  n23 : s.N 23 = ob + j
  stg : ∀ k < M, s.R (Aof hb K + 9 * k + 8) = dU K w u k
  out : ∀ k < j, s.R (ob + k) = dU K w u k
  fr : ∀ x, 10 ≤ x → x < hb + Lof K → (x < ob ∨ ob + j ≤ x) → s.R x = s0.R x
  nfr : ∀ r, 24 ≤ r → s.N r = s0.N r

lemma Inv9.of_RN {K : CycleParameters M} {w : Fin M → Field} {u : ℕ → ℝ} {hb ob : ℕ} {s0 : State} {k : ℕ}
    {s s' : State} (h : Inv9 K w u hb ob s0 k s) (hR : s'.R = s.R) (hN : s'.N = s.N) :
    Inv9 K w u hb ob s0 k s' := by
  obtain ⟨a, b, c, d, e, f, g, h1⟩ := h
  rw [← hR, ← hN] at *
  exact ⟨a, b, c, d, e, f, g, h1⟩

set_option maxHeartbeats 4000000 in
lemma out_step (K : CycleParameters M) (w : Fin M → Field) (u : ℕ → ℝ) (hb ob : ℕ) (s0 : State) (ω : Tape)
    (j t : ℕ) (s : State) (hM : 3 ≤ M) (hob : 10 ≤ ob) (hobhb : ob + M ≤ hb)
    (hs : Inv9 K w u hb ob s0 j s) (hj : j < M) :
    Inv9 K w u hb ob s0 (j + 1) ⟨425, (runList b_outBody0 ω t ⟨427, s.R, s.N⟩).R,
      (runList b_outBody0 ω t ⟨427, s.R, s.N⟩).N⟩ := by
  have hbN := hs.bN
  have hL := Lof_ge K hM
  have hA : Aof hb K = hb + Lof K := rfl
  have hOB : s.R (Aof hb K + (9 * j + 8)) = dU K w u j := by rw [← Nat.add_assoc]; exact hs.stg j hj
  simp (config := {decide := true}) only [b_outBody0, runList, stepI, Function.update_apply, ite_true, ite_false,
    hbN.n2, hbN.n13, hs.n10, hs.n23, hs.n8, Nat.add_assoc, hOB]
  constructor
  case bN => (repeat (apply BaseN.upd _ _ _ (by decide))); exact hbN
  all_goals try simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false, Nat.add_assoc]
  all_goals try (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
  case n10 => ring
  case stg => intro k hk; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); rw [← Nat.add_assoc]; exact hs.stg k hk
  case out =>
    intro k hk
    by_cases hkj : k = j
    · subst hkj; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
    · (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); exact hs.out k (by omega)
  case fr =>
    intro x hx1 hx2 hx3
    (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
    exact hs.fr x hx1 hx2 (by omega)
  case nfr =>
    intro r hr
    (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)]))
    exact hs.nfr r hr

lemma sampler_run {P : RAMProgram} (hP : Agree P) (K : CycleParameters M) (w : Fin M → Field) (hM : 3 ≤ M)
    (hv : ValidCycle K w) (ω : Tape) (t0 : ℕ) (s0 : State) (hb ob : ℕ) (hpre : SPre K w hb ob s0) :
    let s := exec P ω t0 s0 (T9 M)
    s.pc = 433 ∧ (∀ k < M, s.R (ob + k) = dU K w (uOf ω t0 M) k) ∧
      (∀ x, 10 ≤ x → x < hb + Lof K → (x < ob ∨ ob + M ≤ x) → s.R x = s0.R x) ∧
      (∀ r, 24 ≤ r → s.N r = s0.N r) ∧ s.N 2 = 1 ∧ s.N 3 = 0 := by
  intro s
  have hp8 := phase8 hP K w hM hv ω t0 s0 hb ob hpre
  set s8 := exec P ω t0 s0 (T8 M) with hs8
  have hpc8 : s8.pc = 422 := hp8.1
  have h8 := hp8.2
  have e : s = exec P ω (t0 + T8 M) s8 (3 + (M * (b_outBody0.length + 2) + 2)) := by
    rw [len_outBody0]; show exec P ω t0 s0 (T9 M) = _
    rw [show T9 M = T8 M + (3 + (M * (5 + 2) + 2)) by unfold T9; ring, exec_add]
  rw [runP hP ω _ _ _ split_outPre0 str_outPre0 3 len_outPre0 422 prelen_outPre0 (by norm_num)
    (by norm_num) _ _ _ hpc8] at e
  have hs8' : s8 = ⟨422, s8.R, s8.N⟩ := by rw [state_eta s8, hpc8]
  rw [hs8'] at e
  set s9 := runList b_outPre0 ω (t0 + T8 M) ⟨422, s8.R, s8.N⟩ with hs9
  have h25 : s8.N 25 = ob := by rw [h8.f.nfr 25 (by norm_num)]; exact hpre.n25
  have hinv0 : Inv9 K w (uOf ω t0 M) hb ob s0 0 ⟨425, s9.R, s9.N⟩ := by
    have hbN := h8.bN
    rw [hs9]
    simp (config := {decide := true}) only [b_outPre0, runList, stepI, Function.update_apply, ite_true, ite_false,
      hbN.n3, hbN.n4, hbN.n6, hbN.n22, h25]
    constructor
    case bN => (repeat (apply BaseN.upd _ _ _ (by decide))); exact hbN
    all_goals try simp (config := {decide := true}) only [Function.update_apply, ite_true, ite_false]
    case n10 => simp [Aof]
    case stg => intro k hk; exact h8.ob k (by omega)
    case out => intro k hk; omega
    case fr => intro x hx1 hx2 _; exact h8.f.fr x hx1 hx2
    case nfr => intro r hr; (repeat (first | rw [if_pos (by omega)] | rw [if_neg (by omega)])); exact h8.f.nfr r hr
  have hpc9 : s9.pc = 425 := by rw [hs9, runList_pc ω _ _ _ str_outPre0, len_outPre0]
  have hs9' : s9 = ⟨425, s9.R, s9.N⟩ := by rw [state_eta s9, hpc9]
  rw [hs9'] at e
  have hall : ∀ i ≤ M, Inv9 K w (uOf ω t0 M) hb ob s0 i
      (loopIter b_outBody0 ω 425 i (t0 + T8 M + 3) ⟨425, s9.R, s9.N⟩) := by
    intro i hi
    have := loopIter_inv b_outBody0 ω 425 (t0 + T8 M + 3) M (Inv9 K w (uOf ω t0 M) hb ob s0)
      (fun j s hs hj => out_step K w _ hb ob s0 ω j _ s hM hpre.ob10 hpre.obhb hs hj) i 0 _ hinv0 (by omega)
    simpa using this
  have hloop := loop_run P ω 425 433 8 0 b_outBody0 (getP hP get_outHead0) (getP hP get_outHead1)
    (bodyP hP _ _ _ split_outBody0 427 prelen_outBody0 (by norm_num) (by rw [len_outBody0]; norm_num))
    str_outBody0 (by rw [len_outBody0]; exact getP hP get_outJmp0) M (t0 + T8 M + 3) _ rfl
    (fun i hi => ⟨(hall i hi).bN.n3, (hall i hi).bN.n2⟩)
    (fun i hi => by rw [(hall i hi.le).n8, (hall i hi.le).bN.n0]; exact hi)
    (by rw [(hall _ le_rfl).n8, (hall _ le_rfl).bN.n0]; exact lt_irrefl _)
  rw [e, hloop]
  have hf := hall M le_rfl
  exact ⟨rfl, hf.out, hf.fr, hf.nfr, hf.bN.n2, hf.bN.n3⟩

end Phase9

end TFIMPhaseDiagram.Classical.S15P

end
end
section

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.S15P
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15
attribute [local instance] Classical.propDecidable

section Glue1
variable {M : ℕ}

lemma P0v_eq (f : Field) : P0v f = ff f false := by
  cases f <;> simp [P0v, ff, ftag, fval, spin] <;> norm_num

lemma P1v_eq (f : Field) : P1v f = ff f true := by
  cases f <;> simp [P1v, ff, ftag, fval, spin] <;> norm_num

lemma wv_fin (w : Fin M → Field) (k : ℕ) (hk : k < M) : wv w k = w ⟨k, hk⟩ := by simp [wv, hk]

lemma P0v_phi (w : Fin M → Field) (k : ℕ) (hk : k < M) : P0v (wv w k) = phiF w k false := by
  rw [wv_fin w k hk, P0v_eq]; simp [phiF, hk]

lemma P1v_phi (w : Fin M → Field) (k : ℕ) (hk : k < M) : P1v (wv w k) = phiF w k true := by
  rw [wv_fin w k hk, P1v_eq]; simp [phiF, hk]

lemma BU_cyc (K : CycleParameters M) (w : Fin M → Field) (hM : 1 ≤ M) (hmu : (ccOf K).mu = 0) :
    ∀ d k, k + d = M - 1 →
      (BU K w k).b00 = beta (Fc w (ESf K) (EDf K)) (Lc w (ESf K) (EDf K)) gc M k false false ∧
      (BU K w k).b10 = beta (Fc w (ESf K) (EDf K)) (Lc w (ESf K) (EDf K)) gc M k true false ∧
      (BU K w k).b01 = beta (Fc w (ESf K) (EDf K)) (Lc w (ESf K) (EDf K)) gc M k false true ∧
      (BU K w k).b11 = beta (Fc w (ESf K) (EDf K)) (Lc w (ESf K) (EDf K)) gc M k true true := by
  intro d
  induction d with
  | zero =>
    intro k hk
    have hk' : k = M - 1 := by omega
    subst hk'
    rw [BU_lt K w _ (by omega), show M - 1 + 1 = M by omega, BU_M]
    simp only [bstep, hmu, beta_last _ _ _ _ _ hM, Lc, Eab, P0v_phi w _ (by omega : M - 1 < M),
      P1v_phi w _ (by omega : M - 1 < M)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring
  | succ d ih =>
    intro k hk
    obtain ⟨h0, h1, h2, h3⟩ := ih (k + 1) (by omega)
    rw [BU_lt K w _ (by omega)]
    simp only [bstep, hmu, beta_step (M := M) _ _ _ k (by omega), Fintype.sum_bool, Fc, gc, Eab, ← h0, ← h1, ← h2, ← h3,
      P0v_phi w _ (by omega : k < M), P1v_phi w _ (by omega : k < M)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp <;> ring

end Glue1

section Glue2
variable {M : ℕ}

lemma BU_jump (K : CycleParameters M) (w : Fin M → Field) (hM : 1 ≤ M) (hmu : (ccOf K).mu = 1)
    (hES : ∀ k < M, ESf K k = 1) (hED : ∀ k, k + 1 < M → EDf K k = 1) (hEDl : EDf K (M - 1) = 0) :
    ∀ d k, k + d = M - 1 →
      (BU K w k).b00 = beta (Fj w) (Lj w) gj M k false false ∧
      (BU K w k).b10 = beta (Fj w) (Lj w) gj M k true false ∧
      (BU K w k).b01 = beta (Fj w) (Lj w) gj M k false true ∧
      (BU K w k).b11 = beta (Fj w) (Lj w) gj M k true true := by
  intro d
  induction d with
  | zero =>
    intro k hk
    have hk' : k = M - 1 := by omega
    subst hk'
    rw [BU_lt K w _ (by omega), show M - 1 + 1 = M by omega, BU_M]
    simp only [bstep, hmu, beta_last _ _ _ _ _ hM, Lj, hES (M - 1) (by omega), hEDl,
      P0v_phi w _ (by omega : M - 1 < M), P1v_phi w _ (by omega : M - 1 < M)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  | succ d ih =>
    intro k hk
    obtain ⟨h0, h1, h2, h3⟩ := ih (k + 1) (by omega)
    rw [BU_lt K w _ (by omega)]
    have hg : ∀ x a b : Bool, gj k x a b = (if a = b then x else true) := by
      intro x a b; cases x <;> cases a <;> cases b <;> rfl
    simp (config := {decide := true}) only [bstep, hmu, beta_step (M := M) _ _ _ k (by omega), Fintype.sum_bool,
      Fj, hg, ite_true, ite_false, ← h0, ← h1, ← h2, ← h3,
      P0v_phi w _ (by omega : k < M), P1v_phi w _ (by omega : k < M), hES k (by omega), hED k (by omega)]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

end Glue2

section Glue3
variable {M : ℕ}

lemma xP_zero (σ : ℕ → Bool) : ∀ j, xP 0 σ j = b2r (σ 0) := by
  intro j; induction j with
  | zero => simp [xP]
  | succ j ih => simp [xP, ih]

lemma b2r_cases (b : Bool) : (b = true ∧ b2r b = 1) ∨ (b = false ∧ b2r b = 0) := by
  cases b <;> simp [b2r]

lemma cP_cab_cyc (K : CycleParameters M) (w : Fin M → Field) (hM : 1 ≤ M) (hmu : (ccOf K).mu = 0)
    (k : ℕ) (hk : k < M) (σ : ℕ → Bool) (s : Spins M) (hs : ∀ j < M, sp s j = σ j) :
    cP K w k σ = cab (Fc w (ESf K) (EDf K)) (Lc w (ESf K) (EDf K)) x0c gc M k s := by
  have hB := fun k (hk : k < M) => BU_cyc K w hM hmu (M - 1 - k) k (by omega)
  unfold cP cab
  by_cases hk0 : k = 0
  · subst hk0
    simp only [if_true, hmu]
    obtain ⟨h0, h1, h2, h3⟩ := hB 0 (by omega)
    rw [h0, h1, h3]
    simp [x0c]
  · simp only [hk0, if_false, hmu]
    obtain ⟨h0, h1, h2, h3⟩ := hB k hk
    rw [h0, h1, h2, h3, xP_zero, hid_cyc, hs (k - 1) (by omega), hs 0 (by omega),
      P0v_phi w _ (by omega : k - 1 < M), P1v_phi w _ (by omega : k - 1 < M)]
    simp only [Fc, Eab, gc]
    cases σ (k - 1) <;> cases σ 0 <;> simp [b2r] <;> ring_nf

end Glue3

section Glue4
variable {M : ℕ}

lemma xP_one (σ : ℕ → Bool) (s : Spins M) (hs : ∀ j < M, sp s j = σ j) :
    ∀ j < M, xP 1 σ j = b2r (hid x0j gj s j) := by
  intro j
  induction j with
  | zero => intro _; simp [xP, hid, x0j, b2r]
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    simp only [xP, hid, gj, h1, hs j (by omega), hs (j + 1) hj]
    cases hid x0j gj s j <;> cases σ j <;> cases σ (j + 1) <;> simp [b2r]

lemma cP_cab_jump (K : CycleParameters M) (w : Fin M → Field) (hM : 1 ≤ M) (hmu : (ccOf K).mu = 1)
    (hES : ∀ k < M, ESf K k = 1) (hED : ∀ k, k + 1 < M → EDf K k = 1) (hEDl : EDf K (M - 1) = 0)
    (k : ℕ) (hk : k < M) (σ : ℕ → Bool) (s : Spins M) (hs : ∀ j < M, sp s j = σ j) :
    cP K w k σ = cab (Fj w) (Lj w) x0j gj M k s := by
  have hB := fun k (hk : k < M) => BU_jump K w hM hmu hES hED hEDl (M - 1 - k) k (by omega)
  unfold cP cab
  by_cases hk0 : k = 0
  · subst hk0
    simp only [if_true, hmu]
    obtain ⟨h0, h1, h2, h3⟩ := hB 0 (by omega)
    rw [h0, h1, h3]
    simp [x0j]
  · simp only [hk0, if_false, hmu]
    obtain ⟨h0, h1, h2, h3⟩ := hB k hk
    rw [h0, h1, h2, h3, xP_one σ s hs (k - 1) (by omega), hs (k - 1) (by omega),
      P0v_phi w _ (by omega : k - 1 < M), P1v_phi w _ (by omega : k - 1 < M),
      hES (k - 1) (by omega), hED (k - 1) (by omega)]
    simp only [Fj, gj]
    cases hid x0j gj s (k - 1) <;> cases σ (k - 1) <;> simp [b2r] <;> ring_nf

end Glue4

section Glue5
variable {M : ℕ}

lemma wgt_cyc_congr (hM : 1 ≤ M) (w : Fin M → Field) (Es Ed Es' Ed' : ℕ → ℝ)
    (h1 : ∀ k < M, Es k = Es' k) (h2 : ∀ k < M, Ed k = Ed' k) (s : Spins M) :
    wgt (Fc w Es Ed) (Lc w Es Ed) x0c gc s = wgt (Fc w Es' Ed') (Lc w Es' Ed') x0c gc s := by
  rw [wgt_cyc hM, wgt_cyc hM]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  simp only [Eab]; rw [h1 k k.isLt, h2 k k.isLt]

lemma wgt_cyc_exp (hM : 1 ≤ M) (w : Fin M → Field) (Es Ed : ℕ → ℝ) (Kf : Fin M → ℝ)
    (h1 : ∀ k : Fin M, Es k = Real.exp (Kf k)) (h2 : ∀ k : Fin M, Ed k = Real.exp (-Kf k)) (s : Spins M) :
    wgt (Fc w Es Ed) (Lc w Es Ed) x0c gc s = cycleWeight Kf w s := by
  rw [wgt_cycleWeight hM Kf w s]
  apply wgt_cyc_congr hM
  · intro k hk; rw [h1 ⟨k, hk⟩]; simp [hk]
  · intro k hk; rw [h2 ⟨k, hk⟩]; simp [hk]

lemma normalize_smul {A : Type} [Fintype A] (f : A → ℝ) (c : ℝ) (hc : c ≠ 0) :
    normalize (fun x => c * f x) = normalize f := by
  funext x
  unfold normalize
  rw [← Finset.mul_sum]
  by_cases h : ∑ y, f y = 0
  · simp [h]
  · field_simp

lemma cv_eq (M : ℕ) (η : ℝ) : cv M η = coupling M η := by
  unfold cv coupling
  rw [Real.cosh_eq, Real.sinh_eq, zero_sub]
  rw [show (Real.exp (η / M) + Real.exp (-(η / M))) / 2 / ((Real.exp (η / M) - Real.exp (-(η / M))) / 2) =
    (Real.exp (η / M) + Real.exp (-(η / M))) / (Real.exp (η / M) - Real.exp (-(η / M))) by
    rw [div_div_div_cancel_right₀ (by norm_num : (2:ℝ) ≠ 0)]]
  ring

end Glue5

section Glue6
variable {M : ℕ}

lemma tauP_inj (t0 : ℕ) : Function.Injective (fun k : Fin M => t0 + tauP M k.val) := by
  intro a b h
  simp only [tauP] at h
  apply Fin.ext
  split_ifs at h with h1 h2 h2 <;> omega

lemma phiF_nonneg (w : Fin M → Field) (k : ℕ) (a : Bool) : 0 ≤ phiF w k a := by
  unfold phiF; split_ifs
  · exact ff_nonneg _ _
  · rfl

lemma sp_out (t0 : ℕ) (K : CycleParameters M) (w : Fin M → Field) (out : Tape → Spins M)
    (hout : ∀ ω k, out ω k = seqU K w (uOf ω t0 M) k.val) (ω : Tape) : ∀ j < M, sp (out ω) j = seqU K w (uOf ω t0 M) j := by
  intro j hj; unfold sp; rw [dif_pos hj, hout]

lemma hout_seq (t0 : ℕ) (K : CycleParameters M) (w : Fin M → Field) (out : Tape → Spins M)
    (hout : ∀ ω k, out ω k = seqU K w (uOf ω t0 M) k.val) (c : ℕ → Spins M → ℝ)
    (hc : ∀ ω (k : Fin M), cP K w k.val (seqU K w (uOf ω t0 M)) = c k.val (out ω)) :
    ∀ ω k, out ω k = decide ((ω ((fun k : Fin M => t0 + tauP M k.val) k)).2 - c k.val (out ω) < 0) := by
  intro ω k
  rw [hout, seqU_eq, hc]; rfl

lemma law_cyc (t0 : ℕ) (K : CycleParameters M) (w : Fin M → Field) (hM : 3 ≤ M) (hmu : (ccOf K).mu = 0)
    (hnn : ∀ k < M, 0 ≤ ESf K k ∧ 0 ≤ EDf K k) (κ : ℝ) (hκ : 0 < κ)
    (hspec : ∀ s, specWeight K w s = κ * wgt (Fc w (ESf K) (EDf K)) (Lc w (ESf K) (EDf K)) x0c gc s)
    (hv : ValidCycle K w) (out : Tape → Spins M) (hout : ∀ ω k, out ω k = seqU K w (uOf ω t0 M) k.val)
    (hm : Measurable out) : tapeLaw.map out = specLaw K w := by
  have hM1 : 1 ≤ M := by omega
  have hF : ∀ k x a b, 0 ≤ Fc w (ESf K) (EDf K) k x a b := by
    intro k x a b; unfold Fc
    by_cases hk : k < M
    · apply mul_nonneg (phiF_nonneg w k a); unfold Eab; split_ifs
      · exact (hnn k hk).1
      · exact (hnn k hk).2
    · simp [phiF, hk]
  have hL : ∀ a x, 0 ≤ Lc w (ESf K) (EDf K) a x := fun a x => hF (M - 1) x a x
  have hZ : 0 < ∑ s : Spins M, wgt (Fc w (ESf K) (EDf K)) (Lc w (ESf K) (EDf K)) x0c gc s := by
    have h := hv.2
    simp only [hspec, ← Finset.mul_sum] at h
    exact pos_of_mul_pos_right h hκ.le
  rw [sampler_law _ _ _ _ hM1 hF hL hZ (fun k : Fin M => t0 + tauP M k.val) (tauP_inj t0) out
    (hout_seq t0 K w out hout _ (fun ω k => cP_cab_cyc K w hM1 hmu k.val k.isLt _ _ (sp_out t0 K w out hout ω))) hm]
  unfold specLaw specProb
  congr 1
  rw [show specWeight K w = fun s => κ * wgt (Fc w (ESf K) (EDf K)) (Lc w (ESf K) (EDf K)) x0c gc s from
    funext hspec, normalize_smul _ _ hκ.ne']

lemma law_jump (t0 : ℕ) (K : CycleParameters M) (w : Fin M → Field) (hM : 3 ≤ M) (hmu : (ccOf K).mu = 1)
    (hES : ∀ k < M, ESf K k = 1) (hED : ∀ k, k + 1 < M → EDf K k = 1) (hEDl : EDf K (M - 1) = 0)
    (κ : ℝ) (hκ : 0 < κ) (hspec : ∀ s, specWeight K w s = κ * wgt (Fj w) (Lj w) x0j gj s)
    (hv : ValidCycle K w) (out : Tape → Spins M) (hout : ∀ ω k, out ω k = seqU K w (uOf ω t0 M) k.val)
    (hm : Measurable out) : tapeLaw.map out = specLaw K w := by
  have hM1 : 1 ≤ M := by omega
  have hF : ∀ k x a b, 0 ≤ Fj w k x a b := by
    intro k x a b; unfold Fj; apply mul_nonneg (phiF_nonneg w k a); split_ifs <;> norm_num
  have hL : ∀ a x, 0 ≤ Lj w a x := fun a x => phiF_nonneg w _ a
  have hZ : 0 < ∑ s : Spins M, wgt (Fj w) (Lj w) x0j gj s := by
    have h := hv.2
    simp only [hspec, ← Finset.mul_sum] at h
    exact pos_of_mul_pos_right h hκ.le
  rw [sampler_law _ _ _ _ hM1 hF hL hZ (fun k : Fin M => t0 + tauP M k.val) (tauP_inj t0) out
    (hout_seq t0 K w out hout _ (fun ω k => cP_cab_jump K w hM1 hmu hES hED hEDl k.val k.isLt _ _
      (sp_out t0 K w out hout ω))) hm]
  unfold specLaw specProb
  congr 1
  rw [show specWeight K w = fun s => κ * wgt (Fj w) (Lj w) x0j gj s from funext hspec,
    normalize_smul _ _ hκ.ne']

end Glue6

section Glue7
variable {M : ℕ}

lemma case_law (t0 : ℕ) (K : CycleParameters M) (w : Fin M → Field) (hM : 3 ≤ M) (hv : ValidCycle K w)
    (out : Tape → Spins M) (hout : ∀ ω k, out ω k = seqU K w (uOf ω t0 M) k.val) (hm : Measurable out) :
    tapeLaw.map out = specLaw K w := by
  have hM1 : 1 ≤ M := by omega
  cases K with
  | ordinary k =>
    have hEs : ∀ j : Fin M, ESf (.ordinary k : CycleParameters M) j.val = Real.exp (k j) := by
      intro j; simp [ESf, ESv, EDv, ccOf, Xof, j.isLt]
    have hEd : ∀ j : Fin M, EDf (.ordinary k : CycleParameters M) j.val = Real.exp (-k j) := by
      intro j; simp [EDf, ESv, EDv, ccOf, Xof, j.isLt]
    refine law_cyc t0 _ w hM rfl ?_ 1 one_pos ?_ hv out hout hm
    · intro j hj
      exact ⟨by rw [hEs ⟨j, hj⟩]; positivity, by rw [hEd ⟨j, hj⟩]; positivity⟩
    · intro s; rw [one_mul, wgt_cyc_exp hM1 w _ _ k hEs hEd]; rfl
  | parity η p =>
    by_cases hη : 0 < η
    · have hEs : ∀ j : Fin M, ESf (.parity η p : CycleParameters M) j.val = Real.exp (signedCoupling η p j) := by
        intro j
        simp only [ESf, ESv, EDv, ccOf, Xof, hη, if_true, signedCoupling, cv_eq]
        by_cases hj : j.val + 1 = M
        · cases p <;> simp [hj, p01]
        · simp [hj]
      have hEd : ∀ j : Fin M, EDf (.parity η p : CycleParameters M) j.val = Real.exp (-signedCoupling η p j) := by
        intro j
        simp only [EDf, ESv, EDv, ccOf, Xof, hη, if_true, signedCoupling, cv_eq]
        by_cases hj : j.val + 1 = M
        · cases p <;> simp [hj, p01]
        · simp [hj]
      refine law_cyc t0 _ w hM (by simp [ccOf, hη]) ?_ 1 one_pos ?_ hv out hout hm
      · intro j hj
        exact ⟨by rw [hEs ⟨j, hj⟩]; positivity, by rw [hEd ⟨j, hj⟩]; positivity⟩
      · intro s
        rw [one_mul, wgt_cyc_exp hM1 w _ _ _ hEs hEd]
        simp [specWeight, pathCycleWeight, hη.ne']
    · have hη0 : η = 0 := le_antisymm (not_lt.1 hη) hv.1
      subst hη0
      cases p with
      | false =>
        have hE1 : ∀ k < M, ESf (.parity 0 false : CycleParameters M) k = 1 := by
          intro k hk; simp [ESf, ESv, EDv, ccOf, p01]
        have hE2 : ∀ k < M, EDf (.parity 0 false : CycleParameters M) k = 0 := by
          intro k hk; simp [EDf, ESv, EDv, ccOf, p01]
        refine law_cyc t0 _ w hM (by simp [ccOf, p01]) ?_ (1 / 2) (by norm_num) ?_ hv out hout hm
        · intro k hk; rw [hE1 k hk, hE2 k hk]; norm_num
        · intro s
          rw [wgt_cyc_congr hM1 w _ _ (fun _ => 1) (fun _ => 0) hE1 hE2]
          exact wgt_zero_false hM1 w s
      | true =>
        refine law_jump t0 _ w hM (by simp [ccOf, p01]) ?_ ?_ ?_ (1 / (2 * M)) (by positivity) ?_ hv out hout hm
        · intro k hk; simp [ESf, ESv, EDv, ccOf, p01]
        · intro k hk; simp [EDf, ESv, EDv, ccOf, p01]; omega
        · simp [EDf, ESv, EDv, ccOf, p01]; omega
        · intro s; exact wgt_zero_true hM1 w s

end Glue7

section SLaw
variable {M : ℕ}

lemma seqU_meas (K : CycleParameters M) (w : Fin M → Field) (t0 : ℕ) :
    ∀ k, Measurable (fun ω => seqU K w (uOf ω t0 M) k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hc : (fun ω => cP K w k (seqU K w (uOf ω t0 M))) = (fun v : Fin k → Bool =>
        cP K w k (fun j => if h : j < k then v ⟨j, h⟩ else false)) ∘
          (fun ω (j : Fin k) => seqU K w (uOf ω t0 M) j.val) := by
      funext ω; simp only [Function.comp]
      apply cP_congr; intro i hi; simp [hi]
    have hm : Measurable (fun ω => cP K w k (seqU K w (uOf ω t0 M))) := by
      rw [hc]
      exact (measurable_of_countable _).comp (measurable_pi_lambda _ (fun j => ih j.val j.isLt))
    have hu : Measurable (fun ω : Tape => uOf ω t0 M k) :=
      measurable_snd.comp (measurable_pi_apply _)
    have hset : MeasurableSet {ω : Tape | uOf ω t0 M k - cP K w k (seqU K w (uOf ω t0 M)) < 0} :=
      measurableSet_lt (hu.sub hm) measurable_const
    have he : (fun ω => seqU K w (uOf ω t0 M) k) =
        fun ω => decide (uOf ω t0 M k - cP K w k (seqU K w (uOf ω t0 M)) < 0) := by
      funext ω; exact seqU_eq K w _ k
    rw [he]
    apply measurable_to_countable'
    intro b
    cases b
    · have : (fun ω => decide (uOf ω t0 M k - cP K w k (seqU K w (uOf ω t0 M)) < 0)) ⁻¹' {false} =
          {ω : Tape | uOf ω t0 M k - cP K w k (seqU K w (uOf ω t0 M)) < 0}ᶜ := by
        ext ω; simp
      rw [this]; exact hset.compl
    · have : (fun ω => decide (uOf ω t0 M k - cP K w k (seqU K w (uOf ω t0 M)) < 0)) ⁻¹' {true} =
          {ω : Tape | uOf ω t0 M k - cP K w k (seqU K w (uOf ω t0 M)) < 0} := by
        ext ω; simp
      rw [this]; exact hset

def sOut (K : CycleParameters M) (w : Fin M → Field) (t0 : ℕ) (ω : Tape) : Spins M :=
  fun k => seqU K w (uOf ω t0 M) k.val

lemma sOut_meas (K : CycleParameters M) (w : Fin M → Field) (t0 : ℕ) : Measurable (sOut K w t0) :=
  measurable_pi_lambda _ (fun k => seqU_meas K w t0 k.val)

theorem S_law (K : CycleParameters M) (w : Fin M → Field) (hM : 3 ≤ M) (hv : ValidCycle K w) (t0 : ℕ) :
    tapeLaw.map (sOut K w t0) = specLaw K w :=
  case_law t0 K w hM hv (sOut K w t0) (fun _ _ => rfl) (sOut_meas K w t0)

end SLaw

end TFIMPhaseDiagram.Classical.S15P

end
end
section

set_option autoImplicit false
set_option linter.all false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15 TFIMPhaseDiagram.Classical.S15P
attribute [local instance] Classical.propDecidable

def b_start0 : RAMProgram := [.core (.nconst 2 1)]
lemma len_start0 : b_start0.length = 1 := by simp [b_start0]
def b_start1 : RAMProgram := [.core (.nblt 3 2 451)]
lemma len_start1 : b_start1.length = 1 := by simp [b_start1]
def b_after0 : RAMProgram := [.core (.nconst 59 0)]
lemma len_after0 : b_after0.length = 1 := by simp [b_after0]
def b_CVh0 : RAMProgram := [.core (.nblt 59 27 436)]
lemma len_CVh0 : b_CVh0.length = 1 := by simp [b_CVh0]
def b_CVh1 : RAMProgram := [.core (.nblt 3 2 449)]
lemma len_CVh1 : b_CVh1.length = 1 := by simp [b_CVh1]
def b_CVb0 : RAMProgram := [.core (.nadd 78 41 59),
  .core (.rload 1 78),
  .core (.rmul 2 1 1),
  .core (.rconst 0 1),
  .core (.radd 2 2 0),
  .core (.rdiv 2 1 2),
  .truncate 2 2,
  .core (.radd 2 2 2),
  .core (.radd 2 2 0),
  .core (.nadd 78 73 59),
  .core (.rstore 78 2),
  .core (.nadd 59 59 2)]
lemma len_CVb0 : b_CVb0.length = 12 := by simp [b_CVb0]
def b_CVb1 : RAMProgram := [.core (.nblt 3 2 434)]
lemma len_CVb1 : b_CVb1.length = 1 := by simp [b_CVb1]
def b_CVa0 : RAMProgram := [.core (.nadd 57 57 2)]
lemma len_CVa0 : b_CVa0.length = 1 := by simp [b_CVa0]
def b_CVa1 : RAMProgram := [.core (.nblt 3 2 1354)]
lemma len_CVa1 : b_CVa1.length = 1 := by simp [b_CVa1]
def b_pro0 : RAMProgram := [.core (.nconst 2 1),
  .core (.nconst 3 0),
  .core (.nconst 79 2),
  .core (.nconst 80 3),
  .core (.nconst 81 4),
  .core (.nconst 82 60),
  .toIndex 26 0,
  .core (.nconst 69 0),
  .core (.nconst 60 0)]
lemma len_pro0 : b_pro0.length = 9 := by simp [b_pro0]
def b_SQh0 : RAMProgram := [.core (.nblt 60 26 462)]
lemma len_SQh0 : b_SQh0.length = 1 := by simp [b_SQh0]
def b_SQh1 : RAMProgram := [.core (.nblt 3 2 465)]
lemma len_SQh1 : b_SQh1.length = 1 := by simp [b_SQh1]
def b_SQb0 : RAMProgram := [.core (.nadd 69 69 26),
  .core (.nadd 60 60 2)]
lemma len_SQb0 : b_SQb0.length = 2 := by simp [b_SQb0]
def b_SQb1 : RAMProgram := [.core (.nblt 3 2 460)]
lemma len_SQb1 : b_SQb1.length = 1 := by simp [b_SQb1]
def b_SQa0 : RAMProgram := [.core (.nadd 33 69 80),
  .core (.nadd 33 33 26),
  .core (.nadd 33 33 26),
  .core (.nadd 63 33 2),
  .core (.nadd 63 63 26),
  .core (.nadd 29 63 82),
  .core (.nconst 60 0)]
lemma len_SQa0 : b_SQa0.length = 7 := by simp [b_SQa0]
def b_CPh0 : RAMProgram := [.core (.nblt 60 63 474)]
lemma len_CPh0 : b_CPh0.length = 1 := by simp [b_CPh0]
def b_CPh1 : RAMProgram := [.core (.nblt 3 2 479)]
lemma len_CPh1 : b_CPh1.length = 1 := by simp [b_CPh1]
def b_CPb0 : RAMProgram := [.core (.rload 0 60),
  .core (.nadd 78 29 60),
  .core (.rstore 78 0),
  .core (.nadd 60 60 2)]
lemma len_CPb0 : b_CPb0.length = 4 := by simp [b_CPb0]
def b_CPb1 : RAMProgram := [.core (.nblt 3 2 472)]
lemma len_CPb1 : b_CPb1.length = 1 := by simp [b_CPb1]
def b_CPa0c0 : RAMProgram := [.core (.nadd 78 29 33),
  .core (.rload 9 78),
  .toIndex 34 9,
  .core (.rconst 0 1),
  .core (.rsub 1 0 9),
  .core (.rconst 0 2),
  .core (.rsub 2 0 9),
  .core (.rmul 1 1 2),
  .core (.rdiv 1 1 0),
  .core (.rconst 0 1),
  .core (.rsub 2 0 1),
  .fromIndex 3 26,
  .core (.rmul 2 2 3),
  .toIndex 62 2,
  .core (.nadd 28 33 2),
  .core (.nadd 28 28 62),
  .core (.nconst 77 49),
  .core (.rstore 77 9),
  .core (.nconst 77 50),
  .core (.rstore 77 1),
  .core (.rconst 0 1),
  .core (.rsub 2 9 0),
  .core (.rmul 2 2 9),
  .core (.rconst 0 2),
  .core (.rdiv 2 2 0),
  .core (.nconst 77 51),
  .core (.rstore 77 2),
  .core (.nadd 30 29 80),
  .core (.nadd 31 30 69),
  .core (.nadd 32 31 26),
  .core (.nadd 33 32 26),
  .core (.nadd 78 29 2),
  .core (.rload 0 78),
  .core (.nconst 77 10),
  .core (.rstore 77 0),
  .core (.nadd 78 29 79),
  .core (.rload 0 78),
  .core (.nconst 77 11),
  .core (.rstore 77 0),
  .core (.nadd 35 33 2)]
lemma len_CPa0c0 : b_CPa0c0.length = 40 := by simp [b_CPa0c0]
def b_CPa0c1 : RAMProgram := [.core (.nadd 35 35 26),
  .core (.nadd 36 35 26),
  .core (.nadd 37 36 26),
  .core (.nadd 38 37 26),
  .core (.nadd 39 38 26),
  .core (.nadd 40 39 26),
  .core (.nconst 70 100),
  .core (.nadd 71 70 26),
  .core (.rconst 0 0),
  .core (.nconst 77 34),
  .core (.rstore 77 0),
  .core (.nconst 77 35),
  .core (.rstore 77 0),
  .core (.nconst 77 36),
  .core (.rstore 77 0),
  .core (.nconst 77 37),
  .core (.rstore 77 0),
  .core (.nconst 77 38),
  .core (.rstore 77 0),
  .core (.nconst 77 26),
  .core (.rstore 77 0),
  .core (.rconst 0 1),
  .core (.nconst 77 25),
  .core (.rstore 77 0),
  .core (.nconst 77 27),
  .core (.rstore 77 0),
  .core (.nadd 66 30 3),
  .core (.nconst 60 0)]
lemma len_CPa0c1 : b_CPa0c1.length = 28 := by simp [b_CPa0c1]
def b_STh0 : RAMProgram := [.core (.nblt 60 26 549)]
lemma len_STh0 : b_STh0.length = 1 := by simp [b_STh0]
def b_STh1 : RAMProgram := [.core (.nblt 3 2 778)]
lemma len_STh1 : b_STh1.length = 1 := by simp [b_STh1]
def b_STb0c0 : RAMProgram := [.core (.nadd 62 71 60),
  .core (.nstore 62 66),
  .core (.nadd 78 32 60),
  .core (.rload 1 78),
  .core (.rmul 3 1 1),
  .core (.rconst 0 1),
  .core (.radd 3 3 0),
  .core (.rdiv 3 1 3),
  .truncate 3 3,
  .core (.rconst 0 0),
  .core (.rsub 3 0 3),
  .core (.nconst 77 52),
  .core (.rstore 77 3),
  .core (.rmul 2 1 3),
  .core (.radd 2 2 2),
  .core (.rsub 2 1 2),
  .core (.nadd 78 35 60),
  .core (.rstore 78 2),
  .core (.nconst 77 36),
  .core (.rload 4 77),
  .core (.rsub 5 4 2),
  .core (.rmul 7 5 5),
  .core (.rconst 0 1),
  .core (.radd 7 7 0),
  .core (.rdiv 7 5 7),
  .truncate 7 7,
  .core (.rconst 0 0),
  .core (.rsub 7 0 7),
  .core (.rmul 7 5 7),
  .core (.radd 7 7 7),
  .core (.rsub 6 5 7),
  .core (.radd 4 4 2),
  .core (.radd 4 4 6),
  .core (.rconst 0 2),
  .core (.rdiv 4 4 0),
  .core (.nconst 77 36),
  .core (.rstore 77 4),
  .core (.nconst 77 37),
  .core (.rload 4 77),
  .core (.radd 4 4 2)]
lemma len_STb0c0 : b_STb0c0.length = 40 := by simp [b_STb0c0]
def b_STb0c1 : RAMProgram := [.core (.nconst 77 37),
  .core (.rstore 77 4),
  .core (.nadd 78 31 60),
  .core (.rload 1 78),
  .core (.rmul 3 1 1),
  .core (.rconst 0 1),
  .core (.radd 3 3 0),
  .core (.rdiv 3 1 3),
  .truncate 3 3,
  .core (.rconst 0 0),
  .core (.rsub 3 0 3),
  .core (.rmul 3 1 3),
  .core (.radd 3 3 3),
  .core (.rsub 2 1 3),
  .core (.nconst 77 53),
  .core (.rstore 77 2),
  .core (.nconst 77 35),
  .core (.rload 4 77),
  .core (.rsub 5 4 2),
  .core (.rmul 7 5 5),
  .core (.rconst 0 1),
  .core (.radd 7 7 0),
  .core (.rdiv 7 5 7),
  .truncate 7 7,
  .core (.rconst 0 0),
  .core (.rsub 7 0 7),
  .core (.rmul 7 5 7),
  .core (.radd 7 7 7),
  .core (.rsub 6 5 7),
  .core (.radd 4 4 2),
  .core (.radd 4 4 6),
  .core (.rconst 0 2),
  .core (.rdiv 4 4 0),
  .core (.nconst 77 35),
  .core (.rstore 77 4),
  .core (.rconst 0 0),
  .core (.nconst 77 54),
  .core (.rstore 77 0),
  .core (.nconst 61 0)]
lemma len_STb0c1 : b_STb0c1.length = 39 := by simp [b_STb0c1]
def b_RSh0 : RAMProgram := [.core (.nblt 61 26 630)]
lemma len_RSh0 : b_RSh0.length = 1 := by simp [b_RSh0]
def b_RSh1 : RAMProgram := [.core (.nblt 3 2 649)]
lemma len_RSh1 : b_RSh1.length = 1 := by simp [b_RSh1]
def b_RSb0 : RAMProgram := [.core (.nadd 78 66 61),
  .core (.rload 1 78),
  .core (.rmul 3 1 1),
  .core (.rconst 0 1),
  .core (.radd 3 3 0),
  .core (.rdiv 3 1 3),
  .truncate 3 3,
  .core (.rconst 0 0),
  .core (.rsub 3 0 3),
  .core (.rmul 3 1 3),
  .core (.radd 3 3 3),
  .core (.rsub 2 1 3),
  .core (.nconst 77 54),
  .core (.rload 5 77),
  .core (.radd 5 5 2),
  .core (.nconst 77 54),
  .core (.rstore 77 5),
  .core (.nadd 61 61 2)]
lemma len_RSb0 : b_RSb0.length = 18 := by simp [b_RSb0]
def b_RSb1 : RAMProgram := [.core (.nblt 3 2 628)]
lemma len_RSb1 : b_RSb1.length = 1 := by simp [b_RSb1]
def b_RSa0c0 : RAMProgram := [.core (.nconst 77 54),
  .core (.rload 2 77),
  .core (.nconst 77 34),
  .core (.rload 4 77),
  .core (.rsub 5 4 2),
  .core (.rmul 7 5 5),
  .core (.rconst 0 1),
  .core (.radd 7 7 0),
  .core (.rdiv 7 5 7),
  .truncate 7 7,
  .core (.rconst 0 0),
  .core (.rsub 7 0 7),
  .core (.rmul 7 5 7),
  .core (.radd 7 7 7),
  .core (.rsub 6 5 7),
  .core (.radd 4 4 2),
  .core (.radd 4 4 6),
  .core (.rconst 0 2),
  .core (.rdiv 4 4 0),
  .core (.nconst 77 34),
  .core (.rstore 77 4),
  .core (.nadd 78 66 60),
  .core (.rload 1 78),
  .core (.rmul 8 1 1),
  .core (.rconst 0 1),
  .core (.radd 8 8 0),
  .core (.rdiv 8 1 8),
  .truncate 8 8,
  .core (.rconst 0 0),
  .core (.rsub 8 0 8),
  .core (.rmul 8 1 8),
  .core (.radd 8 8 8),
  .core (.rsub 3 1 8),
  .core (.nconst 77 54),
  .core (.rload 2 77),
  .core (.rsub 2 2 3),
  .core (.nconst 77 53),
  .core (.rload 3 77),
  .core (.radd 2 2 3),
  .core (.nconst 77 38)]
lemma len_RSa0c0 : b_RSa0c0.length = 40 := by simp [b_RSa0c0]
def b_RSa0c1 : RAMProgram := [.core (.rload 4 77),
  .core (.rsub 5 4 2),
  .core (.rmul 7 5 5),
  .core (.rconst 0 1),
  .core (.radd 7 7 0),
  .core (.rdiv 7 5 7),
  .truncate 7 7,
  .core (.rconst 0 0),
  .core (.rsub 7 0 7),
  .core (.rmul 7 5 7),
  .core (.radd 7 7 7),
  .core (.rsub 6 5 7),
  .core (.radd 4 4 2),
  .core (.radd 4 4 6),
  .core (.rconst 0 2),
  .core (.rdiv 4 4 0),
  .core (.nconst 77 38),
  .core (.rstore 77 4),
  .core (.nadd 62 33 2),
  .core (.nadd 78 62 60),
  .core (.rload 1 78),
  .core (.rconst 0 1),
  .core (.rsub 2 1 0),
  .core (.rmul 2 1 2),
  .core (.rconst 0 3),
  .core (.rsub 3 1 0),
  .core (.rmul 3 2 3),
  .core (.rconst 0 0),
  .core (.rsub 3 0 3),
  .core (.rconst 0 2),
  .core (.rdiv 3 3 0),
  .core (.rconst 0 2),
  .core (.rsub 4 1 0),
  .core (.rmul 4 2 4),
  .core (.rconst 0 6),
  .core (.rdiv 4 4 0),
  .core (.radd 9 3 4),
  .core (.rconst 0 3),
  .core (.rsub 8 0 1),
  .core (.rmul 8 1 8)]
lemma len_RSa0c1 : b_RSa0c1.length = 40 := by simp [b_RSa0c1]
def b_RSa0c2 : RAMProgram := [.core (.rconst 0 2),
  .core (.rdiv 8 8 0),
  .core (.nconst 77 51),
  .core (.rload 5 77),
  .core (.rmul 8 8 5),
  .core (.rmul 9 9 5),
  .core (.rmul 3 3 5),
  .core (.nconst 77 49),
  .core (.rload 6 77),
  .core (.rconst 0 2),
  .core (.rsub 7 0 6),
  .core (.rmul 7 6 7),
  .core (.rmul 7 7 1),
  .core (.radd 8 8 7),
  .core (.nadd 78 36 60),
  .core (.rstore 78 8),
  .core (.nadd 78 38 60),
  .core (.rstore 78 9),
  .core (.rconst 0 0),
  .core (.nadd 78 37 60),
  .core (.rstore 78 0),
  .core (.nconst 77 25),
  .core (.rload 4 77),
  .core (.nconst 77 26),
  .core (.rload 5 77),
  .core (.radd 6 4 5),
  .core (.rmul 6 6 3),
  .core (.rsub 6 4 6),
  .core (.rsub 7 4 5),
  .core (.rmul 7 7 3),
  .core (.radd 7 5 7),
  .core (.nconst 77 25),
  .core (.rstore 77 6),
  .core (.nconst 77 26),
  .core (.rstore 77 7),
  .core (.nconst 77 52),
  .core (.rload 3 77),
  .core (.rmul 0 8 3),
  .core (.radd 0 0 0),
  .core (.rconst 1 1)]
lemma len_RSa0c2 : b_RSa0c2.length = 40 := by simp [b_RSa0c2]
def b_RSa0c3 : RAMProgram := [.core (.rsub 0 1 0),
  .core (.nconst 77 27),
  .core (.rload 4 77),
  .core (.rmul 4 4 0),
  .core (.nconst 77 27),
  .core (.rstore 77 4),
  .core (.nadd 66 66 26),
  .core (.nadd 60 60 2)]
lemma len_RSa0c3 : b_RSa0c3.length = 8 := by simp [b_RSa0c3]
def b_RSa1 : RAMProgram := [.core (.nblt 3 2 547)]
lemma len_RSa1 : b_RSa1.length = 1 := by simp [b_RSa1]
def b_STa0c0 : RAMProgram := [.core (.nconst 77 34),
  .core (.rload 1 77),
  .fromIndex 2 26,
  .core (.rmul 3 2 1),
  .toIndex 43 3,
  .core (.nadd 43 43 2),
  .fromIndex 4 43,
  .core (.nconst 77 29),
  .core (.rstore 77 4),
  .core (.rconst 0 1),
  .core (.rdiv 5 0 4),
  .core (.nconst 77 30),
  .core (.rstore 77 5),
  .core (.rsub 6 0 5),
  .core (.nconst 77 12),
  .core (.rstore 77 6),
  .core (.nconst 77 35),
  .core (.rload 5 77),
  .core (.radd 5 1 5),
  .core (.nconst 77 36),
  .core (.rload 6 77),
  .core (.radd 5 5 6),
  .core (.rmul 7 2 5),
  .core (.nconst 77 38),
  .core (.rload 8 77),
  .core (.radd 8 8 8),
  .core (.nconst 77 10),
  .core (.rload 3 77),
  .core (.rconst 0 1),
  .core (.radd 9 8 0),
  .core (.rmul 9 9 2),
  .core (.nconst 77 37),
  .core (.rload 4 77),
  .core (.radd 4 4 4),
  .core (.radd 9 9 4),
  .core (.rmul 9 8 9),
  .core (.rconst 0 4),
  .core (.rmul 9 9 0),
  .core (.rdiv 9 9 3),
  .core (.rconst 0 30)]
lemma len_STa0c0 : b_STa0c0.length = 40 := by simp [b_STa0c0]
def b_STa0c1 : RAMProgram := [.core (.rmul 4 7 0),
  .core (.rdiv 4 4 3),
  .core (.radd 9 9 4),
  .core (.rmul 4 7 7),
  .core (.rmul 4 4 7),
  .core (.rconst 0 2),
  .core (.rmul 4 4 0),
  .core (.rdiv 4 4 3),
  .core (.rconst 0 1),
  .core (.radd 4 4 0),
  .core (.rconst 0 15),
  .core (.rmul 4 4 0),
  .core (.radd 9 9 4),
  .core (.nconst 77 29),
  .core (.rload 4 77),
  .core (.radd 4 4 4),
  .core (.rmul 4 4 6),
  .core (.radd 9 9 4)]
lemma len_STa0c1 : b_STa0c1.length = 18 := by simp [b_STa0c1]
def b_parB0c0 : RAMProgram := [.toIndex 27 9,
  .core (.nadd 27 27 80),
  .fromIndex 0 27,
  .core (.nconst 77 48),
  .core (.rstore 77 0),
  .core (.rconst 1 1),
  .core (.rdiv 1 1 0),
  .core (.nconst 77 28),
  .core (.rstore 77 1),
  .core (.nconst 77 10),
  .core (.rload 3 77),
  .core (.rconst 0 100),
  .core (.rdiv 4 3 0),
  .core (.rconst 0 5),
  .core (.rdiv 0 4 0),
  .core (.nconst 77 32),
  .core (.rstore 77 0),
  .core (.rconst 0 2),
  .exp 5 0,
  .core (.rconst 0 16),
  .core (.rmul 5 5 0),
  .core (.nconst 77 29),
  .core (.rload 6 77),
  .core (.rmul 5 5 6),
  .core (.rmul 0 4 4),
  .core (.rdiv 5 5 0),
  .toIndex 44 5,
  .fromIndex 1 44,
  .core (.rsub 1 1 5),
  .core (.rmul 2 1 1),
  .core (.rconst 3 1),
  .core (.radd 2 2 3),
  .core (.rdiv 2 1 2),
  .truncate 2 2,
  .core (.rconst 3 0),
  .core (.rsub 2 3 2),
  .toIndex 62 2,
  .core (.nadd 44 44 62),
  .fromIndex 0 44,
  .core (.nconst 77 31)]
lemma len_parB0c0 : b_parB0c0.length = 40 := by simp [b_parB0c0]
def b_parB0c1 : RAMProgram := [.core (.rstore 77 0)]
lemma len_parB0c1 : b_parB0c1.length = 1 := by simp [b_parB0c1]
def b_parC0 : RAMProgram := [.core (.nconst 77 11),
  .core (.rload 4 77),
  .core (.rconst 0 3),
  .core (.rdiv 5 0 4),
  .log 5 5,
  .core (.rconst 0 16),
  .core (.rmul 5 5 0),
  .toIndex 46 5,
  .fromIndex 1 46,
  .core (.rsub 1 1 5),
  .core (.rmul 2 1 1),
  .core (.rconst 3 1),
  .core (.radd 2 2 3),
  .core (.rdiv 2 1 2),
  .truncate 2 2,
  .core (.rconst 3 0),
  .core (.rsub 2 3 2),
  .toIndex 62 2,
  .core (.nadd 46 46 62),
  .core (.nadd 45 46 46),
  .core (.nadd 45 45 2),
  .fromIndex 0 46,
  .core (.rconst 1 1),
  .core (.radd 0 0 1),
  .core (.nconst 77 57),
  .core (.rstore 77 0)]
lemma len_parC0 : b_parC0.length = 26 := by simp [b_parC0]
def b_parD0 : RAMProgram := [.core (.nconst 77 10),
  .core (.rload 3 77),
  .core (.nconst 77 29),
  .core (.rload 6 77),
  .core (.nconst 77 31),
  .core (.rload 7 77),
  .core (.rmul 5 6 7),
  .core (.rconst 0 1920),
  .core (.rmul 5 5 0),
  .core (.rdiv 5 3 5),
  .core (.nconst 77 34),
  .core (.rload 1 77),
  .core (.rconst 0 1),
  .core (.radd 1 1 0),
  .fromIndex 2 26,
  .core (.rmul 1 1 2),
  .core (.radd 1 1 0),
  .core (.rdiv 1 1 5),
  .log 1 1,
  .core (.rconst 0 4),
  .core (.rmul 1 1 0),
  .core (.rmul 1 1 6),
  .core (.rmul 1 1 2),
  .toIndex 48 1,
  .core (.nadd 48 48 2),
  .core (.nadd 49 26 48)]
lemma len_parD0 : b_parD0.length = 26 := by simp [b_parD0]
def b_parE0 : RAMProgram := [.core (.nconst 77 11),
  .core (.rload 1 77),
  .core (.rconst 0 6),
  .core (.rdiv 1 0 1),
  .log 1 1,
  .core (.rconst 0 6400),
  .core (.rmul 1 1 0),
  .core (.rmul 0 3 3),
  .core (.rdiv 1 1 0),
  .toIndex 47 1,
  .core (.nadd 47 47 2),
  .fromIndex 0 47,
  .core (.nconst 77 39),
  .core (.rstore 77 0),
  .core (.nconst 77 29),
  .core (.rload 1 77),
  .core (.radd 1 1 1),
  .core (.nconst 77 32),
  .core (.rload 2 77),
  .core (.rdiv 1 1 2),
  .toIndex 52 1,
  .core (.nadd 52 52 79),
  .core (.nadd 87 52 2),
  .fromIndex 0 52,
  .core (.nconst 77 58),
  .core (.rstore 77 0),
  .core (.nconst 77 12),
  .core (.rload 0 77),
  .core (.rconst 1 1),
  .core (.rsub 0 0 1),
  .core (.nconst 77 51),
  .core (.rload 2 77),
  .core (.rmul 0 0 2),
  .core (.radd 0 0 1),
  .core (.nconst 77 33),
  .core (.rstore 77 0),
  .core (.nconst 83 0),
  .core (.nconst 60 0)]
lemma len_parE0 : b_parE0.length = 38 := by simp [b_parE0]
def b_NMh0 : RAMProgram := [.core (.nblt 60 26 969)]
lemma len_NMh0 : b_NMh0.length = 1 := by simp [b_NMh0]
def b_NMh1 : RAMProgram := [.core (.nblt 3 2 972)]
lemma len_NMh1 : b_NMh1.length = 1 := by simp [b_NMh1]
def b_NMb0 : RAMProgram := [.core (.nadd 83 83 27),
  .core (.nadd 60 60 2)]
lemma len_NMb0 : b_NMb0.length = 2 := by simp [b_NMb0]
def b_NMb1 : RAMProgram := [.core (.nblt 3 2 967)]
lemma len_NMb1 : b_NMb1.length = 1 := by simp [b_NMb1]
def b_NMa0 : RAMProgram := [.core (.nadd 66 40 3),
  .core (.nconst 60 0)]
lemma len_NMa0 : b_NMa0.length = 2 := by simp [b_NMa0]
def b_RXh0 : RAMProgram := [.core (.nblt 60 26 976)]
lemma len_RXh0 : b_RXh0.length = 1 := by simp [b_RXh0]
def b_RXh1 : RAMProgram := [.core (.nblt 3 2 981)]
lemma len_RXh1 : b_RXh1.length = 1 := by simp [b_RXh1]
def b_RXb0 : RAMProgram := [.core (.nadd 62 70 60),
  .core (.nstore 62 66),
  .core (.nadd 66 66 27),
  .core (.nadd 60 60 2)]
lemma len_RXb0 : b_RXb0.length = 4 := by simp [b_RXb0]
def b_RXb1 : RAMProgram := [.core (.nblt 3 2 974)]
lemma len_RXb1 : b_RXb1.length = 1 := by simp [b_RXb1]
def b_RXa0 : RAMProgram := [.core (.nadd 41 40 83),
  .core (.nadd 50 41 27),
  .core (.nadd 51 50 45),
  .core (.nadd 51 51 45),
  .core (.nadd 42 51 87),
  .core (.nconst 60 0)]
lemma len_RXa0 : b_RXa0.length = 6 := by simp [b_RXa0]
def b_HMIh0 : RAMProgram := [.core (.nblt 60 26 989)]
lemma len_HMIh0 : b_HMIh0.length = 1 := by simp [b_HMIh0]
def b_HMIh1 : RAMProgram := [.core (.nblt 3 2 998)]
lemma len_HMIh1 : b_HMIh1.length = 1 := by simp [b_HMIh1]
def b_HMIb0 : RAMProgram := [.core (.nadd 78 31 60),
  .core (.rload 1 78),
  .core (.nconst 77 28),
  .core (.rload 2 77),
  .core (.rmul 1 1 2),
  .core (.nadd 78 39 60),
  .core (.rstore 78 1),
  .core (.nadd 60 60 2)]
lemma len_HMIb0 : b_HMIb0.length = 8 := by simp [b_HMIb0]
def b_HMIb1 : RAMProgram := [.core (.nblt 3 2 987)]
lemma len_HMIb1 : b_HMIb1.length = 1 := by simp [b_HMIb1]
def b_HMIa0 : RAMProgram := [.core (.rconst 0 1),
  .core (.nconst 77 21),
  .core (.rstore 77 0),
  .core (.nconst 77 22),
  .core (.rstore 77 0),
  .core (.nconst 60 0)]
lemma len_HMIa0 : b_HMIa0.length = 6 := by simp [b_HMIa0]
def b_DLh0 : RAMProgram := [.core (.nblt 60 26 1006)]
lemma len_DLh0 : b_DLh0.length = 1 := by simp [b_DLh0]
def b_DLh1 : RAMProgram := [.core (.nblt 3 2 1116)]
lemma len_DLh1 : b_DLh1.length = 1 := by simp [b_DLh1]
def b_DLb0c0 : RAMProgram := [.core (.nadd 78 39 60),
  .core (.rload 1 78),
  .exp 2 1,
  .core (.rconst 0 0),
  .core (.rsub 3 0 1),
  .exp 3 3,
  .core (.nadd 78 35 60),
  .core (.rload 4 78),
  .core (.nconst 77 28),
  .core (.rload 5 77),
  .core (.rmul 4 4 5),
  .exp 5 4,
  .core (.rconst 0 0),
  .core (.rsub 6 0 4),
  .exp 6 6,
  .core (.radd 7 5 6),
  .core (.rsub 8 5 6),
  .core (.rconst 0 2),
  .core (.rdiv 7 7 0),
  .core (.rdiv 8 8 0),
  .core (.rmul 0 2 7),
  .core (.nconst 77 44),
  .core (.rstore 77 0),
  .core (.rmul 0 2 8),
  .core (.nconst 77 45),
  .core (.rstore 77 0),
  .core (.rmul 0 3 8),
  .core (.nconst 77 46),
  .core (.rstore 77 0),
  .core (.rmul 0 3 7),
  .core (.nconst 77 47),
  .core (.rstore 77 0),
  .core (.rconst 0 1),
  .core (.nconst 77 40),
  .core (.rstore 77 0),
  .core (.nconst 77 43),
  .core (.rstore 77 0),
  .core (.rconst 0 0),
  .core (.nconst 77 41),
  .core (.rstore 77 0)]
lemma len_DLb0c0 : b_DLb0c0.length = 40 := by simp [b_DLb0c0]
def b_DLb0c1 : RAMProgram := [.core (.nconst 77 42),
  .core (.rstore 77 0),
  .core (.nconst 59 0)]
lemma len_DLb0c1 : b_DLb0c1.length = 3 := by simp [b_DLb0c1]
def b_PWh0 : RAMProgram := [.core (.nblt 59 27 1051)]
lemma len_PWh0 : b_PWh0.length = 1 := by simp [b_PWh0]
def b_PWh1 : RAMProgram := [.core (.nblt 3 2 1089)]
lemma len_PWh1 : b_PWh1.length = 1 := by simp [b_PWh1]
def b_PWb0 : RAMProgram := [.core (.nconst 77 40),
  .core (.rload 1 77),
  .core (.nconst 77 41),
  .core (.rload 2 77),
  .core (.nconst 77 42),
  .core (.rload 3 77),
  .core (.nconst 77 43),
  .core (.rload 4 77),
  .core (.nconst 77 44),
  .core (.rload 5 77),
  .core (.nconst 77 45),
  .core (.rload 6 77),
  .core (.nconst 77 46),
  .core (.rload 7 77),
  .core (.nconst 77 47),
  .core (.rload 8 77),
  .core (.rmul 0 1 5),
  .core (.rmul 9 2 7),
  .core (.radd 0 0 9),
  .core (.nconst 77 40),
  .core (.rstore 77 0),
  .core (.rmul 0 1 6),
  .core (.rmul 9 2 8),
  .core (.radd 0 0 9),
  .core (.nconst 77 41),
  .core (.rstore 77 0),
  .core (.rmul 0 3 5),
  .core (.rmul 9 4 7),
  .core (.radd 0 0 9),
  .core (.nconst 77 42),
  .core (.rstore 77 0),
  .core (.rmul 0 3 6),
  .core (.rmul 9 4 8),
  .core (.radd 0 0 9),
  .core (.nconst 77 43),
  .core (.rstore 77 0),
  .core (.nadd 59 59 2)]
lemma len_PWb0 : b_PWb0.length = 37 := by simp [b_PWb0]
def b_PWb1 : RAMProgram := [.core (.nblt 3 2 1049)]
lemma len_PWb1 : b_PWb1.length = 1 := by simp [b_PWb1]
def b_PWa0 : RAMProgram := [.core (.nconst 77 40),
  .core (.rload 1 77),
  .core (.nconst 77 43),
  .core (.rload 2 77),
  .core (.radd 1 1 2),
  .core (.nconst 77 41),
  .core (.rload 2 77),
  .core (.nconst 77 42),
  .core (.rload 3 77),
  .core (.radd 2 2 3),
  .core (.nconst 77 21),
  .core (.rload 3 77),
  .core (.rmul 3 3 1),
  .core (.nconst 77 21),
  .core (.rstore 77 3),
  .core (.nadd 78 36 60),
  .core (.rload 4 78),
  .core (.rsub 2 2 1),
  .core (.rmul 2 2 4),
  .core (.radd 2 2 1),
  .core (.nconst 77 22),
  .core (.rload 3 77),
  .core (.rmul 3 3 2),
  .core (.nconst 77 22),
  .core (.rstore 77 3),
  .core (.nadd 60 60 2)]
lemma len_PWa0 : b_PWa0.length = 26 := by simp [b_PWa0]
def b_PWa1 : RAMProgram := [.core (.nblt 3 2 1004)]
lemma len_PWa1 : b_PWa1.length = 1 := by simp [b_PWa1]
def b_DLa0 : RAMProgram := [.core (.nadd 67 36 3),
  .core (.nadd 84 50 3),
  .core (.nconst 77 33),
  .core (.rload 0 77),
  .core (.nconst 77 13),
  .core (.rstore 77 0),
  .core (.nconst 53 0)]
lemma len_DLa0 : b_DLa0.length = 7 := by simp [b_DLa0]
def b_ELh0 : RAMProgram := [.core (.nblt 53 79 1125)]
lemma len_ELh0 : b_ELh0.length = 1 := by simp [b_ELh0]
def b_ELh1 : RAMProgram := [.core (.nblt 3 2 1282)]
lemma len_ELh1 : b_ELh1.length = 1 := by simp [b_ELh1]
def b_ELb0 : RAMProgram := [.core (.nconst 54 0)]
lemma len_ELb0 : b_ELb0.length = 1 := by simp [b_ELb0]
def b_RHh0 : RAMProgram := [.core (.nblt 54 45 1128)]
lemma len_RHh0 : b_RHh0.length = 1 := by simp [b_RHh0]
def b_RHh1 : RAMProgram := [.core (.nblt 3 2 1185)]
lemma len_RHh1 : b_RHh1.length = 1 := by simp [b_RHh1]
def b_RHb0 : RAMProgram := [.core (.rconst 0 1),
  .core (.nconst 77 17),
  .core (.rstore 77 0),
  .core (.nconst 55 0)]
lemma len_RHb0 : b_RHb0.length = 4 := by simp [b_RHb0]
def b_SGh0 : RAMProgram := [.core (.nblt 55 43 1134)]
lemma len_SGh0 : b_SGh0.length = 1 := by simp [b_SGh0]
def b_SGh1 : RAMProgram := [.core (.nblt 3 2 1179)]
lemma len_SGh1 : b_SGh1.length = 1 := by simp [b_SGh1]
def b_SGb0 : RAMProgram := [.core (.rconst 0 0),
  .core (.nconst 77 16),
  .core (.rstore 77 0),
  .fromIndex 1 55,
  .core (.nconst 77 13),
  .core (.rload 2 77),
  .core (.rmul 1 1 2),
  .core (.nconst 77 30),
  .core (.rload 2 77),
  .core (.rmul 1 1 2),
  .core (.nconst 77 14),
  .core (.rstore 77 1),
  .core (.nconst 56 0)]
lemma len_SGb0 : b_SGb0.length = 13 := by simp [b_SGb0]
def b_JSh0 : RAMProgram := [.core (.nblt 56 44 1149)]
lemma len_JSh0 : b_JSh0.length = 1 := by simp [b_JSh0]
def b_JSh1 : RAMProgram := [.core (.nblt 3 2 1167)]
lemma len_JSh1 : b_JSh1.length = 1 := by simp [b_JSh1]
def b_JSb0 : RAMProgram := [.core (.nconst 68 0)]
lemma len_JSb0 : b_JSb0.length = 1 := by simp [b_JSb0]
def b_JSb1 : RAMProgram := [.core (.nblt 3 2 1353)]
lemma len_JSb1 : b_JSb1.length = 1 := by simp [b_JSb1]
def b_cret00 : RAMProgram := [.core (.nconst 77 18),
  .core (.rload 1 77),
  .core (.nconst 77 13),
  .core (.rload 2 77),
  .core (.rmul 1 1 2),
  .core (.nconst 77 30),
  .core (.rload 2 77),
  .core (.rmul 1 1 2),
  .exp 1 1,
  .core (.nconst 77 16),
  .core (.rload 2 77),
  .core (.radd 2 2 1),
  .core (.nconst 77 16),
  .core (.rstore 77 2),
  .core (.nadd 56 56 2)]
lemma len_cret00 : b_cret00.length = 15 := by simp [b_cret00]
def b_cret01 : RAMProgram := [.core (.nblt 3 2 1147)]
lemma len_cret01 : b_cret01.length = 1 := by simp [b_cret01]
def b_JSa0 : RAMProgram := [.core (.nconst 77 16),
  .core (.rload 1 77),
  .core (.nconst 77 31),
  .core (.rload 2 77),
  .core (.rdiv 1 1 2),
  .core (.nconst 77 17),
  .core (.rload 2 77),
  .core (.rmul 2 2 1),
  .core (.nconst 77 17),
  .core (.rstore 77 2),
  .core (.nadd 55 55 2)]
lemma len_JSa0 : b_JSa0.length = 11 := by simp [b_JSa0]
def b_JSa1 : RAMProgram := [.core (.nblt 3 2 1132)]
lemma len_JSa1 : b_JSa1.length = 1 := by simp [b_JSa1]
def b_SGa0 : RAMProgram := [.core (.nconst 77 17),
  .core (.rload 1 77),
  .core (.nadd 78 84 54),
  .core (.rstore 78 1),
  .core (.nadd 54 54 2)]
lemma len_SGa0 : b_SGa0.length = 5 := by simp [b_SGa0]
def b_SGa1 : RAMProgram := [.core (.nblt 3 2 1126)]
lemma len_SGa1 : b_SGa1.length = 1 := by simp [b_SGa1]
def b_RHa0 : RAMProgram := [.core (.nconst 85 0)]
lemma len_RHa0 : b_RHa0.length = 1 := by simp [b_RHa0]
def b_BZh0 : RAMProgram := [.core (.nblt 85 87 1188)]
lemma len_BZh0 : b_BZh0.length = 1 := by simp [b_BZh0]
def b_BZh1 : RAMProgram := [.core (.nblt 3 2 1193)]
lemma len_BZh1 : b_BZh1.length = 1 := by simp [b_BZh1]
def b_BZb0 : RAMProgram := [.core (.rconst 0 0),
  .core (.nadd 78 51 85),
  .core (.rstore 78 0),
  .core (.nadd 85 85 2)]
lemma len_BZb0 : b_BZb0.length = 4 := by simp [b_BZb0]
def b_BZb1 : RAMProgram := [.core (.nblt 3 2 1186)]
lemma len_BZb1 : b_BZb1.length = 1 := by simp [b_BZb1]
def b_BZa0 : RAMProgram := [.core (.nconst 54 0)]
lemma len_BZa0 : b_BZa0.length = 1 := by simp [b_BZa0]
def b_BCh0 : RAMProgram := [.core (.nblt 54 45 1196)]
lemma len_BCh0 : b_BCh0.length = 1 := by simp [b_BCh0]
def b_BCh1 : RAMProgram := [.core (.nblt 3 2 1231)]
lemma len_BCh1 : b_BCh1.length = 1 := by simp [b_BCh1]
def b_BCb0 : RAMProgram := [.core (.nadd 78 84 54),
  .core (.rload 1 78),
  .log 1 1,
  .core (.nconst 77 29),
  .core (.rload 2 77),
  .core (.radd 1 1 2),
  .core (.nconst 77 32),
  .core (.rload 2 77),
  .core (.rdiv 1 1 2),
  .core (.nconst 77 58),
  .core (.rload 2 77),
  .core (.rsub 6 1 2),
  .core (.rmul 8 6 6),
  .core (.rconst 0 1),
  .core (.radd 8 8 0),
  .core (.rdiv 8 6 8),
  .truncate 8 8,
  .core (.rconst 0 0),
  .core (.rsub 8 0 8),
  .core (.rmul 8 6 8),
  .core (.radd 8 8 8),
  .core (.rsub 7 6 8),
  .core (.radd 1 1 2),
  .core (.rsub 1 1 7),
  .core (.rconst 0 2),
  .core (.rdiv 1 1 0),
  .toIndex 86 1,
  .core (.nadd 78 51 86),
  .core (.rload 1 78),
  .core (.rconst 0 1),
  .core (.radd 1 1 0),
  .core (.nadd 78 51 86),
  .core (.rstore 78 1),
  .core (.nadd 54 54 2)]
lemma len_BCb0 : b_BCb0.length = 34 := by simp [b_BCb0]
def b_BCb1 : RAMProgram := [.core (.nblt 3 2 1194)]
lemma len_BCb1 : b_BCb1.length = 1 := by simp [b_BCb1]
def b_BCa0 : RAMProgram := [.core (.rconst 0 0),
  .core (.nconst 77 55),
  .core (.rstore 77 0),
  .core (.nconst 77 56),
  .core (.rstore 77 0),
  .core (.nconst 85 0)]
lemma len_BCa0 : b_BCa0.length = 6 := by simp [b_BCa0]
def b_SCh0 : RAMProgram := [.core (.nblt 85 52 1239)]
lemma len_SCh0 : b_SCh0.length = 1 := by simp [b_SCh0]
def b_SCh1 : RAMProgram := [.core (.nblt 3 2 1263)]
lemma len_SCh1 : b_SCh1.length = 1 := by simp [b_SCh1]
def b_SCb0 : RAMProgram := [.core (.nadd 78 51 85),
  .core (.rload 1 78),
  .core (.nconst 77 55),
  .core (.rload 2 77),
  .core (.radd 2 2 1),
  .core (.nconst 77 55),
  .core (.rstore 77 2),
  .core (.nconst 77 57),
  .core (.rload 3 77),
  .core (.rsub 4 2 3),
  .core (.rmul 5 4 4),
  .core (.rconst 0 1),
  .core (.radd 5 5 0),
  .core (.rdiv 5 4 5),
  .truncate 5 5,
  .core (.rconst 0 0),
  .core (.rsub 5 0 5),
  .core (.nconst 77 56),
  .core (.rload 6 77),
  .core (.radd 6 6 5),
  .core (.nconst 77 56),
  .core (.rstore 77 6),
  .core (.nadd 85 85 2)]
lemma len_SCb0 : b_SCb0.length = 23 := by simp [b_SCb0]
def b_SCb1 : RAMProgram := [.core (.nblt 3 2 1237)]
lemma len_SCb1 : b_SCb1.length = 1 := by simp [b_SCb1]
def b_SCa0 : RAMProgram := [.core (.nconst 77 32),
  .core (.rload 1 77),
  .core (.nconst 77 56),
  .core (.rload 2 77),
  .core (.rmul 1 1 2),
  .core (.nconst 77 29),
  .core (.rload 2 77),
  .core (.rsub 1 1 2),
  .exp 1 1,
  .core (.nconst 77 23),
  .core (.nadd 77 77 53),
  .core (.rstore 77 1),
  .core (.nadd 67 67 26),
  .core (.nadd 84 84 45),
  .core (.rconst 0 1),
  .core (.nconst 77 13),
  .core (.rstore 77 0),
  .core (.nadd 53 53 2)]
lemma len_SCa0 : b_SCa0.length = 18 := by simp [b_SCa0]
def b_SCa1 : RAMProgram := [.core (.nblt 3 2 1123)]
lemma len_SCa1 : b_SCa1.length = 1 := by simp [b_SCa1]
def b_ELa0 : RAMProgram := [.core (.rconst 0 0),
  .core (.nconst 77 20),
  .core (.rstore 77 0),
  .core (.nconst 56 0)]
lemma len_ELa0 : b_ELa0.length = 4 := by simp [b_ELa0]
def b_MNh0 : RAMProgram := [.core (.nblt 56 47 1288)]
lemma len_MNh0 : b_MNh0.length = 1 := by simp [b_MNh0]
def b_MNh1 : RAMProgram := [.core (.nblt 3 2 1311)]
lemma len_MNh1 : b_MNh1.length = 1 := by simp [b_MNh1]
def b_MNb0 : RAMProgram := [.core (.nadd 67 36 3),
  .core (.nconst 77 12),
  .core (.rload 0 77),
  .core (.nconst 77 14),
  .core (.rstore 77 0),
  .core (.nconst 68 1)]
lemma len_MNb0 : b_MNb0.length = 6 := by simp [b_MNb0]
def b_MNb1 : RAMProgram := [.core (.nblt 3 2 1353)]
lemma len_MNb1 : b_MNb1.length = 1 := by simp [b_MNb1]
def b_cret10 : RAMProgram := [.core (.nconst 77 18),
  .core (.rload 1 77),
  .core (.nconst 77 30),
  .core (.rload 2 77),
  .core (.rmul 1 1 2),
  .exp 1 1,
  .core (.nconst 77 19),
  .core (.rload 2 77),
  .core (.rmul 1 1 2),
  .core (.nconst 77 20),
  .core (.rload 2 77),
  .core (.radd 2 2 1),
  .core (.nconst 77 20),
  .core (.rstore 77 2),
  .core (.nadd 56 56 2)]
lemma len_cret10 : b_cret10.length = 15 := by simp [b_cret10]
def b_cret11 : RAMProgram := [.core (.nblt 3 2 1286)]
lemma len_cret11 : b_cret11.length = 1 := by simp [b_cret11]
def b_MNa0c0 : RAMProgram := [.core (.nconst 77 27),
  .core (.rload 1 77),
  .core (.nconst 77 22),
  .core (.rload 2 77),
  .core (.rmul 1 1 2),
  .core (.nconst 77 23),
  .core (.rload 2 77),
  .core (.rmul 1 1 2),
  .core (.nconst 77 21),
  .core (.rload 2 77),
  .core (.nconst 77 24),
  .core (.rload 3 77),
  .core (.rmul 2 2 3),
  .core (.rdiv 1 1 2),
  .core (.nconst 77 20),
  .core (.rload 3 77),
  .core (.nconst 77 39),
  .core (.rload 4 77),
  .core (.rdiv 3 3 4),
  .core (.rconst 0 1),
  .core (.rsub 3 3 0),
  .core (.nconst 77 51),
  .core (.rload 4 77),
  .core (.rmul 3 3 4),
  .core (.radd 3 3 0),
  .core (.rmul 1 1 3),
  .core (.nconst 77 50),
  .core (.rload 4 77),
  .core (.rsub 5 0 4),
  .core (.rmul 1 1 5),
  .core (.rmul 2 2 4),
  .core (.radd 1 1 2),
  .core (.nconst 77 25),
  .core (.rload 2 77),
  .core (.rmul 0 1 2),
  .core (.nconst 77 26),
  .core (.rload 2 77),
  .core (.rmul 1 1 2),
  .core (.rstore 28 0),
  .core (.nadd 62 28 2)]
lemma len_MNa0c0 : b_MNa0c0.length = 40 := by simp [b_MNa0c0]
def b_MNa0c1 : RAMProgram := [.core (.rstore 62 1)]
lemma len_MNa0c1 : b_MNa0c1.length = 1 := by simp [b_MNa0c1]
def b_fin0 : RAMProgram := [.core .halt]
lemma len_fin0 : b_fin0.length = 1 := by simp [b_fin0]
def b_chain0 : RAMProgram := [.core (.nconst 57 0)]
lemma len_chain0 : b_chain0.length = 1 := by simp [b_chain0]
def b_chh0 : RAMProgram := [.core (.nblt 57 49 1356)]
lemma len_chh0 : b_chh0.length = 1 := by simp [b_chh0]
def b_chh1 : RAMProgram := [.core (.nblt 3 2 1461)]
lemma len_chh1 : b_chh1.length = 1 := by simp [b_chh1]
def b_chb0c0 : RAMProgram := [.core (.unif 0),
  .fromIndex 1 26,
  .core (.rmul 0 0 1),
  .core (.nconst 77 59),
  .core (.rstore 77 0),
  .fromIndex 2 57,
  .core (.rsub 4 2 1),
  .core (.rmul 3 4 4),
  .core (.rconst 0 1),
  .core (.radd 3 3 0),
  .core (.rdiv 3 4 3),
  .truncate 3 3,
  .core (.rconst 0 0),
  .core (.rsub 3 0 3),
  .core (.nconst 77 59),
  .core (.rload 0 77),
  .core (.rmul 2 2 3),
  .core (.rmul 4 0 3),
  .core (.rsub 4 0 4),
  .core (.radd 2 2 4),
  .core (.rconst 0 1),
  .core (.rsub 4 0 3),
  .core (.nconst 77 14),
  .core (.rload 5 77),
  .core (.rmul 5 5 4),
  .core (.nconst 77 15),
  .core (.rstore 77 5),
  .core (.rconst 0 1),
  .core (.rsub 9 1 0),
  .core (.rsub 6 2 9),
  .core (.rmul 8 6 6),
  .core (.rconst 0 1),
  .core (.radd 8 8 0),
  .core (.rdiv 8 6 8),
  .truncate 8 8,
  .core (.rconst 0 0),
  .core (.rsub 8 0 8),
  .core (.rmul 8 6 8),
  .core (.radd 8 8 8),
  .core (.rsub 7 6 8)]
lemma len_chb0c0 : b_chb0c0.length = 40 := by simp [b_chb0c0]
def b_chb0c1 : RAMProgram := [.core (.radd 2 2 9),
  .core (.rsub 2 2 7),
  .core (.rconst 0 2),
  .core (.rdiv 2 2 0),
  .toIndex 58 2,
  .core (.nadd 62 71 58),
  .core (.nload 72 62),
  .core (.nadd 62 70 58),
  .core (.nload 73 62),
  .fromIndex 0 27,
  .core (.rstore 42 0),
  .core (.rconst 0 1),
  .core (.nadd 62 42 2),
  .core (.rstore 62 0),
  .core (.nadd 78 35 58),
  .core (.rload 0 78),
  .core (.nadd 63 42 79),
  .core (.rstore 63 0),
  .core (.nadd 78 67 58),
  .core (.rload 0 78),
  .core (.nadd 63 42 80),
  .core (.rstore 63 0),
  .core (.nadd 64 42 81),
  .core (.nadd 78 39 58),
  .core (.rload 9 78),
  .core (.nconst 77 15),
  .core (.rload 8 77),
  .core (.nconst 77 28),
  .core (.rload 7 77),
  .core (.rmul 8 8 7),
  .core (.nconst 59 0)]
lemma len_chb0c1 : b_chb0c1.length = 31 := by simp [b_chb0c1]
def b_FL_h0 : RAMProgram := [.core (.nblt 59 27 1429)]
lemma len_FL_h0 : b_FL_h0.length = 1 := by simp [b_FL_h0]
def b_FL_h1 : RAMProgram := [.core (.nblt 3 2 1458)]
lemma len_FL_h1 : b_FL_h1.length = 1 := by simp [b_FL_h1]
def b_FL_b0 : RAMProgram := [.core (.rconst 5 0),
  .core (.nconst 61 0)]
lemma len_FL_b0 : b_FL_b0.length = 2 := by simp [b_FL_b0]
def b_FJh0 : RAMProgram := [.core (.nblt 61 26 1433)]
lemma len_FJh0 : b_FJh0.length = 1 := by simp [b_FJh0]
def b_FJh1 : RAMProgram := [.core (.nblt 3 2 1443)]
lemma len_FJh1 : b_FJh1.length = 1 := by simp [b_FJh1]
def b_FJb0 : RAMProgram := [.core (.nadd 78 72 61),
  .core (.rload 1 78),
  .core (.nadd 62 70 61),
  .core (.nload 63 62),
  .core (.nadd 78 63 59),
  .core (.rload 2 78),
  .core (.rmul 1 1 2),
  .core (.radd 5 5 1),
  .core (.nadd 61 61 2)]
lemma len_FJb0 : b_FJb0.length = 9 := by simp [b_FJb0]
def b_FJb1 : RAMProgram := [.core (.nblt 3 2 1431)]
lemma len_FJb1 : b_FJb1.length = 1 := by simp [b_FJb1]
def b_FJa0 : RAMProgram := [.core (.nadd 78 72 58),
  .core (.rload 1 78),
  .core (.nadd 78 73 59),
  .core (.rload 2 78),
  .core (.rmul 1 1 2),
  .core (.rsub 5 5 1),
  .core (.rmul 5 5 8),
  .core (.radd 5 5 9),
  .core (.rconst 0 0),
  .core (.rstore 64 0),
  .core (.nadd 65 64 2),
  .core (.rstore 65 5),
  .core (.nadd 64 64 79),
  .core (.nadd 59 59 2)]
lemma len_FJa0 : b_FJa0.length = 14 := by simp [b_FJa0]
def b_FJa1 : RAMProgram := [.core (.nblt 3 2 1427)]
lemma len_FJa1 : b_FJa1.length = 1 := by simp [b_FJa1]
def b_FL_a0 : RAMProgram := [.core (.nadd 24 42 3),
  .core (.nadd 25 41 3)]
lemma len_FL_a0 : b_FL_a0.length = 2 := by simp [b_FL_a0]
def b_FL_a1 : RAMProgram := [.core (.nblt 3 2 2)]
lemma len_FL_a1 : b_FL_a1.length = 1 := by simp [b_FL_a1]
def b_che0 : RAMProgram := [.core (.rconst 0 0),
  .core (.nconst 77 55),
  .core (.rstore 77 0),
  .core (.nconst 60 0)]
lemma len_che0 : b_che0.length = 4 := by simp [b_che0]
def b_WIh0 : RAMProgram := [.core (.nblt 60 26 1467)]
lemma len_WIh0 : b_WIh0.length = 1 := by simp [b_WIh0]
def b_WIh1 : RAMProgram := [.core (.nblt 3 2 1500)]
lemma len_WIh1 : b_WIh1.length = 1 := by simp [b_WIh1]
def b_WIb0 : RAMProgram := [.core (.nadd 62 71 60),
  .core (.nload 74 62),
  .core (.nadd 62 70 60),
  .core (.nload 75 62),
  .core (.nconst 61 0)]
lemma len_WIb0 : b_WIb0.length = 5 := by simp [b_WIb0]
def b_WJh0 : RAMProgram := [.core (.nblt 61 26 1474)]
lemma len_WJh0 : b_WJh0.length = 1 := by simp [b_WJh0]
def b_WJh1 : RAMProgram := [.core (.nblt 3 2 1498)]
lemma len_WJh1 : b_WJh1.length = 1 := by simp [b_WJh1]
def b_WJb0 : RAMProgram := [.core (.nadd 62 70 61),
  .core (.nload 76 62),
  .core (.rconst 4 0),
  .core (.nconst 59 0)]
lemma len_WJb0 : b_WJb0.length = 4 := by simp [b_WJb0]
def b_WKh0 : RAMProgram := [.core (.nblt 59 27 1480)]
lemma len_WKh0 : b_WKh0.length = 1 := by simp [b_WKh0]
def b_WKh1 : RAMProgram := [.core (.nblt 3 2 1488)]
lemma len_WKh1 : b_WKh1.length = 1 := by simp [b_WKh1]
def b_WKb0 : RAMProgram := [.core (.nadd 78 75 59),
  .core (.rload 1 78),
  .core (.nadd 78 76 59),
  .core (.rload 2 78),
  .core (.rmul 1 1 2),
  .core (.radd 4 4 1),
  .core (.nadd 59 59 2)]
lemma len_WKb0 : b_WKb0.length = 7 := by simp [b_WKb0]
def b_WKb1 : RAMProgram := [.core (.nblt 3 2 1478)]
lemma len_WKb1 : b_WKb1.length = 1 := by simp [b_WKb1]
def b_WKa0 : RAMProgram := [.core (.nadd 78 74 61),
  .core (.rload 1 78),
  .core (.rmul 1 1 4),
  .core (.nconst 77 55),
  .core (.rload 3 77),
  .core (.radd 3 3 1),
  .core (.nconst 77 55),
  .core (.rstore 77 3),
  .core (.nadd 61 61 2)]
lemma len_WKa0 : b_WKa0.length = 9 := by simp [b_WKa0]
def b_WKa1 : RAMProgram := [.core (.nblt 3 2 1472)]
lemma len_WKa1 : b_WKa1.length = 1 := by simp [b_WKa1]
def b_WJa0 : RAMProgram := [.core (.nadd 60 60 2)]
lemma len_WJa0 : b_WJa0.length = 1 := by simp [b_WJa0]
def b_WJa1 : RAMProgram := [.core (.nblt 3 2 1465)]
lemma len_WJa1 : b_WJa1.length = 1 := by simp [b_WJa1]
def b_WIa0 : RAMProgram := [.core (.nconst 77 55),
  .core (.rload 3 77),
  .core (.nconst 77 28),
  .core (.rload 4 77),
  .core (.rmul 3 3 4),
  .core (.rconst 0 2),
  .core (.rdiv 3 3 0),
  .core (.nconst 77 18),
  .core (.rstore 77 3),
  .core (.rconst 0 1),
  .core (.nconst 77 55),
  .core (.rstore 77 0),
  .core (.nconst 60 0)]
lemma len_WIa0 : b_WIa0.length = 13 := by simp [b_WIa0]
def b_MS_h0 : RAMProgram := [.core (.nblt 60 26 1515)]
lemma len_MS_h0 : b_MS_h0.length = 1 := by simp [b_MS_h0]
def b_MS_h1 : RAMProgram := [.core (.nblt 3 2 1531)]
lemma len_MS_h1 : b_MS_h1.length = 1 := by simp [b_MS_h1]
def b_MS_b0 : RAMProgram := [.core (.nadd 62 70 60),
  .core (.nload 63 62),
  .core (.rload 1 63),
  .core (.nadd 78 38 60),
  .core (.rload 2 78),
  .core (.rconst 0 1),
  .core (.rsub 1 1 0),
  .core (.rmul 1 1 2),
  .core (.radd 1 1 0),
  .core (.nconst 77 55),
  .core (.rload 3 77),
  .core (.rmul 3 3 1),
  .core (.nconst 77 55),
  .core (.rstore 77 3),
  .core (.nadd 60 60 2)]
lemma len_MS_b0 : b_MS_b0.length = 15 := by simp [b_MS_b0]
def b_MS_b1 : RAMProgram := [.core (.nblt 3 2 1513)]
lemma len_MS_b1 : b_MS_b1.length = 1 := by simp [b_MS_b1]
def b_MS_a0 : RAMProgram := [.core (.nconst 77 55),
  .core (.rload 3 77),
  .core (.nconst 77 19),
  .core (.rstore 77 3)]
lemma len_MS_a0 : b_MS_a0.length = 4 := by simp [b_MS_a0]
def b_MS_a1 : RAMProgram := [.core (.nblt 68 2 1151)]
lemma len_MS_a1 : b_MS_a1.length = 1 := by simp [b_MS_a1]
def b_chd0 : RAMProgram := [.core (.nblt 3 2 1295)]
lemma len_chd0 : b_chd0.length = 1 := by simp [b_chd0]
def Scode : RAMProgram := S15P.b_hdr0 ++ S15P.b_hdr1 ++ S15P.b_hdrPar0 ++ S15P.b_hdrPar1 ++ S15P.b_hdrOrd0 ++ S15P.b_hdrCommon0 ++ S15P.b_caseTest0 ++ S15P.b_parLoad0 ++ S15P.b_parTest0 ++ S15P.b_szero0 ++ S15P.b_szeroJmp0 ++ S15P.b_spos0 ++ S15P.b_sposJmp0 ++ S15P.b_sord0 ++ S15P.b_setupPre0 ++ S15P.b_setupHead0 ++ S15P.b_setupHead1 ++ S15P.b_setupBody0 ++ S15P.b_setupJmp0 ++ S15P.b_fixup0 ++ S15P.b_backHead0 ++ S15P.b_backHead1 ++ S15P.b_backBody0 ++ S15P.b_backJmp0 ++ S15P.b_fwd00 ++ S15P.b_fwdHead0 ++ S15P.b_fwdHead1 ++ S15P.b_fwdBody0 ++ S15P.b_fwdJmp0 ++ S15P.b_outPre0 ++ S15P.b_outHead0 ++ S15P.b_outHead1 ++ S15P.b_outBody0 ++ S15P.b_outJmp0
end TFIMPhaseDiagram.Classical.M11

end
end
section

set_option autoImplicit false
set_option linter.all false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.M11
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15 TFIMPhaseDiagram.Classical.S15P
attribute [local instance] Classical.propDecidable
def pre0 : RAMProgram := []
def pre1 : RAMProgram := pre0 ++ b_start0
def pre2 : RAMProgram := pre1 ++ b_start1
def pre36 : RAMProgram := pre2 ++ Scode
def pre37 : RAMProgram := pre36 ++ b_after0
def pre38 : RAMProgram := pre37 ++ b_CVh0
def pre39 : RAMProgram := pre38 ++ b_CVh1
def pre40 : RAMProgram := pre39 ++ b_CVb0
def pre41 : RAMProgram := pre40 ++ b_CVb1
def pre42 : RAMProgram := pre41 ++ b_CVa0
def pre43 : RAMProgram := pre42 ++ b_CVa1
def pre44 : RAMProgram := pre43 ++ b_pro0
def pre45 : RAMProgram := pre44 ++ b_SQh0
def pre46 : RAMProgram := pre45 ++ b_SQh1
def pre47 : RAMProgram := pre46 ++ b_SQb0
def pre48 : RAMProgram := pre47 ++ b_SQb1
def pre49 : RAMProgram := pre48 ++ b_SQa0
def pre50 : RAMProgram := pre49 ++ b_CPh0
def pre51 : RAMProgram := pre50 ++ b_CPh1
def pre52 : RAMProgram := pre51 ++ b_CPb0
def pre53 : RAMProgram := pre52 ++ b_CPb1
def pre54 : RAMProgram := pre53 ++ b_CPa0c0
def pre55 : RAMProgram := pre54 ++ b_CPa0c1
def pre56 : RAMProgram := pre55 ++ b_STh0
def pre57 : RAMProgram := pre56 ++ b_STh1
def pre58 : RAMProgram := pre57 ++ b_STb0c0
def pre59 : RAMProgram := pre58 ++ b_STb0c1
def pre60 : RAMProgram := pre59 ++ b_RSh0
def pre61 : RAMProgram := pre60 ++ b_RSh1
def pre62 : RAMProgram := pre61 ++ b_RSb0
def pre63 : RAMProgram := pre62 ++ b_RSb1
def pre64 : RAMProgram := pre63 ++ b_RSa0c0
def pre65 : RAMProgram := pre64 ++ b_RSa0c1
def pre66 : RAMProgram := pre65 ++ b_RSa0c2
def pre67 : RAMProgram := pre66 ++ b_RSa0c3
def pre68 : RAMProgram := pre67 ++ b_RSa1
def pre69 : RAMProgram := pre68 ++ b_STa0c0
def pre70 : RAMProgram := pre69 ++ b_STa0c1
def pre71 : RAMProgram := pre70 ++ b_parB0c0
def pre72 : RAMProgram := pre71 ++ b_parB0c1
def pre73 : RAMProgram := pre72 ++ b_parC0
def pre74 : RAMProgram := pre73 ++ b_parD0
def pre75 : RAMProgram := pre74 ++ b_parE0
def pre76 : RAMProgram := pre75 ++ b_NMh0
def pre77 : RAMProgram := pre76 ++ b_NMh1
def pre78 : RAMProgram := pre77 ++ b_NMb0
def pre79 : RAMProgram := pre78 ++ b_NMb1
def pre80 : RAMProgram := pre79 ++ b_NMa0
def pre81 : RAMProgram := pre80 ++ b_RXh0
def pre82 : RAMProgram := pre81 ++ b_RXh1
def pre83 : RAMProgram := pre82 ++ b_RXb0
def pre84 : RAMProgram := pre83 ++ b_RXb1
def pre85 : RAMProgram := pre84 ++ b_RXa0
def pre86 : RAMProgram := pre85 ++ b_HMIh0
def pre87 : RAMProgram := pre86 ++ b_HMIh1
def pre88 : RAMProgram := pre87 ++ b_HMIb0
def pre89 : RAMProgram := pre88 ++ b_HMIb1
def pre90 : RAMProgram := pre89 ++ b_HMIa0
def pre91 : RAMProgram := pre90 ++ b_DLh0
def pre92 : RAMProgram := pre91 ++ b_DLh1
def pre93 : RAMProgram := pre92 ++ b_DLb0c0
def pre94 : RAMProgram := pre93 ++ b_DLb0c1
def pre95 : RAMProgram := pre94 ++ b_PWh0
def pre96 : RAMProgram := pre95 ++ b_PWh1
def pre97 : RAMProgram := pre96 ++ b_PWb0
def pre98 : RAMProgram := pre97 ++ b_PWb1
def pre99 : RAMProgram := pre98 ++ b_PWa0
def pre100 : RAMProgram := pre99 ++ b_PWa1
def pre101 : RAMProgram := pre100 ++ b_DLa0
def pre102 : RAMProgram := pre101 ++ b_ELh0
def pre103 : RAMProgram := pre102 ++ b_ELh1
def pre104 : RAMProgram := pre103 ++ b_ELb0
def pre105 : RAMProgram := pre104 ++ b_RHh0
def pre106 : RAMProgram := pre105 ++ b_RHh1
def pre107 : RAMProgram := pre106 ++ b_RHb0
def pre108 : RAMProgram := pre107 ++ b_SGh0
def pre109 : RAMProgram := pre108 ++ b_SGh1
def pre110 : RAMProgram := pre109 ++ b_SGb0
def pre111 : RAMProgram := pre110 ++ b_JSh0
def pre112 : RAMProgram := pre111 ++ b_JSh1
def pre113 : RAMProgram := pre112 ++ b_JSb0
def pre114 : RAMProgram := pre113 ++ b_JSb1
def pre115 : RAMProgram := pre114 ++ b_cret00
def pre116 : RAMProgram := pre115 ++ b_cret01
def pre117 : RAMProgram := pre116 ++ b_JSa0
def pre118 : RAMProgram := pre117 ++ b_JSa1
def pre119 : RAMProgram := pre118 ++ b_SGa0
def pre120 : RAMProgram := pre119 ++ b_SGa1
def pre121 : RAMProgram := pre120 ++ b_RHa0
def pre122 : RAMProgram := pre121 ++ b_BZh0
def pre123 : RAMProgram := pre122 ++ b_BZh1
def pre124 : RAMProgram := pre123 ++ b_BZb0
def pre125 : RAMProgram := pre124 ++ b_BZb1
def pre126 : RAMProgram := pre125 ++ b_BZa0
def pre127 : RAMProgram := pre126 ++ b_BCh0
def pre128 : RAMProgram := pre127 ++ b_BCh1
def pre129 : RAMProgram := pre128 ++ b_BCb0
def pre130 : RAMProgram := pre129 ++ b_BCb1
def pre131 : RAMProgram := pre130 ++ b_BCa0
def pre132 : RAMProgram := pre131 ++ b_SCh0
def pre133 : RAMProgram := pre132 ++ b_SCh1
def pre134 : RAMProgram := pre133 ++ b_SCb0
def pre135 : RAMProgram := pre134 ++ b_SCb1
def pre136 : RAMProgram := pre135 ++ b_SCa0
def pre137 : RAMProgram := pre136 ++ b_SCa1
def pre138 : RAMProgram := pre137 ++ b_ELa0
def pre139 : RAMProgram := pre138 ++ b_MNh0
def pre140 : RAMProgram := pre139 ++ b_MNh1
def pre141 : RAMProgram := pre140 ++ b_MNb0
def pre142 : RAMProgram := pre141 ++ b_MNb1
def pre143 : RAMProgram := pre142 ++ b_cret10
def pre144 : RAMProgram := pre143 ++ b_cret11
def pre145 : RAMProgram := pre144 ++ b_MNa0c0
def pre146 : RAMProgram := pre145 ++ b_MNa0c1
def pre147 : RAMProgram := pre146 ++ b_fin0
def pre148 : RAMProgram := pre147 ++ b_chain0
def pre149 : RAMProgram := pre148 ++ b_chh0
def pre150 : RAMProgram := pre149 ++ b_chh1
def pre151 : RAMProgram := pre150 ++ b_chb0c0
def pre152 : RAMProgram := pre151 ++ b_chb0c1
def pre153 : RAMProgram := pre152 ++ b_FL_h0
def pre154 : RAMProgram := pre153 ++ b_FL_h1
def pre155 : RAMProgram := pre154 ++ b_FL_b0
def pre156 : RAMProgram := pre155 ++ b_FJh0
def pre157 : RAMProgram := pre156 ++ b_FJh1
def pre158 : RAMProgram := pre157 ++ b_FJb0
def pre159 : RAMProgram := pre158 ++ b_FJb1
def pre160 : RAMProgram := pre159 ++ b_FJa0
def pre161 : RAMProgram := pre160 ++ b_FJa1
def pre162 : RAMProgram := pre161 ++ b_FL_a0
def pre163 : RAMProgram := pre162 ++ b_FL_a1
def pre164 : RAMProgram := pre163 ++ b_che0
def pre165 : RAMProgram := pre164 ++ b_WIh0
def pre166 : RAMProgram := pre165 ++ b_WIh1
def pre167 : RAMProgram := pre166 ++ b_WIb0
def pre168 : RAMProgram := pre167 ++ b_WJh0
def pre169 : RAMProgram := pre168 ++ b_WJh1
def pre170 : RAMProgram := pre169 ++ b_WJb0
def pre171 : RAMProgram := pre170 ++ b_WKh0
def pre172 : RAMProgram := pre171 ++ b_WKh1
def pre173 : RAMProgram := pre172 ++ b_WKb0
def pre174 : RAMProgram := pre173 ++ b_WKb1
def pre175 : RAMProgram := pre174 ++ b_WKa0
def pre176 : RAMProgram := pre175 ++ b_WKa1
def pre177 : RAMProgram := pre176 ++ b_WJa0
def pre178 : RAMProgram := pre177 ++ b_WJa1
def pre179 : RAMProgram := pre178 ++ b_WIa0
def pre180 : RAMProgram := pre179 ++ b_MS_h0
def pre181 : RAMProgram := pre180 ++ b_MS_h1
def pre182 : RAMProgram := pre181 ++ b_MS_b0
def pre183 : RAMProgram := pre182 ++ b_MS_b1
def pre184 : RAMProgram := pre183 ++ b_MS_a0
def pre185 : RAMProgram := pre184 ++ b_MS_a1
def pre186 : RAMProgram := pre185 ++ b_chd0
def suf186 : RAMProgram := []
def suf185 : RAMProgram := b_chd0 ++ suf186
def suf184 : RAMProgram := b_MS_a1 ++ suf185
def suf183 : RAMProgram := b_MS_a0 ++ suf184
def suf182 : RAMProgram := b_MS_b1 ++ suf183
def suf181 : RAMProgram := b_MS_b0 ++ suf182
def suf180 : RAMProgram := b_MS_h1 ++ suf181
def suf179 : RAMProgram := b_MS_h0 ++ suf180
def suf178 : RAMProgram := b_WIa0 ++ suf179
def suf177 : RAMProgram := b_WJa1 ++ suf178
def suf176 : RAMProgram := b_WJa0 ++ suf177
def suf175 : RAMProgram := b_WKa1 ++ suf176
def suf174 : RAMProgram := b_WKa0 ++ suf175
def suf173 : RAMProgram := b_WKb1 ++ suf174
def suf172 : RAMProgram := b_WKb0 ++ suf173
def suf171 : RAMProgram := b_WKh1 ++ suf172
def suf170 : RAMProgram := b_WKh0 ++ suf171
def suf169 : RAMProgram := b_WJb0 ++ suf170
def suf168 : RAMProgram := b_WJh1 ++ suf169
def suf167 : RAMProgram := b_WJh0 ++ suf168
def suf166 : RAMProgram := b_WIb0 ++ suf167
def suf165 : RAMProgram := b_WIh1 ++ suf166
def suf164 : RAMProgram := b_WIh0 ++ suf165
def suf163 : RAMProgram := b_che0 ++ suf164
def suf162 : RAMProgram := b_FL_a1 ++ suf163
def suf161 : RAMProgram := b_FL_a0 ++ suf162
def suf160 : RAMProgram := b_FJa1 ++ suf161
def suf159 : RAMProgram := b_FJa0 ++ suf160
def suf158 : RAMProgram := b_FJb1 ++ suf159
def suf157 : RAMProgram := b_FJb0 ++ suf158
def suf156 : RAMProgram := b_FJh1 ++ suf157
def suf155 : RAMProgram := b_FJh0 ++ suf156
def suf154 : RAMProgram := b_FL_b0 ++ suf155
def suf153 : RAMProgram := b_FL_h1 ++ suf154
def suf152 : RAMProgram := b_FL_h0 ++ suf153
def suf151 : RAMProgram := b_chb0c1 ++ suf152
def suf150 : RAMProgram := b_chb0c0 ++ suf151
def suf149 : RAMProgram := b_chh1 ++ suf150
def suf148 : RAMProgram := b_chh0 ++ suf149
def suf147 : RAMProgram := b_chain0 ++ suf148
def suf146 : RAMProgram := b_fin0 ++ suf147
def suf145 : RAMProgram := b_MNa0c1 ++ suf146
def suf144 : RAMProgram := b_MNa0c0 ++ suf145
def suf143 : RAMProgram := b_cret11 ++ suf144
def suf142 : RAMProgram := b_cret10 ++ suf143
def suf141 : RAMProgram := b_MNb1 ++ suf142
def suf140 : RAMProgram := b_MNb0 ++ suf141
def suf139 : RAMProgram := b_MNh1 ++ suf140
def suf138 : RAMProgram := b_MNh0 ++ suf139
def suf137 : RAMProgram := b_ELa0 ++ suf138
def suf136 : RAMProgram := b_SCa1 ++ suf137
def suf135 : RAMProgram := b_SCa0 ++ suf136
def suf134 : RAMProgram := b_SCb1 ++ suf135
def suf133 : RAMProgram := b_SCb0 ++ suf134
def suf132 : RAMProgram := b_SCh1 ++ suf133
def suf131 : RAMProgram := b_SCh0 ++ suf132
def suf130 : RAMProgram := b_BCa0 ++ suf131
def suf129 : RAMProgram := b_BCb1 ++ suf130
def suf128 : RAMProgram := b_BCb0 ++ suf129
def suf127 : RAMProgram := b_BCh1 ++ suf128
def suf126 : RAMProgram := b_BCh0 ++ suf127
def suf125 : RAMProgram := b_BZa0 ++ suf126
def suf124 : RAMProgram := b_BZb1 ++ suf125
def suf123 : RAMProgram := b_BZb0 ++ suf124
def suf122 : RAMProgram := b_BZh1 ++ suf123
def suf121 : RAMProgram := b_BZh0 ++ suf122
def suf120 : RAMProgram := b_RHa0 ++ suf121
def suf119 : RAMProgram := b_SGa1 ++ suf120
def suf118 : RAMProgram := b_SGa0 ++ suf119
def suf117 : RAMProgram := b_JSa1 ++ suf118
def suf116 : RAMProgram := b_JSa0 ++ suf117
def suf115 : RAMProgram := b_cret01 ++ suf116
def suf114 : RAMProgram := b_cret00 ++ suf115
def suf113 : RAMProgram := b_JSb1 ++ suf114
def suf112 : RAMProgram := b_JSb0 ++ suf113
def suf111 : RAMProgram := b_JSh1 ++ suf112
def suf110 : RAMProgram := b_JSh0 ++ suf111
def suf109 : RAMProgram := b_SGb0 ++ suf110
def suf108 : RAMProgram := b_SGh1 ++ suf109
def suf107 : RAMProgram := b_SGh0 ++ suf108
def suf106 : RAMProgram := b_RHb0 ++ suf107
def suf105 : RAMProgram := b_RHh1 ++ suf106
def suf104 : RAMProgram := b_RHh0 ++ suf105
def suf103 : RAMProgram := b_ELb0 ++ suf104
def suf102 : RAMProgram := b_ELh1 ++ suf103
def suf101 : RAMProgram := b_ELh0 ++ suf102
def suf100 : RAMProgram := b_DLa0 ++ suf101
def suf99 : RAMProgram := b_PWa1 ++ suf100
def suf98 : RAMProgram := b_PWa0 ++ suf99
def suf97 : RAMProgram := b_PWb1 ++ suf98
def suf96 : RAMProgram := b_PWb0 ++ suf97
def suf95 : RAMProgram := b_PWh1 ++ suf96
def suf94 : RAMProgram := b_PWh0 ++ suf95
def suf93 : RAMProgram := b_DLb0c1 ++ suf94
def suf92 : RAMProgram := b_DLb0c0 ++ suf93
def suf91 : RAMProgram := b_DLh1 ++ suf92
def suf90 : RAMProgram := b_DLh0 ++ suf91
def suf89 : RAMProgram := b_HMIa0 ++ suf90
def suf88 : RAMProgram := b_HMIb1 ++ suf89
def suf87 : RAMProgram := b_HMIb0 ++ suf88
def suf86 : RAMProgram := b_HMIh1 ++ suf87
def suf85 : RAMProgram := b_HMIh0 ++ suf86
def suf84 : RAMProgram := b_RXa0 ++ suf85
def suf83 : RAMProgram := b_RXb1 ++ suf84
def suf82 : RAMProgram := b_RXb0 ++ suf83
def suf81 : RAMProgram := b_RXh1 ++ suf82
def suf80 : RAMProgram := b_RXh0 ++ suf81
def suf79 : RAMProgram := b_NMa0 ++ suf80
def suf78 : RAMProgram := b_NMb1 ++ suf79
def suf77 : RAMProgram := b_NMb0 ++ suf78
def suf76 : RAMProgram := b_NMh1 ++ suf77
def suf75 : RAMProgram := b_NMh0 ++ suf76
def suf74 : RAMProgram := b_parE0 ++ suf75
def suf73 : RAMProgram := b_parD0 ++ suf74
def suf72 : RAMProgram := b_parC0 ++ suf73
def suf71 : RAMProgram := b_parB0c1 ++ suf72
def suf70 : RAMProgram := b_parB0c0 ++ suf71
def suf69 : RAMProgram := b_STa0c1 ++ suf70
def suf68 : RAMProgram := b_STa0c0 ++ suf69
def suf67 : RAMProgram := b_RSa1 ++ suf68
def suf66 : RAMProgram := b_RSa0c3 ++ suf67
def suf65 : RAMProgram := b_RSa0c2 ++ suf66
def suf64 : RAMProgram := b_RSa0c1 ++ suf65
def suf63 : RAMProgram := b_RSa0c0 ++ suf64
def suf62 : RAMProgram := b_RSb1 ++ suf63
def suf61 : RAMProgram := b_RSb0 ++ suf62
def suf60 : RAMProgram := b_RSh1 ++ suf61
def suf59 : RAMProgram := b_RSh0 ++ suf60
def suf58 : RAMProgram := b_STb0c1 ++ suf59
def suf57 : RAMProgram := b_STb0c0 ++ suf58
def suf56 : RAMProgram := b_STh1 ++ suf57
def suf55 : RAMProgram := b_STh0 ++ suf56
def suf54 : RAMProgram := b_CPa0c1 ++ suf55
def suf53 : RAMProgram := b_CPa0c0 ++ suf54
def suf52 : RAMProgram := b_CPb1 ++ suf53
def suf51 : RAMProgram := b_CPb0 ++ suf52
def suf50 : RAMProgram := b_CPh1 ++ suf51
def suf49 : RAMProgram := b_CPh0 ++ suf50
def suf48 : RAMProgram := b_SQa0 ++ suf49
def suf47 : RAMProgram := b_SQb1 ++ suf48
def suf46 : RAMProgram := b_SQb0 ++ suf47
def suf45 : RAMProgram := b_SQh1 ++ suf46
def suf44 : RAMProgram := b_SQh0 ++ suf45
def suf43 : RAMProgram := b_pro0 ++ suf44
def suf42 : RAMProgram := b_CVa1 ++ suf43
def suf41 : RAMProgram := b_CVa0 ++ suf42
def suf40 : RAMProgram := b_CVb1 ++ suf41
def suf39 : RAMProgram := b_CVb0 ++ suf40
def suf38 : RAMProgram := b_CVh1 ++ suf39
def suf37 : RAMProgram := b_CVh0 ++ suf38
def suf36 : RAMProgram := b_after0 ++ suf37
def suf2 : RAMProgram := Scode ++ suf36
def suf1 : RAMProgram := b_start1 ++ suf2
def suf0 : RAMProgram := b_start0 ++ suf1
def prog : RAMProgram := suf0
end TFIMPhaseDiagram.Classical.M11

end
end


