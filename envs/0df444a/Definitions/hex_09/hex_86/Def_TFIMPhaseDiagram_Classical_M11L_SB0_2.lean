-- Prove2me | Definitions.hex_09.hex_86.Def_TFIMPhaseDiagram_Classical_M11L_SB0_2
-- name    : TFIMPhaseDiagram_Classical_M11L_SB0_2
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T21:56:34.021163+00:00
-- url     : https://prove2.me/theorems/0986f061-03cc-5617-8b9c-219534fcda9a
-- title:
--   Theorem 11 program verification, module SB0_2
-- statement:
--   Library module `SB0_2` of the machine-checked verification of the real-RAM program behind Theorem 11 (computational phase diagram of the transverse-field Ising model): the Proposition 15 cycle sampler, the main program, Hoare-style step-exact specifications of its blocks and loops, the law of the block-Glauber chain it runs, and the probabilistic accuracy analysis. The module consists of definitions and fully proved supporting lemmas; it states no open problems.
-- source:
--   A computational phase diagram for the transverse field Ising model, Theorem 11 (proof, pp. 10-11), Propositions 8, 15, 16 and Theorem 12

import Definitions.hex_a5.hex_6d.Def_TFIMPhaseDiagram_Classical_M11L_SB0_1

set_option autoImplicit false
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal
noncomputable section

namespace TFIMPhaseDiagram.Classical.S15P
open MatMulTimeLP TFIMPhaseDiagram.Classical TFIMPhaseDiagram.Classical.S15

def stepI : RAMInstruction → Tape → ℕ → State → State
  | .core (.rconst i c), _, _, s => ⟨s.pc + 1, Function.update s.R i c, s.N⟩
  | .core (.radd i j k), _, _, s => ⟨s.pc + 1, Function.update s.R i (s.R j + s.R k), s.N⟩
  | .core (.rsub i j k), _, _, s => ⟨s.pc + 1, Function.update s.R i (s.R j - s.R k), s.N⟩
  | .core (.rmul i j k), _, _, s => ⟨s.pc + 1, Function.update s.R i (s.R j * s.R k), s.N⟩
  | .core (.rdiv i j k), _, _, s => ⟨s.pc + 1, Function.update s.R i (s.R j / s.R k), s.N⟩
  | .core (.rsqrt i j), _, _, s => ⟨s.pc + 1, Function.update s.R i (Real.sqrt (s.R j)), s.N⟩
  | .core (.rload i j), _, _, s => ⟨s.pc + 1, Function.update s.R i (s.R (s.N j)), s.N⟩
  | .core (.rstore i j), _, _, s => ⟨s.pc + 1, Function.update s.R (s.N i) (s.R j), s.N⟩
  | .core (.nconst i m), _, _, s => ⟨s.pc + 1, s.R, Function.update s.N i m⟩
  | .core (.nadd i j k), _, _, s => ⟨s.pc + 1, s.R, Function.update s.N i (s.N j + s.N k)⟩
  | .core (.nsub i j k), _, _, s => ⟨s.pc + 1, s.R, Function.update s.N i (s.N j - s.N k)⟩
  | .core (.nload i j), _, _, s => ⟨s.pc + 1, s.R, Function.update s.N i (s.N (s.N j))⟩
  | .core (.nstore i j), _, _, s => ⟨s.pc + 1, s.R, Function.update s.N (s.N i) (s.N j)⟩
  | .core (.rblt i j l), _, _, s => if s.R i < s.R j then ⟨l, s.R, s.N⟩ else ⟨s.pc + 1, s.R, s.N⟩
  | .core (.nblt i j l), _, _, s => if s.N i < s.N j then ⟨l, s.R, s.N⟩ else ⟨s.pc + 1, s.R, s.N⟩
  | .core (.gauss i), ω, t, s => ⟨s.pc + 1, Function.update s.R i (ω t).1, s.N⟩
  | .core (.unif i), ω, t, s => ⟨s.pc + 1, Function.update s.R i (ω t).2, s.N⟩
  | .core .halt, _, _, s => s
  | .exp i j, _, _, s => ⟨s.pc + 1, Function.update s.R i (Real.exp (s.R j)), s.N⟩
  | .log i j, _, _, s => ⟨s.pc + 1, Function.update s.R i (Real.log (s.R j)), s.N⟩
  | .truncate i j, _, _, s => ⟨s.pc + 1, Function.update s.R i (Int.floor (s.R j)), s.N⟩
  | .toIndex i j, _, _, s => ⟨s.pc + 1, s.R, Function.update s.N i (Nat.floor (s.R j))⟩
  | .fromIndex i j, _, _, s => ⟨s.pc + 1, Function.update s.R i (s.N j), s.N⟩

lemma core_get (P : RAMProgram) (n : ℕ) (i : Instr) (h : P[n]? = some (.core i)) :
    (coreProjection P)[n]? = some i := by
  unfold coreProjection
  rw [List.getElem?_map, h]
  rfl

lemma ramStep_eq (P : RAMProgram) (ω : Tape) (t : ℕ) (s : State) (ins : RAMInstruction)
    (h : P[s.pc]? = some ins) : ramStep P ω t s = stepI ins ω t s := by
  cases ins with
  | core i =>
    have hc := core_get P s.pc i h
    unfold ramStep
    rw [h]
    simp only
    unfold MatMulTimeLP.step
    rw [hc]
    cases i <;> rfl
  | exp i j => unfold ramStep; rw [h]; rfl
  | log i j => unfold ramStep; rw [h]; rfl
  | truncate i j => unfold ramStep; rw [h]; rfl
  | toIndex i j => unfold ramStep; rw [h]; rfl
  | fromIndex i j => unfold ramStep; rw [h]; rfl

def exec (P : RAMProgram) (ω : Tape) : ℕ → State → ℕ → State
  | _, s, 0 => s
  | t, s, n + 1 => exec P ω (t + 1) (ramStep P ω t s) n

lemma exec_zero (P : RAMProgram) (ω : Tape) (t : ℕ) (s : State) : exec P ω t s 0 = s := rfl
lemma exec_succ (P : RAMProgram) (ω : Tape) (t : ℕ) (s : State) (n : ℕ) :
    exec P ω t s (n + 1) = exec P ω (t + 1) (ramStep P ω t s) n := rfl

lemma exec_add (P : RAMProgram) (ω : Tape) (t : ℕ) (s : State) (m n : ℕ) :
    exec P ω t s (m + n) = exec P ω (t + m) (exec P ω t s m) n := by
  induction m generalizing t s with
  | zero => simp [exec_zero]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega, exec_succ, ih, exec_succ]
    congr 1; omega

lemma ramState_add (P : RAMProgram) (input : List ℝ) (ω : Tape) (t n : ℕ) :
    ramState P input ω (t + n) = exec P ω t (ramState P input ω t) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc, ramState, ih, show n + 1 = n + 1 from rfl, exec_add, exec_succ, exec_zero]

def straight : RAMInstruction → Prop
  | .core (.rblt _ _ _) => False
  | .core (.nblt _ _ _) => False
  | .core .halt => False
  | _ => True

lemma stepI_pc (ins : RAMInstruction) (h : straight ins) (ω : Tape) (t : ℕ) (s : State) :
    (stepI ins ω t s).pc = s.pc + 1 := by
  cases ins with
  | core i => cases i <;> simp_all [stepI, straight]
  | _ => rfl

def runList : List RAMInstruction → Tape → ℕ → State → State
  | [], _, _, s => s
  | i :: is, ω, t, s => runList is ω (t + 1) (stepI i ω t s)

lemma exec_block (P : RAMProgram) (ω : Tape) (a : ℕ) (is : List RAMInstruction)
    (hsub : (P.drop a).take is.length = is) (hstr : ∀ ins ∈ is, straight ins)
    (t : ℕ) (s : State) (hs : s.pc = a) :
    exec P ω t s is.length = runList is ω t s := by
  induction is generalizing a t s with
  | nil => rfl
  | cons i is ih =>
    have hP : P[a]? = some i := by
      have := congrArg (fun l => l[0]?) hsub
      simp only [List.getElem?_cons_zero] at this
      rw [List.getElem?_take, if_pos (by simp), List.getElem?_drop, Nat.add_zero] at this
      exact this
    rw [List.length_cons, exec_succ, runList, ramStep_eq P ω t s i (hs ▸ hP)]
    apply ih (a + 1)
    · rw [List.length_cons] at hsub
      have key : ∀ (l : List RAMInstruction) (n : ℕ), l.take (n + 1) = i :: is → (l.drop 1).take n = is := by
        intro l n hl
        cases l with
        | nil => simp at hl
        | cons x xs => simp only [List.take_succ_cons, List.cons.injEq] at hl; simpa using hl.2
      have := key _ _ hsub
      rwa [List.drop_drop, show a + 1 = a + 1 from rfl] at this
    · exact fun ins hins => hstr ins (List.mem_cons_of_mem _ hins)
    · rw [stepI_pc i (hstr i List.mem_cons_self), hs]

lemma exec_block' (P : RAMProgram) (ω : Tape) (A is B : List RAMInstruction) (hP : P = A ++ (is ++ B))
    (hstr : ∀ ins ∈ is, straight ins) (t : ℕ) (s : State) (hs : s.pc = A.length) :
    exec P ω t s is.length = runList is ω t s := by
  apply exec_block P ω A.length is _ hstr t s hs
  rw [hP, List.drop_left, List.take_left']; rfl

lemma get_split (P : RAMProgram) (A is B : List RAMInstruction) (hP : P = A ++ (is ++ B)) (j : ℕ)
    (hj : j < is.length) : P[A.length + j]? = is[j]? := by
  rw [hP, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

lemma get_single (P : RAMProgram) (A B : List RAMInstruction) (i : RAMInstruction) (hP : P = A ++ ([i] ++ B)) :
    P[A.length]? = some i := by
  have := get_split P A [i] B hP 0 (by simp)
  simpa using this

lemma step_jmp (P : RAMProgram) (ω : Tape) (t : ℕ) (s : State) (l : ℕ)
    (h : P[s.pc]? = some (.core (.nblt 3 2 l))) (h3 : s.N 3 = 0) (h2 : s.N 2 = 1) :
    ramStep P ω t s = ⟨l, s.R, s.N⟩ := by
  rw [ramStep_eq P ω t s _ h]
  simp [stepI, h3, h2]

lemma step_nblt (P : RAMProgram) (ω : Tape) (t : ℕ) (s : State) (i j l : ℕ)
    (h : P[s.pc]? = some (.core (.nblt i j l))) :
    ramStep P ω t s = if s.N i < s.N j then ⟨l, s.R, s.N⟩ else ⟨s.pc + 1, s.R, s.N⟩ := by
  rw [ramStep_eq P ω t s _ h]; rfl

lemma step_rblt (P : RAMProgram) (ω : Tape) (t : ℕ) (s : State) (i j l : ℕ)
    (h : P[s.pc]? = some (.core (.rblt i j l))) :
    ramStep P ω t s = if s.R i < s.R j then ⟨l, s.R, s.N⟩ else ⟨s.pc + 1, s.R, s.N⟩ := by
  rw [ramStep_eq P ω t s _ h]; rfl

def loopIter (body : List RAMInstruction) (ω : Tape) (h : ℕ) : ℕ → ℕ → State → State
  | 0, _, s => s
  | i + 1, t, s => loopIter body ω h i (t + body.length + 2)
      (let s' := runList body ω (t + 1) ⟨h + 2, s.R, s.N⟩; ⟨h, s'.R, s'.N⟩)

lemma exec_one (P : RAMProgram) (ω : Tape) (t : ℕ) (s : State) : exec P ω t s 1 = ramStep P ω t s := rfl

lemma runList_pc (ω : Tape) : ∀ (bl : List RAMInstruction) (tt : ℕ) (ss : State), (∀ ins ∈ bl, straight ins) →
    (runList bl ω tt ss).pc = ss.pc + bl.length := by
  intro bl
  induction bl with
  | nil => intro tt ss _; simp [runList]
  | cons i bl ihb =>
    intro tt ss hb
    simp only [runList, List.length_cons]
    rw [ihb (tt + 1) _ (fun x hx => hb x (List.mem_cons_of_mem _ hx)), stepI_pc i (hb i List.mem_cons_self)]
    omega

lemma loop_run (P : RAMProgram) (ω : Tape) (h ex c lim : ℕ) (body : List RAMInstruction)
    (hhead : P[h]? = some (.core (.nblt c lim (h + 2))))
    (hjmp : P[h + 1]? = some (.core (.nblt 3 2 ex)))
    (hbody : (P.drop (h + 2)).take body.length = body) (hstr : ∀ ins ∈ body, straight ins)
    (hback : P[h + 2 + body.length]? = some (.core (.nblt 3 2 h))) :
    ∀ (n t : ℕ) (s : State), s.pc = h →
      (∀ i ≤ n, (loopIter body ω h i t s).N 3 = 0 ∧ (loopIter body ω h i t s).N 2 = 1) →
      (∀ i < n, (loopIter body ω h i t s).N c < (loopIter body ω h i t s).N lim) →
      ¬ ((loopIter body ω h n t s).N c < (loopIter body ω h n t s).N lim) →
      exec P ω t s (n * (body.length + 2) + 2) =
        ⟨ex, (loopIter body ω h n t s).R, (loopIter body ω h n t s).N⟩ := by
  intro n
  induction n with
  | zero =>
    intro t s hs hconst _ hstop
    simp only [loopIter] at hstop hconst ⊢
    have h0 := hconst 0 le_rfl
    simp only [loopIter] at h0
    rw [zero_mul, zero_add, show (2:ℕ) = 1 + 1 from rfl, exec_add, exec_one, exec_one,
      step_nblt P ω t s c lim (h+2) (hs ▸ hhead), if_neg hstop]
    exact step_jmp P ω (t+1) _ ex (by show P[s.pc + 1]? = _; rw [hs]; exact hjmp) h0.1 h0.2
  | succ n ih =>
    intro t s hs hconst hgo hstop
    have hgo0 := hgo 0 (Nat.succ_pos n)
    simp only [loopIter] at hgo0
    set s1 : State := ⟨h + 2, s.R, s.N⟩ with hs1
    set s2 := runList body ω (t + 1) s1 with hs2
    have hpc2 : s2.pc = h + 2 + body.length := by
      rw [hs2, runList_pc ω body (t+1) s1 hstr]
    have hc1 := hconst 1 (by omega)
    simp only [loopIter] at hc1
    have hiter : exec P ω t s (body.length + 2) = ⟨h, s2.R, s2.N⟩ := by
      rw [show body.length + 2 = 1 + (body.length + 1) by omega, exec_add, exec_one,
        step_nblt P ω t s c lim (h+2) (hs ▸ hhead), if_pos hgo0, exec_add,
        exec_block P ω (h + 2) body hbody hstr (t+1) s1 rfl, exec_one]
      exact step_jmp P ω _ s2 h (by rw [hpc2]; exact hback) hc1.1 hc1.2
    rw [show (n + 1) * (body.length + 2) + 2 = (body.length + 2) + (n * (body.length + 2) + 2) by ring,
      exec_add, hiter]
    have := ih (t + (body.length + 2)) ⟨h, s2.R, s2.N⟩ rfl
      (fun i hi => by have := hconst (i+1) (by omega); simpa only [loopIter, Nat.add_assoc] using this)
      (fun i hi => by have := hgo (i+1) (by omega); simpa only [loopIter, Nat.add_assoc] using this)
      (by simpa only [loopIter, Nat.add_assoc] using hstop)
    rw [this]
    rfl

set_option maxRecDepth 8000

def b_start0 : RAMProgram := [.core (.nconst 2 1)]
def b_start1 : RAMProgram := [.core (.nblt 3 2 439)]
def b_hdr0 : RAMProgram := [.core (.nconst 2 1),
  .core (.nconst 3 0),
  .core (.rload 0 24),
  .toIndex 0 0,
  .core (.nadd 9 24 2),
  .core (.rload 0 9),
  .toIndex 1 0,
  .core (.nconst 13 9),
  .core (.nconst 16 2),
  .core (.nconst 17 3),
  .core (.nconst 18 4),
  .core (.nconst 19 5),
  .core (.nconst 20 6),
  .core (.nconst 21 7),
  .core (.nconst 22 8)]
def b_hdr1 : RAMProgram := [.core (.nblt 1 2 22)]
def b_hdrPar0 : RAMProgram := [.core (.nadd 4 0 0),
  .core (.nadd 4 4 18),
  .core (.nconst 7 4)]
def b_hdrPar1 : RAMProgram := [.core (.nblt 3 2 26)]
def b_hdrOrd0 : RAMProgram := [.core (.nadd 4 0 0),
  .core (.nadd 4 4 0),
  .core (.nadd 4 4 16),
  .core (.nadd 7 0 16)]
def b_hdrCommon0 : RAMProgram := [.core (.nadd 5 24 3),
  .core (.nadd 6 5 4),
  .core (.nadd 14 0 0),
  .core (.nadd 14 14 0),
  .core (.nadd 14 14 0),
  .core (.nadd 14 14 0),
  .core (.nadd 14 14 0),
  .core (.nadd 14 14 0),
  .core (.nadd 14 14 0),
  .core (.nadd 14 14 0),
  .core (.nadd 14 14 13),
  .core (.nadd 14 14 6)]
def b_caseTest0 : RAMProgram := [.core (.nblt 1 2 107)]
def b_parLoad0 : RAMProgram := [.core (.nadd 9 5 16),
  .core (.rload 1 9),
  .core (.nadd 9 5 17),
  .core (.rload 2 9),
  .core (.rconst 0 0)]
def b_parTest0 : RAMProgram := [.core (.rblt 0 1 76)]
def b_szero0 : RAMProgram := [.core (.nadd 9 14 2),
  .core (.rstore 9 2),
  .core (.rconst 0 0),
  .core (.nadd 9 14 3),
  .core (.rstore 9 0),
  .core (.nadd 9 14 16),
  .core (.rstore 9 0),
  .core (.nadd 9 14 17),
  .core (.rstore 9 0),
  .core (.nadd 9 14 19),
  .core (.rstore 9 0),
  .core (.rconst 0 1),
  .core (.nadd 9 14 18),
  .core (.rstore 9 0),
  .core (.nadd 9 14 20),
  .core (.rstore 9 2),
  .core (.nadd 11 14 3),
  .core (.nconst 12 0),
  .core (.nconst 3 0),
  .core (.nconst 3 0),
  .core (.nconst 3 0),
  .core (.nconst 3 0),
  .core (.nconst 3 0),
  .core (.nconst 3 0),
  .core (.nconst 3 0),
  .core (.nconst 3 0),
  .core (.nconst 3 0),
  .core (.nconst 3 0),
  .core (.nconst 3 0),
  .core (.nconst 3 0)]
def b_szeroJmp0 : RAMProgram := [.core (.nblt 3 2 144)]
def b_spos0 : RAMProgram := [.fromIndex 3 0,
  .core (.rdiv 4 1 3),
  .exp 5 4,
  .core (.rconst 0 0),
  .core (.rsub 6 0 4),
  .exp 6 6,
  .core (.radd 7 5 6),
  .core (.rsub 8 5 6),
  .core (.rdiv 7 7 8),
  .log 7 7,
  .core (.rconst 0 2),
  .core (.rdiv 7 7 0),
  .core (.nadd 9 14 3),
  .core (.rstore 9 7),
  .core (.rconst 0 0),
  .core (.nadd 9 14 2),
  .core (.rstore 9 0),
  .core (.nadd 9 14 18),
  .core (.rstore 9 0),
  .core (.nadd 9 14 20),
  .core (.rstore 9 0),
  .core (.nadd 9 14 16),
  .core (.rstore 9 2),
  .core (.rconst 0 1),
  .core (.nadd 9 14 17),
  .core (.rstore 9 0),
  .core (.nadd 9 14 19),
  .core (.rstore 9 0),
  .core (.nadd 11 14 3),
  .core (.nconst 12 0)]
def b_sposJmp0 : RAMProgram := [.core (.nblt 3 2 144)]
def b_sord0 : RAMProgram := [.core (.rconst 0 0),
  .core (.nadd 9 14 2),
  .core (.rstore 9 0),
  .core (.nadd 9 14 16),
  .core (.rstore 9 0),
  .core (.nadd 9 14 18),
  .core (.rstore 9 0),
  .core (.nadd 9 14 20),
  .core (.rstore 9 0),
  .core (.rconst 0 1),
  .core (.nadd 9 14 17),
  .core (.rstore 9 0),
  .core (.nadd 9 14 19),
  .core (.rstore 9 0),
  .core (.nadd 11 5 16),
  .core (.nconst 12 1),
  .core (.nconst 3 0),
  .core (.nconst 3 0),
  .core (.nconst 3 0),
  .core (.nconst 3 0),
  .core (.nconst 3 0),
  .core (.nconst 3 0),
  .core (.nconst 3 0),
  .core (.nconst 3 0),
  .core (.nconst 3 0),
  .core (.nconst 3 0),
  .core (.nconst 3 0),
  .core (.nconst 3 0),
  .core (.nconst 3 0),
  .core (.nconst 3 0),
  .core (.nconst 3 0),
  .core (.nconst 3 0),
  .core (.nconst 3 0),
  .core (.nconst 3 0),
  .core (.nconst 3 0),
  .core (.nconst 3 0),
  .core (.nconst 3 0)]
def b_setupPre0 : RAMProgram := [.core (.nadd 9 14 17),
  .core (.rload 1 9),
  .core (.nadd 9 14 18),
  .core (.rload 2 9),
  .core (.nadd 9 14 19),
  .core (.rload 3 9),
  .core (.nadd 9 14 20),
  .core (.rload 4 9),
  .core (.nadd 7 5 7),
  .core (.nadd 10 6 3),
  .core (.nconst 8 0)]
def b_setupHead0 : RAMProgram := [.core (.nblt 8 0 157)]
def b_setupHead1 : RAMProgram := [.core (.nblt 3 2 202)]
def b_setupBody0 : RAMProgram := [.core (.rload 5 7),
  .core (.nadd 9 7 2),
  .core (.rload 6 9),
  .core (.rmul 7 5 5),
  .core (.rconst 0 1),
  .core (.rsub 7 0 7),
  .exp 8 6,
  .core (.rmul 8 7 8),
  .core (.radd 9 5 0),
  .core (.rmul 9 5 9),
  .core (.rconst 0 2),
  .core (.rdiv 9 9 0),
  .core (.radd 8 8 9),
  .core (.nadd 9 10 3),
  .core (.rstore 9 8),
  .core (.rconst 0 0),
  .core (.rsub 8 0 6),
  .exp 8 8,
  .core (.rmul 8 7 8),
  .core (.rconst 0 1),
  .core (.rsub 9 5 0),
  .core (.rmul 9 5 9),
  .core (.rconst 0 2),
  .core (.rdiv 9 9 0),
  .core (.radd 8 8 9),
  .core (.nadd 9 10 2),
  .core (.rstore 9 8),
  .core (.rload 5 11),
  .exp 6 5,
  .core (.rmul 6 1 6),
  .core (.radd 6 6 2),
  .core (.nadd 9 10 16),
  .core (.rstore 9 6),
  .core (.rconst 0 0),
  .core (.rsub 6 0 5),
  .exp 6 6,
  .core (.rmul 6 3 6),
  .core (.radd 6 6 4),
  .core (.nadd 9 10 17),
  .core (.rstore 9 6),
  .core (.nadd 10 10 13),
  .core (.nadd 7 7 16),
  .core (.nadd 11 11 12),
  .core (.nadd 8 8 2)]
def b_setupJmp0 : RAMProgram := [.core (.nblt 3 2 155)]
def b_fixup0 : RAMProgram := [.core (.nsub 23 10 13),
  .core (.nadd 9 14 16),
  .core (.rload 1 9),
  .core (.nadd 9 14 2),
  .core (.rload 2 9),
  .core (.nadd 9 23 16),
  .core (.rload 3 9),
  .core (.nadd 9 23 17),
  .core (.rload 4 9),
  .core (.rconst 0 1),
  .core (.rsub 5 0 1),
  .core (.rmul 6 5 3),
  .core (.rmul 7 1 4),
  .core (.radd 6 6 7),
  .core (.nadd 9 23 16),
  .core (.rstore 9 6),
  .core (.rmul 6 5 4),
  .core (.rmul 7 1 3),
  .core (.radd 6 6 7),
  .core (.rsub 8 0 2),
  .core (.rmul 6 6 8),
  .core (.nadd 9 23 17),
  .core (.rstore 9 6),
  .core (.nadd 9 10 18),
  .core (.rstore 9 0),
  .core (.nadd 9 10 21),
  .core (.rstore 9 0),
  .core (.nadd 9 10 19),
  .core (.rstore 9 2),
  .core (.nadd 9 10 20),
  .core (.rstore 9 2),
  .core (.rsub 2 0 2),
  .core (.nadd 9 14 2),
  .core (.rload 1 9),
  .core (.nconst 8 0)]
def b_backHead0 : RAMProgram := [.core (.nblt 8 0 239)]
def b_backHead1 : RAMProgram := [.core (.nblt 3 2 307)]
def b_backBody0 : RAMProgram := [.core (.nsub 23 10 13),
  .core (.nadd 9 23 16),
  .core (.rload 3 9),
  .core (.nadd 9 23 17),
  .core (.rload 4 9),
  .core (.nadd 9 10 19),
  .core (.rload 6 9),
  .core (.rmul 6 2 6),
  .core (.nadd 9 10 21),
  .core (.rload 7 9),
  .core (.rmul 7 1 7),
  .core (.radd 6 6 7),
  .core (.rmul 6 4 6),
  .core (.nadd 9 10 18),
  .core (.rload 7 9),
  .core (.rmul 7 3 7),
  .core (.radd 6 6 7),
  .core (.nadd 9 23 3),
  .core (.rload 5 9),
  .core (.rmul 6 5 6),
  .core (.nadd 9 23 18),
  .core (.rstore 9 6),
  .core (.nadd 9 10 18),
  .core (.rload 6 9),
  .core (.rmul 6 2 6),
  .core (.nadd 9 10 20),
  .core (.rload 7 9),
  .core (.rmul 7 1 7),
  .core (.radd 6 6 7),
  .core (.rmul 6 4 6),
  .core (.nadd 9 10 19),
  .core (.rload 7 9),
  .core (.rmul 7 3 7),
  .core (.radd 6 6 7),
  .core (.nadd 9 23 2),
  .core (.rload 5 9),
  .core (.rmul 6 5 6),
  .core (.nadd 9 23 19),
  .core (.rstore 9 6),
  .core (.nadd 9 10 21),
  .core (.rload 6 9),
  .core (.rmul 6 2 6),
  .core (.rmul 6 4 6),
  .core (.nadd 9 10 20),
  .core (.rload 7 9),
  .core (.rmul 7 3 7),
  .core (.radd 6 6 7),
  .core (.nadd 9 23 3),
  .core (.rload 5 9),
  .core (.rmul 6 5 6),
  .core (.nadd 9 23 20),
  .core (.rstore 9 6),
  .core (.nadd 9 10 20),
  .core (.rload 6 9),
  .core (.rmul 6 2 6),
  .core (.rmul 6 4 6),
  .core (.nadd 9 10 21),
  .core (.rload 7 9),
  .core (.rmul 7 3 7),
  .core (.radd 6 6 7),
  .core (.nadd 9 23 2),
  .core (.rload 5 9),
  .core (.rmul 6 5 6),
  .core (.nadd 9 23 21),
  .core (.rstore 9 6),
  .core (.nsub 10 10 13),
  .core (.nadd 8 8 2)]
def b_backJmp0 : RAMProgram := [.core (.nblt 3 2 237)]
def b_fwd00 : RAMProgram := [.core (.nadd 9 10 21),
  .core (.rload 3 9),
  .core (.rmul 3 2 3),
  .core (.nadd 9 10 19),
  .core (.rload 4 9),
  .core (.rmul 4 1 4),
  .core (.radd 3 3 4),
  .core (.nadd 9 10 18),
  .core (.rload 4 9),
  .core (.radd 4 3 4),
  .core (.rdiv 5 3 4),
  .core (.unif 6),
  .core (.rsub 7 6 5),
  .core (.nadd 9 10 22),
  .core (.rstore 9 7),
  .core (.rmul 6 7 7),
  .core (.rconst 0 1),
  .core (.radd 6 6 0),
  .core (.rdiv 6 7 6),
  .truncate 6 6,
  .core (.rconst 0 0),
  .core (.rsub 6 0 6),
  .core (.rmul 9 2 6),
  .core (.radd 8 6 0),
  .core (.nconst 8 1)]
def b_fwdHead0 : RAMProgram := [.core (.nblt 8 0 334)]
def b_fwdHead1 : RAMProgram := [.core (.nblt 3 2 422)]
def b_fwdBody0 : RAMProgram := [.core (.nadd 23 10 13),
  .core (.rconst 0 1),
  .core (.rsub 3 0 8),
  .core (.nadd 9 10 3),
  .core (.rload 5 9),
  .core (.rmul 5 3 5),
  .core (.nadd 9 10 2),
  .core (.rload 6 9),
  .core (.rmul 6 8 6),
  .core (.radd 4 5 6),
  .core (.nadd 9 10 16),
  .core (.rload 5 9),
  .core (.rmul 5 8 5),
  .core (.nadd 9 10 17),
  .core (.rload 6 9),
  .core (.rmul 6 3 6),
  .core (.radd 5 5 6),
  .core (.rmul 6 1 9),
  .core (.rmul 6 6 3),
  .core (.rconst 0 1),
  .core (.rsub 6 0 6),
  .core (.rmul 5 5 6),
  .core (.rmul 5 4 5),
  .core (.rsub 6 0 9),
  .core (.rmul 6 3 6),
  .core (.rmul 6 1 6),
  .core (.radd 6 9 6),
  .core (.nadd 9 23 19),
  .core (.rload 7 9),
  .core (.rconst 0 1),
  .core (.rsub 0 0 6),
  .core (.rmul 7 0 7),
  .core (.nadd 9 23 21),
  .core (.rload 0 9),
  .core (.rmul 0 6 0),
  .core (.radd 7 7 0),
  .core (.rmul 5 5 7),
  .core (.nadd 9 10 16),
  .core (.rload 6 9),
  .core (.rmul 6 3 6),
  .core (.nadd 9 10 17),
  .core (.rload 7 9),
  .core (.rmul 7 8 7),
  .core (.radd 6 6 7),
  .core (.rmul 7 1 9),
  .core (.rmul 7 7 8),
  .core (.rconst 0 1),
  .core (.rsub 7 0 7),
  .core (.rmul 6 6 7),
  .core (.rmul 6 4 6),
  .core (.rsub 7 0 9),
  .core (.rmul 7 8 7),
  .core (.rmul 7 1 7),
  .core (.radd 7 9 7),
  .core (.rsub 4 0 7),
  .core (.nadd 9 23 18),
  .core (.rload 0 9),
  .core (.rmul 4 4 0),
  .core (.nadd 9 23 20),
  .core (.rload 0 9),
  .core (.rmul 0 7 0),
  .core (.radd 4 4 0),
  .core (.rmul 6 6 4),
  .core (.radd 6 5 6),
  .core (.rdiv 5 5 6),
  .core (.unif 6),
  .core (.rsub 7 6 5),
  .core (.nadd 9 23 22),
  .core (.rstore 9 7),
  .core (.rmul 6 7 7),
  .core (.rconst 0 1),
  .core (.radd 6 6 0),
  .core (.rdiv 6 7 6),
  .truncate 6 6,
  .core (.rconst 0 0),
  .core (.rsub 6 0 6),
  .core (.rsub 7 8 6),
  .core (.rmul 7 7 7),
  .core (.rmul 7 1 7),
  .core (.rconst 0 1),
  .core (.rsub 4 0 9),
  .core (.rmul 7 7 4),
  .core (.radd 9 9 7),
  .core (.rconst 0 0),
  .core (.radd 8 6 0),
  .core (.nadd 10 10 13),
  .core (.nadd 8 8 2)]
def b_fwdJmp0 : RAMProgram := [.core (.nblt 3 2 332)]
def b_outPre0 : RAMProgram := [.core (.nconst 8 0),
  .core (.nadd 10 6 22),
  .core (.nadd 23 25 3)]
def b_outHead0 : RAMProgram := [.core (.nblt 8 0 427)]
def b_outHead1 : RAMProgram := [.core (.nblt 3 2 433)]
def b_outBody0 : RAMProgram := [.core (.rload 0 10),
  .core (.rstore 23 0),
  .core (.nadd 10 10 13),
  .core (.nadd 23 23 2),
  .core (.nadd 8 8 2)]
def b_outJmp0 : RAMProgram := [.core (.nblt 3 2 425)]
def b_after0 : RAMProgram := [.core (.nconst 2 1),
  .core (.nconst 3 0),
  .core (.nadd 28 28 33),
  .core (.nadd 32 32 27),
  .core (.nadd 29 29 2)]
def b_mainJmp0 : RAMProgram := [.core (.nblt 3 2 480)]
def b_pro0 : RAMProgram := [.core (.nconst 2 1),
  .core (.nconst 3 0),
  .toIndex 26 0,
  .toIndex 27 1,
  .core (.nconst 16 2),
  .core (.nconst 17 3),
  .core (.nconst 18 4),
  .core (.nconst 38 0),
  .core (.nconst 35 0)]
def b_sqHead0 : RAMProgram := [.core (.nblt 35 26 450)]
def b_sqHead1 : RAMProgram := [.core (.nblt 3 2 453)]
def b_sqBody0 : RAMProgram := [.core (.nadd 38 38 26),
  .core (.nadd 35 35 2)]
def b_sqJmp0 : RAMProgram := [.core (.nblt 3 2 448)]
def b_lenPre0 : RAMProgram := [.core (.nadd 28 38 16),
  .core (.nconst 29 0),
  .core (.nadd 37 27 27)]
def b_lenHead0 : RAMProgram := [.core (.nblt 29 26 458)]
def b_lenHead1 : RAMProgram := [.core (.nblt 3 2 469)]
def b_lenBody0 : RAMProgram := [.core (.rload 0 28),
  .toIndex 34 0]
def b_lenTest0 : RAMProgram := [.core (.nblt 34 2 464)]
def b_lenPar0 : RAMProgram := [.core (.nadd 28 28 37),
  .core (.nadd 28 28 17)]
def b_lenPar1 : RAMProgram := [.core (.nblt 3 2 467)]
def b_lenOrd0 : RAMProgram := [.core (.nadd 28 28 37),
  .core (.nadd 28 28 27),
  .core (.nadd 28 28 2)]
def b_lenNext0 : RAMProgram := [.core (.nadd 29 29 2)]
def b_lenJmp0 : RAMProgram := [.core (.nblt 3 2 456)]
def b_mainPre0 : RAMProgram := [.core (.nadd 30 28 3),
  .core (.nadd 31 30 3),
  .core (.nconst 35 0)]
def b_hbHead0 : RAMProgram := [.core (.nblt 35 26 474)]
def b_hbHead1 : RAMProgram := [.core (.nblt 3 2 477)]
def b_hbBody0 : RAMProgram := [.core (.nadd 31 31 27),
  .core (.nadd 35 35 2)]
def b_hbJmp0 : RAMProgram := [.core (.nblt 3 2 472)]
def b_mainInit0 : RAMProgram := [.core (.nadd 28 38 16),
  .core (.nadd 32 30 3),
  .core (.nconst 29 0)]
def b_mainHead0 : RAMProgram := [.core (.nblt 29 26 482)]
def b_mainHead1 : RAMProgram := [.core (.nblt 3 2 504)]
def b_stage0 : RAMProgram := [.fromIndex 0 27,
  .core (.rstore 31 0),
  .core (.rload 0 28),
  .toIndex 34 0]
def b_stTest0 : RAMProgram := [.core (.nblt 34 2 489)]
def b_stPar0 : RAMProgram := [.core (.nadd 33 37 17)]
def b_stPar1 : RAMProgram := [.core (.nblt 3 2 491)]
def b_stOrd0 : RAMProgram := [.core (.nadd 33 37 27),
  .core (.nadd 33 33 2)]
def b_stCopyPre0 : RAMProgram := [.core (.nconst 35 0)]
def b_stHead0 : RAMProgram := [.core (.nblt 35 33 494)]
def b_stHead1 : RAMProgram := [.core (.nblt 3 2 501)]
def b_stBody0 : RAMProgram := [.core (.nadd 36 28 35),
  .core (.rload 0 36),
  .core (.nadd 36 31 35),
  .core (.nadd 36 36 2),
  .core (.rstore 36 0),
  .core (.nadd 35 35 2)]
def b_stJmp0 : RAMProgram := [.core (.nblt 3 2 492)]
def b_call0 : RAMProgram := [.core (.nadd 24 31 3),
  .core (.nadd 25 32 3)]
def b_call1 : RAMProgram := [.core (.nblt 3 2 2)]
def b_fin0 : RAMProgram := [.core .halt]
def prog : RAMProgram := b_start0 ++ b_start1 ++ b_hdr0 ++ b_hdr1 ++ b_hdrPar0 ++ b_hdrPar1 ++ b_hdrOrd0 ++ b_hdrCommon0 ++ b_caseTest0 ++ b_parLoad0 ++ b_parTest0 ++ b_szero0 ++ b_szeroJmp0 ++ b_spos0 ++ b_sposJmp0 ++ b_sord0 ++ b_setupPre0 ++ b_setupHead0 ++ b_setupHead1 ++ b_setupBody0 ++ b_setupJmp0 ++ b_fixup0 ++ b_backHead0 ++ b_backHead1 ++ b_backBody0 ++ b_backJmp0 ++ b_fwd00 ++ b_fwdHead0 ++ b_fwdHead1 ++ b_fwdBody0 ++ b_fwdJmp0 ++ b_outPre0 ++ b_outHead0 ++ b_outHead1 ++ b_outBody0 ++ b_outJmp0 ++ b_after0 ++ b_mainJmp0 ++ b_pro0 ++ b_sqHead0 ++ b_sqHead1 ++ b_sqBody0 ++ b_sqJmp0 ++ b_lenPre0 ++ b_lenHead0 ++ b_lenHead1 ++ b_lenBody0 ++ b_lenTest0 ++ b_lenPar0 ++ b_lenPar1 ++ b_lenOrd0 ++ b_lenNext0 ++ b_lenJmp0 ++ b_mainPre0 ++ b_hbHead0 ++ b_hbHead1 ++ b_hbBody0 ++ b_hbJmp0 ++ b_mainInit0 ++ b_mainHead0 ++ b_mainHead1 ++ b_stage0 ++ b_stTest0 ++ b_stPar0 ++ b_stPar1 ++ b_stOrd0 ++ b_stCopyPre0 ++ b_stHead0 ++ b_stHead1 ++ b_stBody0 ++ b_stJmp0 ++ b_call0 ++ b_call1 ++ b_fin0
lemma len_start0 : b_start0.length = 1 := rfl
lemma len_start1 : b_start1.length = 1 := rfl
lemma len_hdr0 : b_hdr0.length = 15 := rfl
lemma len_hdr1 : b_hdr1.length = 1 := rfl
lemma len_hdrPar0 : b_hdrPar0.length = 3 := rfl
lemma len_hdrPar1 : b_hdrPar1.length = 1 := rfl
lemma len_hdrOrd0 : b_hdrOrd0.length = 4 := rfl
lemma len_hdrCommon0 : b_hdrCommon0.length = 12 := rfl
lemma len_caseTest0 : b_caseTest0.length = 1 := rfl
lemma len_parLoad0 : b_parLoad0.length = 5 := rfl
lemma len_parTest0 : b_parTest0.length = 1 := rfl
lemma len_szero0 : b_szero0.length = 30 := rfl
lemma len_szeroJmp0 : b_szeroJmp0.length = 1 := rfl
lemma len_spos0 : b_spos0.length = 30 := rfl
lemma len_sposJmp0 : b_sposJmp0.length = 1 := rfl
lemma len_sord0 : b_sord0.length = 37 := rfl
lemma len_setupPre0 : b_setupPre0.length = 11 := rfl
lemma len_setupHead0 : b_setupHead0.length = 1 := rfl
lemma len_setupHead1 : b_setupHead1.length = 1 := rfl
lemma len_setupBody0 : b_setupBody0.length = 44 := rfl
lemma len_setupJmp0 : b_setupJmp0.length = 1 := rfl
lemma len_fixup0 : b_fixup0.length = 35 := rfl
lemma len_backHead0 : b_backHead0.length = 1 := rfl
lemma len_backHead1 : b_backHead1.length = 1 := rfl
lemma len_backBody0 : b_backBody0.length = 67 := rfl
lemma len_backJmp0 : b_backJmp0.length = 1 := rfl
lemma len_fwd00 : b_fwd00.length = 25 := rfl
lemma len_fwdHead0 : b_fwdHead0.length = 1 := rfl
lemma len_fwdHead1 : b_fwdHead1.length = 1 := rfl
lemma len_fwdBody0 : b_fwdBody0.length = 87 := rfl
lemma len_fwdJmp0 : b_fwdJmp0.length = 1 := rfl
lemma len_outPre0 : b_outPre0.length = 3 := rfl
lemma len_outHead0 : b_outHead0.length = 1 := rfl
lemma len_outHead1 : b_outHead1.length = 1 := rfl
lemma len_outBody0 : b_outBody0.length = 5 := rfl
lemma len_outJmp0 : b_outJmp0.length = 1 := rfl
lemma len_after0 : b_after0.length = 5 := rfl
lemma len_mainJmp0 : b_mainJmp0.length = 1 := rfl
lemma len_pro0 : b_pro0.length = 9 := rfl
lemma len_sqHead0 : b_sqHead0.length = 1 := rfl
lemma len_sqHead1 : b_sqHead1.length = 1 := rfl
lemma len_sqBody0 : b_sqBody0.length = 2 := rfl
lemma len_sqJmp0 : b_sqJmp0.length = 1 := rfl
lemma len_lenPre0 : b_lenPre0.length = 3 := rfl
lemma len_lenHead0 : b_lenHead0.length = 1 := rfl
lemma len_lenHead1 : b_lenHead1.length = 1 := rfl
lemma len_lenBody0 : b_lenBody0.length = 2 := rfl
lemma len_lenTest0 : b_lenTest0.length = 1 := rfl
lemma len_lenPar0 : b_lenPar0.length = 2 := rfl
lemma len_lenPar1 : b_lenPar1.length = 1 := rfl
lemma len_lenOrd0 : b_lenOrd0.length = 3 := rfl
lemma len_lenNext0 : b_lenNext0.length = 1 := rfl
lemma len_lenJmp0 : b_lenJmp0.length = 1 := rfl
lemma len_mainPre0 : b_mainPre0.length = 3 := rfl
lemma len_hbHead0 : b_hbHead0.length = 1 := rfl
lemma len_hbHead1 : b_hbHead1.length = 1 := rfl
lemma len_hbBody0 : b_hbBody0.length = 2 := rfl
lemma len_hbJmp0 : b_hbJmp0.length = 1 := rfl
lemma len_mainInit0 : b_mainInit0.length = 3 := rfl
lemma len_mainHead0 : b_mainHead0.length = 1 := rfl
lemma len_mainHead1 : b_mainHead1.length = 1 := rfl
lemma len_stage0 : b_stage0.length = 4 := rfl
lemma len_stTest0 : b_stTest0.length = 1 := rfl
lemma len_stPar0 : b_stPar0.length = 1 := rfl
lemma len_stPar1 : b_stPar1.length = 1 := rfl
lemma len_stOrd0 : b_stOrd0.length = 2 := rfl
lemma len_stCopyPre0 : b_stCopyPre0.length = 1 := rfl
lemma len_stHead0 : b_stHead0.length = 1 := rfl
lemma len_stHead1 : b_stHead1.length = 1 := rfl
lemma len_stBody0 : b_stBody0.length = 6 := rfl
lemma len_stJmp0 : b_stJmp0.length = 1 := rfl
lemma len_call0 : b_call0.length = 2 := rfl
end TFIMPhaseDiagram.Classical.S15P


