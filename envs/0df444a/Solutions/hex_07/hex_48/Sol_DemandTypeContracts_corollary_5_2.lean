-- Prove2me | solution 1 for DemandTypeContracts.corollary_5_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:32:23.181917+00:00
-- url     : https://prove2.me/submissions/26730622-7038-4c81-b5f8-32ee185bfa09

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model
import Theorems.hex_d0.hex_88.Thm_DemandTypeContracts_facetNormal_of_demandSet_pair
import Theorems.hex_21.hex_cc.Thm_DemandTypeContracts_theorem_5_3_correctness
import Theorems.hex_c8.hex_56.Thm_DemandTypeContracts_theorem_4_1

/-! # A small Hoare logic for the unit-cost real-RAM of the mission

Structured commands are compiled to the flat instruction list `Program`; jumps are absolute.
Registers `N 1 = 0` and `N 2 = 1` are reserved constants used for unconditional jumps. -/

namespace DemandTypeContracts
namespace RAM

abbrev Assn := (ℕ → ℕ) → (ℕ → ℝ) → List (ℕ × ℕ) → Prop

def sat (s : MachineState) (A : Assn) : Prop := A s.natReg s.realReg s.output

def jmp (t : ℕ) : Instr := .jumpIfNatLt 1 2 t

def WF (N : ℕ → ℕ) : Prop := N 1 = 0 ∧ N 2 = 1

inductive Cmd where
  | skip
  | basic (i : Instr)
  | seq (c1 c2 : Cmd)
  | ifN (a b : ℕ) (c1 c2 : Cmd)
  | ifR (a b : ℕ) (c1 c2 : Cmd)
  | whileN (a b : ℕ) (body : Cmd)

namespace Cmd

def len : Cmd → ℕ
  | skip => 0
  | basic _ => 1
  | seq c1 c2 => c1.len + c2.len
  | ifN _ _ c1 c2 => c1.len + c2.len + 2
  | ifR _ _ c1 c2 => c1.len + c2.len + 2
  | whileN _ _ b => b.len + 3

def compile : Cmd → ℕ → List Instr
  | skip, _ => []
  | basic i, _ => [i]
  | seq c1 c2, off => c1.compile off ++ c2.compile (off + c1.len)
  | ifN a b c1 c2, off =>
      [Instr.jumpIfNatLt a b (off + c2.len + 2)] ++ c2.compile (off + 1) ++
        [jmp (off + c2.len + 2 + c1.len)] ++ c1.compile (off + c2.len + 2)
  | ifR a b c1 c2, off =>
      [Instr.jumpIfRealLt a b (off + c2.len + 2)] ++ c2.compile (off + 1) ++
        [jmp (off + c2.len + 2 + c1.len)] ++ c1.compile (off + c2.len + 2)
  | whileN a b body, off =>
      [Instr.jumpIfNatLt a b (off + 2), jmp (off + body.len + 3)] ++
        body.compile (off + 2) ++ [jmp off]

theorem length_compile : ∀ (c : Cmd) (off : ℕ), (c.compile off).length = c.len
  | skip, _ => rfl
  | basic _, _ => rfl
  | seq c1 c2, off => by
      simp [compile, len, length_compile c1, length_compile c2]
  | ifN _ _ c1 c2, off => by
      simp [compile, len, length_compile c1, length_compile c2]; omega
  | ifR _ _ c1 c2, off => by
      simp [compile, len, length_compile c1, length_compile c2]; omega
  | whileN _ _ b, off => by
      simp [compile, len, length_compile b]

end Cmd

def CodeAt (P : Program) (off : ℕ) (l : List Instr) : Prop :=
  ∀ k (hk : k < l.length), P[off + k]? = some (l[k]'hk)

theorem CodeAt.append_left {P : Program} {off : ℕ} {l1 l2 : List Instr}
    (h : CodeAt P off (l1 ++ l2)) : CodeAt P off l1 := by
  intro k hk
  have := h k (by simp; omega)
  rw [this]
  simp [List.getElem_append_left hk]

theorem CodeAt.append_right {P : Program} {off : ℕ} {l1 l2 : List Instr}
    (h : CodeAt P off (l1 ++ l2)) : CodeAt P (off + l1.length) l2 := by
  intro k hk
  have := h (l1.length + k) (by simp; omega)
  rw [← Nat.add_assoc] at this
  rw [this]
  simp [List.getElem_append_right]

theorem CodeAt.single {P : Program} {off : ℕ} {i : Instr} (h : CodeAt P off [i]) :
    P[off]? = some i := by
  have := h 0 (by simp)
  simpa using this

/-! ### Run lemmas -/

theorem run_none (P : Program) {n : ℕ} (inp : OracleInput n) (s : MachineState)
    (h : P[s.pc]? = none) : ∀ t, P.run inp t s = s := by
  intro t; cases t with
  | zero => rfl
  | succ t => simp [Program.run, h]

theorem run_halt (P : Program) {n : ℕ} (inp : OracleInput n) (s : MachineState)
    (h : P[s.pc]? = some .halt) : ∀ t, P.run inp t s = s := by
  intro t; cases t with
  | zero => rfl
  | succ t => simp [Program.run, h]

theorem run_halted (P : Program) {n : ℕ} (inp : OracleInput n) (s : MachineState)
    (h : P.IsHalted s) : ∀ t, P.run inp t s = s := by
  rcases h with h | h
  · exact run_none P inp s h
  · exact run_halt P inp s h

theorem run_step (P : Program) {n : ℕ} (inp : OracleInput n) (s : MachineState) (i : Instr)
    (h : P[s.pc]? = some i) (hi : i ≠ .halt) (t : ℕ) :
    P.run inp (t + 1) s = P.run inp t (i.exec inp s) := by
  cases i <;> first | exact absurd rfl hi | simp [Program.run, h]

theorem run_add (P : Program) {n : ℕ} (inp : OracleInput n) :
    ∀ (t1 t2 : ℕ) (s : MachineState), P.run inp (t1 + t2) s = P.run inp t2 (P.run inp t1 s) := by
  intro t1
  induction t1 with
  | zero => intro t2 s; simp [Program.run]
  | succ t1 ih =>
    intro t2 s
    rw [Nat.add_right_comm]
    rcases hs : P[s.pc]? with _ | i
    · rw [run_none P inp s hs, run_none P inp s hs, run_none P inp s hs]
    · by_cases hi : i = .halt
      · subst hi
        rw [run_halt P inp s hs, run_halt P inp s hs, run_halt P inp s hs]
      · rw [run_step P inp s i hs hi, run_step P inp s i hs hi, ih]

/-! ### Instruction effects -/

def IsBasic : Instr → Prop
  | .jumpIfNatLt _ _ _ => False
  | .jumpIfRealLt _ _ _ => False
  | .halt => False
  | _ => True

theorem exec_pc_basic {n : ℕ} (inp : OracleInput n) (s : MachineState) (i : Instr)
    (hi : IsBasic i) : (i.exec inp s).pc = s.pc + 1 := by
  cases i <;> simp_all [IsBasic, Instr.exec]

theorem IsBasic.ne_halt {i : Instr} (hi : IsBasic i) : i ≠ .halt := by
  intro h; subst h; exact hi

/-! ### Hoare triples -/

def HT (P : Program) {n : ℕ} (inp : OracleInput n) (c : Cmd) (Pre Post : Assn) (B : ℕ) :
    Prop :=
  ∀ off, CodeAt P off (c.compile off) → ∀ s : MachineState, s.pc = off → sat s Pre →
    ∃ t ≤ B, (P.run inp t s).pc = off + c.len ∧ sat (P.run inp t s) Post

variable {P : Program} {n : ℕ} {inp : OracleInput n}

theorem HT.conseq {c : Cmd} {Pre Post Pre' Post' : Assn} {B B' : ℕ}
    (h : HT P inp c Pre Post B) (hpre : ∀ N R O, Pre' N R O → Pre N R O)
    (hpost : ∀ N R O, Post N R O → Post' N R O) (hB : B ≤ B') :
    HT P inp c Pre' Post' B' := by
  intro off hcode s hpc hs
  obtain ⟨t, ht, hpc', hpost'⟩ := h off hcode s hpc (hpre _ _ _ hs)
  exact ⟨t, le_trans ht hB, hpc', hpost _ _ _ hpost'⟩

theorem HT.exists_pre {α : Type} {c : Cmd} {Pre : α → Assn} {Post : Assn} {B : ℕ}
    (h : ∀ x, HT P inp c (Pre x) Post B) :
    HT P inp c (fun N R O => ∃ x, Pre x N R O) Post B := by
  intro off hcode s hpc ⟨x, hx⟩
  exact h x off hcode s hpc hx

theorem HT_skip {Pre Post : Assn} (h : ∀ N R O, Pre N R O → Post N R O) :
    HT P inp .skip Pre Post 0 := by
  intro off _ s hpc hs
  exact ⟨0, le_rfl, by simp [Program.run, hpc, Cmd.len], h _ _ _ hs⟩

theorem HT_basic {i : Instr} (hi : IsBasic i) {Pre Post : Assn}
    (h : ∀ s, sat s Pre → sat (i.exec inp s) Post) :
    HT P inp (.basic i) Pre Post 1 := by
  intro off hcode s hpc hs
  have hP : P[s.pc]? = some i := by rw [hpc]; exact (hcode 0 (by simp [Cmd.compile]))
  refine ⟨1, le_rfl, ?_, ?_⟩
  · rw [run_step P inp s i hP hi.ne_halt 0]
    simp [Program.run, exec_pc_basic inp s i hi, hpc, Cmd.len]
  · rw [run_step P inp s i hP hi.ne_halt 0]
    exact h s hs

theorem HT_seq {c1 c2 : Cmd} {Pre Mid Post : Assn} {B1 B2 : ℕ}
    (h1 : HT P inp c1 Pre Mid B1) (h2 : HT P inp c2 Mid Post B2) :
    HT P inp (.seq c1 c2) Pre Post (B1 + B2) := by
  intro off hcode s hpc hs
  simp only [Cmd.compile] at hcode
  have hc1 := hcode.append_left
  have hc2 := hcode.append_right
  rw [Cmd.length_compile] at hc2
  obtain ⟨t1, ht1, hpc1, hs1⟩ := h1 off hc1 s hpc hs
  obtain ⟨t2, ht2, hpc2, hs2⟩ := h2 (off + c1.len) hc2 _ hpc1 hs1
  refine ⟨t1 + t2, by omega, ?_, ?_⟩
  · rw [run_add, hpc2]; simp [Cmd.len]; omega
  · rw [run_add]; exact hs2

/-- the effect of an unconditional jump -/
theorem run_jmp (s : MachineState) (t : ℕ) (hP : P[s.pc]? = some (jmp t)) (hwf : WF s.natReg)
    (k : ℕ) : P.run inp (k + 1) s = P.run inp k { s with pc := t } := by
  rw [run_step P inp s _ hP (by simp [jmp]) k]
  congr 1
  simp [jmp, Instr.exec, hwf.1, hwf.2]

theorem HT_ifN {a b : ℕ} {c1 c2 : Cmd} {Pre Post : Assn} {B1 B2 : ℕ}
    (h1 : HT P inp c1 (fun N R O => Pre N R O ∧ N a < N b) Post B1)
    (h2 : HT P inp c2 (fun N R O => Pre N R O ∧ ¬ N a < N b) Post B2)
    (hwf : ∀ N R O, Post N R O → WF N) :
    HT P inp (.ifN a b c1 c2) Pre Post (B1 + B2 + 2) := by
  intro off hcode s hpc hs
  simp only [Cmd.compile] at hcode
  have hA := hcode.append_left.append_left.append_left
  have hB := hcode.append_left.append_left.append_right
  have hJ := hcode.append_left.append_right
  have hC := hcode.append_right
  simp only [List.length_append, List.length_singleton, Cmd.length_compile] at hB hJ hC
  have hP0 : P[s.pc]? = some (Instr.jumpIfNatLt a b (off + c2.len + 2)) := by
    rw [hpc]; exact hA.single
  by_cases hab : s.natReg a < s.natReg b
  · -- then branch
    set s1 : MachineState := { s with pc := off + c2.len + 2 } with hs1
    have hrun : ∀ k, P.run inp (k + 1) s = P.run inp k s1 := by
      intro k
      rw [run_step P inp s _ hP0 (by simp) k]
      congr 1
      simp [Instr.exec, hab, hs1]
    obtain ⟨t, ht, hpc', hpost⟩ := h1 (off + c2.len + 2) (by
      have := hC; rwa [show off + (1 + c2.len + 1) = off + c2.len + 2 by omega] at this)
      s1 rfl ⟨hs, hab⟩
    refine ⟨t + 1, by omega, ?_, ?_⟩
    · rw [hrun, hpc']; simp [Cmd.len]; omega
    · rw [hrun]; exact hpost
  · set s1 : MachineState := { s with pc := off + 1 } with hs1
    have hrun : ∀ k, P.run inp (k + 1) s = P.run inp k s1 := by
      intro k
      rw [run_step P inp s _ hP0 (by simp) k]
      congr 1
      simp [Instr.exec, hab, hs1, hpc]
    obtain ⟨t, ht, hpc', hpost⟩ := h2 (off + 1) hB s1 rfl ⟨hs, hab⟩
    have hJ' : P[(P.run inp t s1).pc]? = some (jmp (off + c2.len + 2 + c1.len)) := by
      rw [hpc']; have := hJ.single; rwa [show off + (1 + c2.len) = off + 1 + c2.len by omega]
        at this
    have hwf' : WF (P.run inp t s1).natReg := hwf _ _ _ hpost
    refine ⟨t + 1 + 1, by omega, ?_, ?_⟩
    · rw [hrun, run_add P inp t 1, run_jmp _ _ hJ' hwf' 0]
      simp [Program.run, Cmd.len]; omega
    · rw [hrun, run_add P inp t 1, run_jmp _ _ hJ' hwf' 0]
      exact hpost

theorem HT_ifR {a b : ℕ} {c1 c2 : Cmd} {Pre Post : Assn} {B1 B2 : ℕ}
    (h1 : HT P inp c1 (fun N R O => Pre N R O ∧ R a < R b) Post B1)
    (h2 : HT P inp c2 (fun N R O => Pre N R O ∧ ¬ R a < R b) Post B2)
    (hwf : ∀ N R O, Post N R O → WF N) :
    HT P inp (.ifR a b c1 c2) Pre Post (B1 + B2 + 2) := by
  intro off hcode s hpc hs
  simp only [Cmd.compile] at hcode
  have hA := hcode.append_left.append_left.append_left
  have hB := hcode.append_left.append_left.append_right
  have hJ := hcode.append_left.append_right
  have hC := hcode.append_right
  simp only [List.length_append, List.length_singleton, Cmd.length_compile] at hB hJ hC
  have hP0 : P[s.pc]? = some (Instr.jumpIfRealLt a b (off + c2.len + 2)) := by
    rw [hpc]; exact hA.single
  by_cases hab : s.realReg a < s.realReg b
  · set s1 : MachineState := { s with pc := off + c2.len + 2 } with hs1
    have hrun : ∀ k, P.run inp (k + 1) s = P.run inp k s1 := by
      intro k
      rw [run_step P inp s _ hP0 (by simp) k]
      congr 1
      simp [Instr.exec, hab, hs1]
    obtain ⟨t, ht, hpc', hpost⟩ := h1 (off + c2.len + 2) (by
      have := hC; rwa [show off + (1 + c2.len + 1) = off + c2.len + 2 by omega] at this)
      s1 rfl ⟨hs, hab⟩
    refine ⟨t + 1, by omega, ?_, ?_⟩
    · rw [hrun, hpc']; simp [Cmd.len]; omega
    · rw [hrun]; exact hpost
  · set s1 : MachineState := { s with pc := off + 1 } with hs1
    have hrun : ∀ k, P.run inp (k + 1) s = P.run inp k s1 := by
      intro k
      rw [run_step P inp s _ hP0 (by simp) k]
      congr 1
      simp [Instr.exec, hab, hs1, hpc]
    obtain ⟨t, ht, hpc', hpost⟩ := h2 (off + 1) hB s1 rfl ⟨hs, hab⟩
    have hJ' : P[(P.run inp t s1).pc]? = some (jmp (off + c2.len + 2 + c1.len)) := by
      rw [hpc']; have := hJ.single; rwa [show off + (1 + c2.len) = off + 1 + c2.len by omega]
        at this
    have hwf' : WF (P.run inp t s1).natReg := hwf _ _ _ hpost
    refine ⟨t + 1 + 1, by omega, ?_, ?_⟩
    · rw [hrun, run_add P inp t 1, run_jmp _ _ hJ' hwf' 0]
      simp [Program.run, Cmd.len]; omega
    · rw [hrun, run_add P inp t 1, run_jmp _ _ hJ' hwf' 0]
      exact hpost

/-- While rule with a natural-number variant `m`. -/
theorem HT_while {a b : ℕ} {body : Cmd} (J : ℕ → Assn) {Bb : ℕ}
    (hbody : ∀ m, HT P inp body (fun N R O => J m N R O ∧ N a < N b)
      (fun N R O => ∃ m' < m, J m' N R O) Bb)
    (hwf : ∀ m N R O, J m N R O → WF N) :
    ∀ m, HT P inp (.whileN a b body) (J m)
      (fun N R O => ∃ m', J m' N R O ∧ ¬ N a < N b) (m * (Bb + 2) + 2) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro off hcode s hpc hs
  simp only [Cmd.compile] at hcode
  have hA := hcode.append_left.append_left
  have hB := hcode.append_left.append_right
  have hJ := hcode.append_right
  simp only [List.length_append, List.length_cons, List.length_nil, Cmd.length_compile] at hB hJ
  have hP0 : P[s.pc]? = some (Instr.jumpIfNatLt a b (off + 2)) := by
    rw [hpc]; have := hA 0 (by simp); simpa using this
  have hP1 : P[off + 1]? = some (jmp (off + body.len + 3)) := by
    have := hA 1 (by simp); simpa using this
  have hwfs := hwf m _ _ _ hs
  by_cases hab : s.natReg a < s.natReg b
  · set s1 : MachineState := { s with pc := off + 2 } with hs1
    have hrun : ∀ k, P.run inp (k + 1) s = P.run inp k s1 := by
      intro k
      rw [run_step P inp s _ hP0 (by simp) k]
      congr 1
      simp [Instr.exec, hab, hs1]
    obtain ⟨t, ht, hpc', hpost⟩ := hbody m (off + 2) (by
      have := hB; rwa [show off + (1 + 1) = off + 2 by omega] at this) s1 rfl ⟨hs, hab⟩
    obtain ⟨m', hm', hJm'⟩ := hpost
    set s2 := P.run inp t s1 with hs2
    have hJ' : P[s2.pc]? = some (jmp off) := by
      rw [hpc']; have := hJ.single
      rwa [show off + (1 + 1 + body.len) = off + 2 + body.len by omega] at this
    have hwf2 := hwf m' _ _ _ hJm'
    set s3 : MachineState := { s2 with pc := off } with hs3
    obtain ⟨t', ht', hpc3, hpost3⟩ := ih m' hm' off (by
      simp only [Cmd.compile]; exact hcode) s3 rfl hJm'
    refine ⟨t + 1 + 1 + t', ?_, ?_, ?_⟩
    · have : m' * (Bb + 2) + 2 + (Bb + 2) ≤ m * (Bb + 2) + 2 := by
        have : (m' + 1) * (Bb + 2) ≤ m * (Bb + 2) := Nat.mul_le_mul_right _ hm'
        nlinarith
      omega
    · rw [show t + 1 + 1 + t' = (t + (t' + 1)) + 1 by omega, hrun, run_add P inp t (t' + 1),
        run_jmp _ _ hJ' hwf2 t']
      exact hpc3
    · rw [show t + 1 + 1 + t' = (t + (t' + 1)) + 1 by omega, hrun, run_add P inp t (t' + 1),
        run_jmp _ _ hJ' hwf2 t']
      exact hpost3
  · set s1 : MachineState := { s with pc := off + 1 } with hs1
    have hrun : ∀ k, P.run inp (k + 1) s = P.run inp k s1 := by
      intro k
      rw [run_step P inp s _ hP0 (by simp) k]
      congr 1
      simp [Instr.exec, hab, hs1, hpc]
    have hwf1 : WF s1.natReg := hwfs
    refine ⟨1 + 1, by nlinarith, ?_, ?_⟩
    · rw [hrun, run_jmp s1 _ hP1 hwf1 0]; simp [Program.run, Cmd.len]; omega
    · rw [hrun, run_jmp s1 _ hP1 hwf1 0]
      exact ⟨m, hs, hab⟩

/-! ### Whole programs -/

def mkProgram (c : Cmd) : Program := c.compile 0 ++ [.halt]

theorem mkProgram_codeAt (c : Cmd) : CodeAt (mkProgram c) 0 (c.compile 0) := by
  intro k hk
  simp only [mkProgram, Nat.zero_add]
  rw [List.getElem?_append_left hk, List.getElem?_eq_getElem hk]

theorem mkProgram_halt (c : Cmd) : (mkProgram c)[c.len]? = some .halt := by
  simp [mkProgram, ← Cmd.length_compile c 0]

theorem mkProgram_after {c : Cmd} {Pre Post : Assn} {B : ℕ}
    (h : HT (mkProgram c) inp c Pre Post B) (hinit : sat MachineState.init Pre)
    (T : ℕ) (hT : B ≤ T) :
    (mkProgram c).IsHalted ((mkProgram c).after inp T) ∧
      sat ((mkProgram c).after inp T) Post := by
  obtain ⟨t, ht, hpc, hpost⟩ := h 0 (mkProgram_codeAt c) _ rfl hinit
  have hhalt : (mkProgram c).IsHalted ((mkProgram c).run inp t MachineState.init) := by
    right; rw [hpc]; simpa using mkProgram_halt c
  have : (mkProgram c).after inp T = (mkProgram c).run inp t MachineState.init := by
    unfold Program.after
    rw [show T = t + (T - t) by omega, run_add, run_halted _ _ _ hhalt]
  rw [this]
  exact ⟨hhalt, hpost⟩

end RAM
end DemandTypeContracts

namespace DemandTypeContracts
namespace RAM

variable {P : Program} {n : ℕ} {inp : OracleInput n}

/-- weakest precondition of a basic instruction -/
def wp {n : ℕ} (inp : OracleInput n) (i : Instr) (Q : Assn) : Assn :=
  fun N R O => sat (i.exec inp ⟨0, N, R, O⟩) Q

theorem exec_data {n : ℕ} (inp : OracleInput n) (i : Instr) (hi : IsBasic i)
    (s : MachineState) :
    (i.exec inp s).natReg = (i.exec inp ⟨0, s.natReg, s.realReg, s.output⟩).natReg ∧
    (i.exec inp s).realReg = (i.exec inp ⟨0, s.natReg, s.realReg, s.output⟩).realReg ∧
    (i.exec inp s).output = (i.exec inp ⟨0, s.natReg, s.realReg, s.output⟩).output := by
  cases i <;> simp_all [IsBasic, Instr.exec]

theorem HT_wp {i : Instr} (hi : IsBasic i) (Q : Assn) :
    HT P inp (.basic i) (wp inp i Q) Q 1 := by
  apply HT_basic hi
  intro s hs
  unfold sat wp at *
  obtain ⟨h1, h2, h3⟩ := exec_data inp i hi s
  rw [h1, h2, h3]
  exact hs

/-- straight-line code -/
def line : List Instr → Cmd
  | [] => .skip
  | i :: is => .seq (.basic i) (line is)

def wpL {n : ℕ} (inp : OracleInput n) : List Instr → Assn → Assn
  | [], Q => Q
  | i :: is, Q => wp inp i (wpL inp is Q)

theorem HT_line : ∀ (is : List Instr), (∀ i ∈ is, IsBasic i) → ∀ (Q : Assn),
    HT P inp (line is) (wpL inp is Q) Q is.length
  | [], _, Q => HT_skip (fun _ _ _ h => h)
  | i :: is, h, Q => by
      have h1 := HT_wp (P := P) (inp := inp) (h i (by simp)) (wpL inp is Q)
      have h2 := HT_line is (fun j hj => h j (by simp [hj])) Q
      have := HT_seq h1 h2
      simpa [line, wpL, Nat.add_comm] using this

theorem HT_line' (is : List Instr) (h : ∀ i ∈ is, IsBasic i) {Pre Q : Assn} {B : ℕ}
    (hpre : ∀ N R O, Pre N R O → wpL inp is Q N R O) (hB : is.length ≤ B) :
    HT P inp (line is) Pre Q B :=
  (HT_line is h Q).conseq hpre (fun _ _ _ h => h) hB

/-- `if N r ≠ 0 then c1 else c2` (using `N 1 = 0`). -/
def ifz (r : ℕ) (c1 c2 : Cmd) : Cmd := .ifN 1 r c1 c2

theorem HT_ifz {r : ℕ} {c1 c2 : Cmd} {Pre Post : Assn} {B1 B2 : ℕ}
    (hwfpre : ∀ N R O, Pre N R O → WF N)
    (h1 : HT P inp c1 (fun N R O => Pre N R O ∧ N r ≠ 0) Post B1)
    (h2 : HT P inp c2 (fun N R O => Pre N R O ∧ N r = 0) Post B2)
    (hwf : ∀ N R O, Post N R O → WF N) :
    HT P inp (ifz r c1 c2) Pre Post (B1 + B2 + 2) := by
  apply HT_ifN _ _ hwf
  · apply h1.conseq _ (fun _ _ _ h => h) le_rfl
    rintro N R O ⟨hp, hlt⟩
    refine ⟨hp, ?_⟩
    have := (hwfpre N R O hp).1
    omega
  · apply h2.conseq _ (fun _ _ _ h => h) le_rfl
    rintro N R O ⟨hp, hlt⟩
    refine ⟨hp, ?_⟩
    have := (hwfpre N R O hp).1
    omega

end RAM
end DemandTypeContracts


open scoped BigOperators

namespace DemandTypeContracts
namespace Bits

theorem mod_two_pow_succ' (x j : ℕ) :
    x % 2 ^ (j + 1) = x % 2 ^ j + (if x.testBit j then 2 ^ j else 0) := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ j) with h | h <;> simp [h]

theorem mod_two_pow_lt (x j : ℕ) : x % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.two_pow_pos j)

/-- range sums of distinct powers of two -/
def rsum (tb : ℕ → Bool) (m : ℕ) : ℕ := ∑ j ∈ Finset.range m, if tb j then 2 ^ j else 0

theorem rsum_lt (tb : ℕ → Bool) : ∀ m, rsum tb m < 2 ^ m
  | 0 => by simp [rsum]
  | m + 1 => by
      have := rsum_lt tb m
      simp only [rsum, Finset.sum_range_succ] at this ⊢
      split_ifs <;> rw [pow_succ] <;> omega

theorem rsum_testBit (tb : ℕ → Bool) : ∀ m i, (rsum tb m).testBit i = (decide (i < m) && tb i)
  | 0, i => by simp [rsum]
  | m + 1, i => by
      have ih := rsum_testBit tb m
      have hlt := rsum_lt tb m
      simp only [rsum, Finset.sum_range_succ] at ih hlt ⊢
      by_cases hm : tb m
      · rw [if_pos hm, Nat.add_comm, ]
        rcases lt_trichotomy i m with h | h | h
        · rw [Nat.testBit_two_pow_add_gt h, ih]
          simp [h, show i < m + 1 by omega]
        · subst h
          rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hlt]
          simp [hm]
        · have : (2 ^ m + ∑ x ∈ Finset.range m, if tb x = true then 2 ^ x else 0) < 2 ^ i := by
            have : 2 ^ (m + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) h
            rw [pow_succ] at this
            omega
          rw [Nat.testBit_lt_two_pow this]
          simp [show ¬ i < m + 1 by omega]
      · rw [if_neg hm, Nat.add_zero, ih]
        by_cases h : i = m
        · subst h; simp [hm]
        · by_cases hi : i < m
          · simp [hi, show i < m + 1 by omega]
          · simp [hi, show ¬ i < m + 1 by omega]

theorem bundleOfMask_rsum (n : ℕ) (tb : ℕ → Bool) :
    bundleOfMask n (rsum tb n) = Finset.univ.filter (fun i : Fin n => tb i.val) := by
  ext i
  simp [bundleOfMask, rsum_testBit]

theorem testBit_of_bundleOfMask {n m : ℕ} (i : Fin n) :
    i ∈ bundleOfMask n m ↔ m.testBit i.val = true := by
  simp [bundleOfMask]

/-- `rsum` on an interval -/
def isum (tb : ℕ → Bool) (lo hi : ℕ) : ℕ := ∑ j ∈ Finset.Ico lo hi, if tb j then 2 ^ j else 0

theorem isum_zero (tb : ℕ → Bool) (hi : ℕ) : isum tb 0 hi = rsum tb hi := by
  unfold isum rsum; rw [Finset.range_eq_Ico]

theorem isum_self (tb : ℕ → Bool) (hi : ℕ) : isum tb hi hi = 0 := by simp [isum]

theorem isum_step (tb : ℕ → Bool) {lo hi : ℕ} (h : lo < hi) :
    isum tb lo hi = (if tb lo then 2 ^ lo else 0) + isum tb (lo + 1) hi := by
  simp only [isum]
  rw [Finset.sum_eq_sum_Ico_succ_bot h]

/-- sums of masks over `Fin n` -/
theorem sumFin_eq_rsum {n : ℕ} (p : Fin n → Prop) [DecidablePred p] :
    (∑ i : Fin n, if p i then 2 ^ i.val else 0) =
      rsum (fun j => if h : j < n then decide (p ⟨j, h⟩) else false) n := by
  rw [rsum, ← Fin.sum_univ_eq_sum_range (fun j => if (if h : j < n then decide (p ⟨j, h⟩)
    else false) then 2 ^ j else 0) n]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp [i.isLt]

theorem posMask_eq {n : ℕ} (v : SignedVector n) :
    posMask v = rsum (fun j => if h : j < n then decide (v ⟨j, h⟩ = 1) else false) n := by
  unfold posMask; exact sumFin_eq_rsum (fun i => v i = 1)

theorem negMask_eq {n : ℕ} (v : SignedVector n) :
    negMask v = rsum (fun j => if h : j < n then decide (v ⟨j, h⟩ = -1) else false) n := by
  unfold negMask; exact sumFin_eq_rsum (fun i => v i = -1)

theorem posMask_lt {n : ℕ} (v : SignedVector n) : posMask v < 2 ^ n := by
  rw [posMask_eq]; exact rsum_lt _ _

theorem negMask_lt {n : ℕ} (v : SignedVector n) : negMask v < 2 ^ n := by
  rw [negMask_eq]; exact rsum_lt _ _

theorem posMask_testBit {n : ℕ} (v : SignedVector n) (i : Fin n) :
    (posMask v).testBit i.val = decide (v i = 1) := by
  rw [posMask_eq, rsum_testBit]; simp [i.isLt]

theorem negMask_testBit {n : ℕ} (v : SignedVector n) (i : Fin n) :
    (negMask v).testBit i.val = decide (v i = -1) := by
  rw [negMask_eq, rsum_testBit]; simp [i.isLt]

/-- reading the encoded cover -/
theorem flatMap_getD {n : ℕ} (L : List (SignedVector n)) :
    ∀ i, i < L.length →
      (L.flatMap fun v => [posMask v, negMask v]).getD (2 * i) 0 = posMask (L[i]!) ∧
      (L.flatMap fun v => [posMask v, negMask v]).getD (2 * i + 1) 0 = negMask (L[i]!) := by
  induction L with
  | nil => intro i h; simp at h
  | cons v L ih =>
    intro i hi
    rcases i with _ | i
    · simp
    · have := ih i (by simp at hi; omega)
      simp only [List.flatMap_cons]
      rw [show 2 * (i + 1) = 2 * i + 2 by ring, show 2 * i + 2 + 1 = 2 * i + 1 + 2 by ring]
      simp only [List.getD_eq_getElem?_getD] at this ⊢
      rw [show [posMask v, negMask v] ++ (L.flatMap fun v => [posMask v, negMask v]) =
        posMask v :: negMask v :: (L.flatMap fun v => [posMask v, negMask v]) by rfl]
      simpa using this

theorem encodeCover_getD_len {n : ℕ} (L : List (SignedVector n)) :
    (encodeCover L).getD 0 0 = L.length := by simp [encodeCover]

theorem encodeCover_getD_pos {n : ℕ} (L : List (SignedVector n)) (i : ℕ) (hi : i < L.length) :
    (encodeCover L).getD (1 + 2 * i) 0 = posMask (L[i]!) := by
  have := (flatMap_getD L i hi).1
  simp only [encodeCover, List.getD_eq_getElem?_getD] at this ⊢
  rw [show 1 + 2 * i = 2 * i + 1 by ring, List.getElem?_cons_succ]
  exact this

theorem encodeCover_getD_neg {n : ℕ} (L : List (SignedVector n)) (i : ℕ) (hi : i < L.length) :
    (encodeCover L).getD (1 + 2 * i + 1) 0 = negMask (L[i]!) := by
  have := (flatMap_getD L i hi).2
  simp only [encodeCover, List.getD_eq_getElem?_getD] at this ⊢
  rw [List.getElem?_cons_succ, show 1 + 2 * i = 2 * i + 1 by ring]
  exact this

end Bits
end DemandTypeContracts


open scoped BigOperators

namespace DemandTypeContracts
namespace Alg
open RAM Bits

variable {P : Program} {n : ℕ} {inp : OracleInput n}

/-! ### Frame (stability) predicates -/

def Stable (Q : Assn) (W : List ℕ) : Prop :=
  ∀ N R O d x, d ∈ W → Q N R O → Q (Function.update N d x) R O

def StableR (Q : Assn) (W : List ℕ) : Prop :=
  ∀ N R O d x, d ∈ W → Q N R O → Q N (Function.update R d x) O

theorem Stable.and {Q1 Q2 : Assn} {W : List ℕ} (h1 : Stable Q1 W) (h2 : Stable Q2 W) :
    Stable (fun N R O => Q1 N R O ∧ Q2 N R O) W :=
  fun N R O d x hd h => ⟨h1 N R O d x hd h.1, h2 N R O d x hd h.2⟩

theorem StableR.and {Q1 Q2 : Assn} {W : List ℕ} (h1 : StableR Q1 W) (h2 : StableR Q2 W) :
    StableR (fun N R O => Q1 N R O ∧ Q2 N R O) W :=
  fun N R O d x hd h => ⟨h1 N R O d x hd h.1, h2 N R O d x hd h.2⟩

theorem Stable.reg {W : List ℕ} (r : ℕ) (hr : r ∉ W) (p : ℕ → Prop) :
    Stable (fun N _ _ => p (N r)) W := by
  intro N R O d x hd h
  have : r ≠ d := fun e => hr (e ▸ hd)
  simpa [Function.update_of_ne this] using h

theorem Stable.real {W : List ℕ} (p : (ℕ → ℝ) → List (ℕ × ℕ) → Prop) :
    Stable (fun _ R O => p R O) W := fun _ _ _ _ _ _ h => h

theorem StableR.reg {W : List ℕ} (r : ℕ) (hr : r ∉ W) (p : ℝ → Prop) :
    StableR (fun _ R _ => p (R r)) W := by
  intro N R O d x hd h
  have : r ≠ d := fun e => hr (e ▸ hd)
  simpa [Function.update_of_ne this] using h

theorem StableR.nat {W : List ℕ} (p : (ℕ → ℕ) → List (ℕ × ℕ) → Prop) :
    StableR (fun N _ O => p N O) W := fun _ _ _ _ _ _ h => h

theorem Stable.mono {Q : Assn} {W W' : List ℕ} (h : Stable Q W) (hW : ∀ d ∈ W', d ∈ W) :
    Stable Q W' := fun N R O d x hd hq => h N R O d x (hW d hd) hq

theorem StableR.mono {Q : Assn} {W W' : List ℕ} (h : StableR Q W) (hW : ∀ d ∈ W', d ∈ W) :
    StableR Q W' := fun N R O d x hd hq => h N R O d x (hW d hd) hq

theorem HT_false {c : Cmd} {Pre Post : Assn} {B : ℕ} (h : ∀ N R O, Pre N R O → False) :
    HT P inp c Pre Post B := by
  intro off _ s _ hs
  exact (h _ _ _ hs).elim

def b2n (b : Bool) : ℕ := if b then 1 else 0

@[simp] theorem b2n_true : b2n true = 1 := rfl
@[simp] theorem b2n_false : b2n false = 0 := rfl

theorem b2n_eq_zero {b : Bool} : b2n b = 0 ↔ b = false := by cases b <;> simp

/-! ### The power-of-two loop -/

def pwLoop : Cmd := .whileN 16 14 (line [.natAdd 15 15 15, .natAdd 16 16 2])

theorem HT_pwLoop {Q : Assn} (hQ : Stable Q [15, 16]) (hwf : ∀ N R O, Q N R O → WF N)
    (j : ℕ) :
    HT P inp pwLoop (fun N R O => Q N R O ∧ N 14 = j ∧ N 15 = 1 ∧ N 16 = 0)
      (fun N R O => Q N R O ∧ N 15 = 2 ^ j) (j * 4 + 2) := by
  have hb : ∀ m, HT P inp (line [.natAdd 15 15 15, .natAdd 16 16 2])
      (fun N R O => (Q N R O ∧ N 14 = j ∧ N 16 + m = j ∧ N 15 = 2 ^ N 16) ∧ N 16 < N 14)
      (fun N R O => ∃ m' < m, Q N R O ∧ N 14 = j ∧ N 16 + m' = j ∧ N 15 = 2 ^ N 16) 2 := by
    intro m
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨⟨hq, h14, h16, h15⟩, hlt⟩
    simp only [wpL, wp, sat, Instr.exec]
    refine ⟨m - 1, by omega, ?_, ?_, ?_, ?_⟩
    · exact hQ _ _ _ 16 _ (by simp) (hQ _ _ _ 15 _ (by simp) hq)
    · simp [h14]
    · simp; have := (hwf _ _ _ hq).2; omega
    · simp [h15, (hwf _ _ _ hq).2, pow_succ]; ring
  have := HT_while (P := P) (inp := inp) (a := 16) (b := 14)
    (body := line [.natAdd 15 15 15, .natAdd 16 16 2]) (Bb := 2)
    (fun m N R O => Q N R O ∧ N 14 = j ∧ N 16 + m = j ∧ N 15 = 2 ^ N 16) hb
    (fun m N R O h => hwf _ _ _ h.1) j
  apply this.conseq
  · rintro N R O ⟨hq, h14, h15, h16⟩
    exact ⟨hq, h14, by omega, by rw [h15, h16]; rfl⟩
  · rintro N R O ⟨m, ⟨hq, h14, h16, h15⟩, hlt⟩
    refine ⟨hq, ?_⟩
    rw [h15]; congr 1; omega
  · omega

/-! ### Extracting one bit -/

def bitCmd (r b : ℕ) : Cmd := .ifN r 15 .skip (line [.natConst b 1, .natSub r r 15])

theorem HT_bit (r b : ℕ) (hrb : r ≠ b) (hr15 : r ≠ 15) (hb15 : b ≠ 15) {Q : Assn}
    (hQ : Stable Q [r, b]) (hwf : ∀ N R O, Q N R O → WF N) (x j : ℕ) :
    HT P inp (bitCmd r b) (fun N R O => Q N R O ∧ N r = x % 2 ^ (j + 1) ∧ N 15 = 2 ^ j ∧ N b = 0)
      (fun N R O => Q N R O ∧ N r = x % 2 ^ j ∧ N b = b2n (x.testBit j)) 4 := by
  have hsplit := mod_two_pow_succ' x j
  have hlt := mod_two_pow_lt x j
  apply (HT_ifN (B1 := 0) (B2 := 2) (Pre := fun N R O => Q N R O ∧ N r = x % 2 ^ (j + 1) ∧ N 15 = 2 ^ j ∧ N b = 0)
    (Post := fun N R O => Q N R O ∧ N r = x % 2 ^ j ∧ N b = b2n (x.testBit j)) ?_ ?_
    (fun N R O h => hwf _ _ _ h.1)).conseq (fun _ _ _ h => h) (fun _ _ _ h => h) (by norm_num)
  · apply HT_skip
    rintro N R O ⟨⟨hq, hr, h15, hb⟩, hc⟩
    by_cases ht : x.testBit j
    · rw [hr, h15, hsplit, if_pos ht] at hc; omega
    · refine ⟨hq, ?_, ?_⟩
      · rw [hr, hsplit, if_neg ht]; simp
      · rw [hb]; simp [ht]
  · apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨⟨hq, hr, h15, hb⟩, hc⟩
    simp only [wpL, wp, sat, Instr.exec]
    have ht : x.testBit j = true := by
      by_contra ht
      rw [hr, h15, hsplit, if_neg ht] at hc; omega
    refine ⟨hQ _ _ _ r _ (by simp) (hQ _ _ _ b _ (by simp) hq), ?_, ?_⟩
    · simp [Function.update_of_ne (Ne.symm hb15), Function.update_of_ne hrb, hr, h15, hsplit, ht]
    · simp [Function.update_of_ne (Ne.symm hrb), ht]

/-! ### Combining the three bits -/

/-- `N 18 += N 15` when `N a < N b`. -/
def condAdd (a b : ℕ) : Cmd := .ifN a b (line [.natAdd 18 18 15]) .skip

theorem HT_condAdd (a b : ℕ) (ha : a ≠ 18) (hb : b ≠ 18) {Q : Assn} (hQ : Stable Q [18])
    (hwf : ∀ N R O, Q N R O → WF N) (va vb w x : ℕ) :
    HT P inp (condAdd a b) (fun N R O => Q N R O ∧ N a = va ∧ N b = vb ∧ N 15 = w ∧ N 18 = x)
      (fun N R O => Q N R O ∧ N 18 = x + (if va < vb then w else 0)) 3 := by
  apply (HT_ifN (B1 := 1) (B2 := 0)
    (Pre := fun N R O => Q N R O ∧ N a = va ∧ N b = vb ∧ N 15 = w ∧ N 18 = x)
    (Post := fun N R O => Q N R O ∧ N 18 = x + (if va < vb then w else 0)) ?_ ?_
    (fun N R O h => hwf _ _ _ h.1)).conseq (fun _ _ _ h => h) (fun _ _ _ h => h) (by norm_num)
  · apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨⟨hq, ha', hb', h15, h18⟩, hc⟩
    simp only [wpL, wp, sat, Instr.exec]
    refine ⟨hQ _ _ _ 18 _ (by simp) hq, ?_⟩
    rw [ha', hb'] at hc
    simp [h15, h18, hc]
  · apply HT_skip
    rintro N R O ⟨⟨hq, ha', hb', h15, h18⟩, hc⟩
    rw [ha', hb'] at hc
    exact ⟨hq, by simp [h18, hc]⟩

def logicCmd : Cmd :=
  .seq (line [.natAdd 23 19 20]) (.seq (condAdd 2 23)
    (.seq (line [.natSub 25 21 19]) (.seq (condAdd 1 25) (line [.natSub 23 23 21]))))

def badb (bs bp bn : Bool) : Bool := (bp && bs) || (bn && !bs)
def tbn (bs bp bn : Bool) : ℕ := b2n bs + b2n bp - b2n bn

theorem badb_add (bs bp bn : Bool) (w : ℕ) :
    (if 1 < b2n bs + b2n bp then w else 0) + (if 0 < b2n bn - b2n bs then w else 0) =
      if badb bs bp bn then w else 0 := by
  cases bs <;> cases bp <;> cases bn <;> simp [badb]

theorem HT_logic {Q : Assn} (hQ : Stable Q [18, 23, 25]) (hwf : ∀ N R O, Q N R O → WF N)
    (bs bp bn : Bool) (w x : ℕ) :
    HT P inp logicCmd (fun N R O => Q N R O ∧ N 19 = b2n bs ∧ N 20 = b2n bp ∧ N 21 = b2n bn ∧
        N 15 = w ∧ N 18 = x)
      (fun N R O => Q N R O ∧ N 18 = x + (if badb bs bp bn then w else 0) ∧
        N 23 = tbn bs bp bn) 9 := by
  set Q1 : Assn := fun N R O => Q N R O ∧ N 19 = b2n bs ∧ N 20 = b2n bp ∧ N 21 = b2n bn ∧
    N 15 = w with hQ1
  have hQ1s : ∀ d, d ∈ [18, 23, 25] → Stable Q1 [d] := by
    intro d hd
    have hd' : d = 18 ∨ d = 23 ∨ d = 25 := by simpa using hd
    have hr : ∀ r, r ≠ 18 → r ≠ 23 → r ≠ 25 → r ∉ [d] := by
      intro r h1 h2 h3; simp only [List.mem_singleton]; omega
    refine Stable.and (hQ.mono (by simpa using hd)) ?_
    refine Stable.and (Stable.reg 19 (hr 19 (by norm_num) (by norm_num) (by norm_num)) (fun v => v = b2n bs)) ?_
    refine Stable.and (Stable.reg 20 (hr 20 (by norm_num) (by norm_num) (by norm_num)) (fun v => v = b2n bp)) ?_
    refine Stable.and (Stable.reg 21 (hr 21 (by norm_num) (by norm_num) (by norm_num)) (fun v => v = b2n bn)) ?_
    exact Stable.reg 15 (hr 15 (by norm_num) (by norm_num) (by norm_num)) (fun v => v = w)
  have hQ1wf : ∀ N R O, Q1 N R O → WF N := fun N R O h => hwf _ _ _ h.1
  -- step 1
  have h1 : HT P inp (line [.natAdd 23 19 20]) (fun N R O => Q1 N R O ∧ N 18 = x)
      (fun N R O => (Q1 N R O ∧ N 23 = b2n bs + b2n bp) ∧ N 2 = 1 ∧ N 23 = b2n bs + b2n bp ∧
        N 15 = w ∧ N 18 = x) 1 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨hq, h18⟩
    simp only [wpL, wp, sat, Instr.exec]
    have hq' := hQ1s 23 (by simp) _ _ _ 23 (N 19 + N 20) (by simp) hq
    have hw := hwf _ _ _ hq.1
    obtain ⟨_, h19, h20, _, h15⟩ := hq
    exact ⟨⟨hq', by simp [h19, h20]⟩, by simp [hw.2], by simp [h19, h20],
      by simp [h15], by simp [h18]⟩
  have h2 := HT_condAdd (P := P) (inp := inp) 2 23 (by norm_num) (by norm_num)
    (Q := fun N R O => Q1 N R O ∧ N 23 = b2n bs + b2n bp)
    (Stable.and (hQ1s 18 (by simp)) (Stable.reg 23 (by decide) (fun v => v = b2n bs + b2n bp)))
    (fun N R O h => hQ1wf _ _ _ h.1) 1 (b2n bs + b2n bp) w x
  have h3 : HT P inp (line [.natSub 25 21 19])
      (fun N R O => (Q1 N R O ∧ N 23 = b2n bs + b2n bp) ∧
        N 18 = x + (if 1 < b2n bs + b2n bp then w else 0))
      (fun N R O => (Q1 N R O ∧ N 23 = b2n bs + b2n bp) ∧ N 1 = 0 ∧ N 25 = b2n bn - b2n bs ∧
        N 15 = w ∧ N 18 = x + (if 1 < b2n bs + b2n bp then w else 0)) 1 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨⟨hq, h23⟩, h18⟩
    simp only [wpL, wp, sat, Instr.exec]
    have hq' := hQ1s 25 (by simp) _ _ _ 25 (N 21 - N 19) (by simp) hq
    have hw := hwf _ _ _ hq.1
    obtain ⟨_, h19, h20, h21, h15⟩ := hq
    exact ⟨⟨hq', by simp [h23]⟩, by simp [hw.1], by simp [h19, h21],
      by simp [h15], by simp [h18]⟩
  have h4 := HT_condAdd (P := P) (inp := inp) 1 25 (by norm_num) (by norm_num)
    (Q := fun N R O => Q1 N R O ∧ N 23 = b2n bs + b2n bp)
    (Stable.and (hQ1s 18 (by simp)) (Stable.reg 23 (by decide) (fun v => v = b2n bs + b2n bp)))
    (fun N R O h => hQ1wf _ _ _ h.1) 0 (b2n bn - b2n bs) w
    (x + (if 1 < b2n bs + b2n bp then w else 0))
  have h5 : HT P inp (line [.natSub 23 23 21])
      (fun N R O => (Q1 N R O ∧ N 23 = b2n bs + b2n bp) ∧
        N 18 = x + (if 1 < b2n bs + b2n bp then w else 0) + (if 0 < b2n bn - b2n bs then w else 0))
      (fun N R O => Q N R O ∧ N 18 = x + (if badb bs bp bn then w else 0) ∧
        N 23 = tbn bs bp bn) 1 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨⟨hq, h23⟩, h18⟩
    simp only [wpL, wp, sat, Instr.exec]
    have hq' := hQ1s 23 (by simp) _ _ _ 23 (N 23 - N 21) (by simp) hq
    obtain ⟨_, h19, h20, h21, h15⟩ := hq
    refine ⟨hq'.1, ?_, ?_⟩
    · simp only [Function.update_of_ne (show (18:ℕ) ≠ 23 by norm_num), h18, add_assoc, badb_add]
    · simp [h23, h21, tbn]
  have := HT_seq h1 (HT_seq h2 (HT_seq h3 (HT_seq h4 h5)))
  exact this.conseq (fun N R O h => ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩, h.2.2.2.2.2⟩)
    (fun _ _ _ h => h) (by norm_num)

/-! ### Accumulating the target mask and its cost -/

def pr (ps : List ℝ) (Mv : ℝ) (k j : ℕ) : ℝ := if j < k then ps.getD j 0 else Mv

def addCmd : Cmd :=
  ifz 23 (.seq (line [.natAdd 17 17 15])
    (.seq (.ifN 14 22 (.basic (.readReal 3 14)) (.basic (.realAdd 3 0 6)))
      (line [.realAdd 2 2 3]))) .skip

theorem HT_addCmd {Q : Assn} (hQ : Stable Q [17]) (hQR : StableR Q [2, 3])
    (hwf : ∀ N R O, Q N R O → WF N) (t w y j k : ℕ) (c Mv : ℝ) :
    HT P inp addCmd (fun N R O => Q N R O ∧ N 23 = t ∧ N 17 = y ∧ R 2 = c ∧ N 15 = w ∧
        N 14 = j ∧ N 22 = k ∧ R 0 = Mv ∧ R 6 = 0)
      (fun N R O => Q N R O ∧ N 17 = y + (if t ≠ 0 then w else 0) ∧
        R 2 = c + (if t ≠ 0 then pr inp.reals Mv k j else 0)) 8 := by
  set Pre : Assn := fun N R O => Q N R O ∧ N 23 = t ∧ N 17 = y ∧ R 2 = c ∧ N 15 = w ∧
        N 14 = j ∧ N 22 = k ∧ R 0 = Mv ∧ R 6 = 0
  have hpost : ∀ N R O, (Q N R O ∧ N 17 = y + (if t ≠ 0 then w else 0) ∧
        R 2 = c + (if t ≠ 0 then pr inp.reals Mv k j else 0)) → WF N :=
    fun N R O h => hwf _ _ _ h.1
  have hA : HT P inp (line [.natAdd 17 17 15]) (fun N R O => Pre N R O ∧ N 23 ≠ 0)
      (fun N R O => (Q N R O ∧ N 17 = y + w ∧ R 2 = c) ∧ N 14 = j ∧ N 22 = k ∧ t ≠ 0 ∧
        R 0 = Mv ∧ R 6 = 0) 1 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨⟨hq, h23, h17, h2, h15, h14, h22, h0, h6⟩, hne⟩
    simp only [wpL, wp, sat, Instr.exec]
    exact ⟨⟨hQ _ _ _ 17 _ (by simp) hq, by simp [h17, h15], h2⟩, by simp [h14],
      by simp [h22], by omega, h0, h6⟩
  have hB : HT P inp (.ifN 14 22 (.basic (.readReal 3 14)) (.basic (.realAdd 3 0 6)))
      (fun N R O => (Q N R O ∧ N 17 = y + w ∧ R 2 = c) ∧ N 14 = j ∧ N 22 = k ∧ t ≠ 0 ∧
        R 0 = Mv ∧ R 6 = 0)
      (fun N R O => (Q N R O ∧ N 17 = y + w ∧ R 2 = c) ∧ t ≠ 0 ∧ R 3 = pr inp.reals Mv k j)
      4 := by
    apply HT_ifN (B1 := 1) (B2 := 1) _ _ (fun N R O h => hwf _ _ _ h.1.1)
    · apply HT_basic (by simp [IsBasic])
      rintro ⟨pc, N, R, O⟩ ⟨⟨⟨hq, h17, h2⟩, h14, h22, ht, h0, h6⟩, hlt⟩
      simp only [sat, Instr.exec] at *
      refine ⟨⟨hQR _ _ _ 3 _ (by simp) hq, h17, by simp [h2]⟩, ht, ?_⟩
      rw [h14, h22] at hlt
      simp [pr, hlt, h14]
    · apply HT_basic (by simp [IsBasic])
      rintro ⟨pc, N, R, O⟩ ⟨⟨⟨hq, h17, h2⟩, h14, h22, ht, h0, h6⟩, hlt⟩
      simp only [sat, Instr.exec] at *
      refine ⟨⟨hQR _ _ _ 3 _ (by simp) hq, h17, by simp [h2]⟩, ht, ?_⟩
      rw [h14, h22] at hlt
      simp [pr, hlt, h0, h6]
  have hC : HT P inp (line [.realAdd 2 2 3])
      (fun N R O => (Q N R O ∧ N 17 = y + w ∧ R 2 = c) ∧ t ≠ 0 ∧ R 3 = pr inp.reals Mv k j)
      (fun N R O => Q N R O ∧ N 17 = y + (if t ≠ 0 then w else 0) ∧
        R 2 = c + (if t ≠ 0 then pr inp.reals Mv k j else 0)) 1 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨⟨hq, h17, h2⟩, ht, h3⟩
    simp only [wpL, wp, sat, Instr.exec]
    exact ⟨hQR _ _ _ 2 _ (by simp) hq, by simp [ht, h17], by simp [ht, h2, h3]⟩
  have h1 : HT P inp (.seq (line [.natAdd 17 17 15])
      (.seq (.ifN 14 22 (.basic (.readReal 3 14)) (.basic (.realAdd 3 0 6)))
      (line [.realAdd 2 2 3]))) (fun N R O => Pre N R O ∧ N 23 ≠ 0)
      (fun N R O => Q N R O ∧ N 17 = y + (if t ≠ 0 then w else 0) ∧
        R 2 = c + (if t ≠ 0 then pr inp.reals Mv k j else 0)) 6 :=
    HT_seq hA (HT_seq hB hC)
  have h2 : HT P inp .skip (fun N R O => Pre N R O ∧ N 23 = 0)
      (fun N R O => Q N R O ∧ N 17 = y + (if t ≠ 0 then w else 0) ∧
        R 2 = c + (if t ≠ 0 then pr inp.reals Mv k j else 0)) 0 := by
    apply HT_skip
    rintro N R O ⟨⟨hq, h23, h17, h2, _⟩, h0⟩
    have : t = 0 := by omega
    simp [this, h17, h2, hq]
  exact HT_ifz (fun N R O h => hwf _ _ _ h.1) h1 h2 hpost

/-! ### The evaluation loop -/

def tf (s pm nm : ℕ) (j : ℕ) : Bool := decide (tbn (s.testBit j) (pm.testBit j) (nm.testBit j) ≠ 0)
def bd (s pm nm : ℕ) (j : ℕ) : Bool := badb (s.testBit j) (pm.testBit j) (nm.testBit j)

def csum (tb : ℕ → Bool) (c : ℕ → ℝ) (lo hi : ℕ) : ℝ :=
  ∑ j ∈ Finset.Ico lo hi, if tb j then c j else 0

theorem csum_step (tb : ℕ → Bool) (c : ℕ → ℝ) {lo hi : ℕ} (h : lo < hi) :
    csum tb c lo hi = (if tb lo then c lo else 0) + csum tb c (lo + 1) hi := by
  simp only [csum]
  rw [Finset.sum_eq_sum_Ico_succ_bot h]

theorem stable_conj {QF : Assn} {W W' : List ℕ} (hQF : Stable QF W) (hW : ∀ d ∈ W', d ∈ W)
    {F : Assn} (hF : ∀ N R O d x, d ∈ W' → F N R O → F (Function.update N d x) R O) :
    Stable (fun N R O => QF N R O ∧ F N R O) W' :=
  fun N R O d x hd h => ⟨hQF N R O d x (hW d hd) h.1, hF N R O d x hd h.2⟩

theorem stableR_conj {QF : Assn} {W W' : List ℕ} (hQF : StableR QF W) (hW : ∀ d ∈ W', d ∈ W)
    {F : Assn} (hF : ∀ N R O d x, d ∈ W' → F N R O → F N (Function.update R d x) O) :
    StableR (fun N R O => QF N R O ∧ F N R O) W' :=
  fun N R O d x hd h => ⟨hQF N R O d x (hW d hd) h.1, hF N R O d x hd h.2⟩

def WE : List ℕ := [11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 25]
def WER : List ℕ := [2, 3, 4, 5]

def evalBody : Cmd :=
  .seq (line [.natSub 14 14 2, .natConst 15 1, .natConst 16 0]) (.seq pwLoop
    (.seq (line [.natConst 19 0, .natConst 20 0, .natConst 21 0]) (.seq (bitCmd 11 19)
      (.seq (bitCmd 12 20) (.seq (bitCmd 13 21) (.seq logicCmd addCmd))))))

/-- the frame of the evaluation: caller facts plus the inputs of the subroutine -/
def EFrame (Q : Assn) (s pm nm nn k : ℕ) (Mv : ℝ) : Assn := fun N R O =>
  Q N R O ∧ N 0 = s ∧ N 8 = pm ∧ N 9 = nm ∧ N 3 = nn ∧ N 22 = k ∧ R 0 = Mv ∧ R 6 = 0

theorem EFrame_stable {Q : Assn} (hQ : Stable Q WE) (s pm nm nn k : ℕ) (Mv : ℝ) :
    Stable (EFrame Q s pm nm nn k Mv) WE := by
  intro N R O d x hd h
  obtain ⟨hq, h0, h8, h9, h3, h22, hr⟩ := h
  have hd' : d ∈ WE := hd
  simp only [WE, List.mem_cons, List.not_mem_nil, or_false] at hd
  refine ⟨hQ _ _ _ _ _ hd' hq, ?_⟩
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [h0, h8, h9, h3, h22, hr]

theorem EFrame_stableR {Q : Assn} (hQ : StableR Q WER) (s pm nm nn k : ℕ) (Mv : ℝ) :
    StableR (EFrame Q s pm nm nn k Mv) WER := by
  intro N R O d x hd h
  obtain ⟨hq, h0, h8, h9, h3, h22, hr0, hr6⟩ := h
  have hd' : d ∈ WER := hd
  simp only [WER, List.mem_cons, List.not_mem_nil, or_false] at hd
  refine ⟨hQ _ _ _ _ _ hd' hq, ?_⟩
  rcases hd with rfl | rfl | rfl | rfl <;> simp [h0, h8, h9, h3, h22, hr0, hr6]

def EInv (Q : Assn) (s pm nm nn k : ℕ) (Mv : ℝ) (c : ℕ → ℝ) (jj : ℕ) : Assn := fun N R O =>
  EFrame Q s pm nm nn k Mv N R O ∧ N 14 = jj ∧ jj ≤ nn ∧ N 11 = s % 2 ^ jj ∧
    N 12 = pm % 2 ^ jj ∧ N 13 = nm % 2 ^ jj ∧ N 17 = isum (tf s pm nm) jj nn ∧
    N 18 = isum (bd s pm nm) jj nn ∧ R 2 = csum (tf s pm nm) c jj nn

theorem HT_evalBody {Q : Assn} (hQ : Stable Q WE) (hQR : StableR Q WER)
    (hwf : ∀ N R O, Q N R O → WF N) (s pm nm nn k : ℕ) (Mv : ℝ) (j : ℕ) (hjn : j + 1 ≤ nn) :
    HT P inp evalBody
      (fun N R O => EInv Q s pm nm nn k Mv (pr inp.reals Mv k) (j + 1) N R O)
      (fun N R O => EInv Q s pm nm nn k Mv (pr inp.reals Mv k) j N R O) (4 * nn + 41) := by
  set QF := EFrame Q s pm nm nn k Mv with hQFdef
  have hQF : Stable QF WE := EFrame_stable hQ s pm nm nn k Mv
  have hQFR : StableR QF WER := EFrame_stableR hQR s pm nm nn k Mv
  have hQFwf : ∀ N R O, QF N R O → WF N := fun N R O h => hwf _ _ _ h.1
  set c := pr inp.reals Mv k
  set X := isum (tf s pm nm) (j + 1) nn with hX
  set Y := isum (bd s pm nm) (j + 1) nn with hY
  set C := csum (tf s pm nm) c (j + 1) nn with hC
  -- step 0
  set QA : Assn := fun N R O => QF N R O ∧ (N 14 = j ∧ j + 1 ≤ nn ∧ N 11 = s % 2 ^ (j + 1) ∧
    N 12 = pm % 2 ^ (j + 1) ∧ N 13 = nm % 2 ^ (j + 1) ∧ N 17 = X ∧ N 18 = Y ∧ R 2 = C)
    with hQA
  have hQAs : Stable QA [15, 16] := stable_conj hQF (by simp [WE]) (by
    intro N R O d x hd h; simp at hd; rcases hd with rfl | rfl <;> simpa using h)
  have s0 : HT P inp (line [.natSub 14 14 2, .natConst 15 1, .natConst 16 0])
      (EInv Q s pm nm nn k Mv c (j + 1))
      (fun N R O => QA N R O ∧ N 14 = j ∧ N 15 = 1 ∧ N 16 = 0) 3 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨hq, h14, hle, h11, h12, h13, h17, h18, h2⟩
    simp only [wpL, wp, sat, Instr.exec]
    have hw := hQFwf _ _ _ hq
    refine ⟨⟨hQF _ _ _ 16 _ (by simp [WE]) (hQF _ _ _ 15 _ (by simp [WE])
      (hQF _ _ _ 14 _ (by simp [WE]) hq)), ?_⟩, ?_⟩
    · simp [h14, hw.2, h11, h12, h13, h17, h18, h2, hle, hX, hY, hC]
    · simp [h14, hw.2]
  have s1 := HT_pwLoop (P := P) (inp := inp) hQAs (fun N R O h => hQFwf _ _ _ h.1) j
  -- zero the bit registers
  set sb := s.testBit j
  set pb := pm.testBit j
  set nb := nm.testBit j
  set Q1 : Assn := fun N R O => QF N R O ∧ (N 14 = j ∧ j + 1 ≤ nn ∧ N 12 = pm % 2 ^ (j + 1) ∧
    N 13 = nm % 2 ^ (j + 1) ∧ N 17 = X ∧ N 18 = Y ∧ R 2 = C ∧ N 15 = 2 ^ j ∧ N 20 = 0 ∧
    N 21 = 0) with hQ1
  have s2 : HT P inp (line [.natConst 19 0, .natConst 20 0, .natConst 21 0])
      (fun N R O => QA N R O ∧ N 15 = 2 ^ j)
      (fun N R O => Q1 N R O ∧ N 11 = s % 2 ^ (j + 1) ∧ N 15 = 2 ^ j ∧ N 19 = 0) 3 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨⟨hq, h14, hle, h11, h12, h13, h17, h18, h2⟩, h15⟩
    simp only [wpL, wp, sat, Instr.exec]
    refine ⟨⟨hQF _ _ _ 21 _ (by simp [WE]) (hQF _ _ _ 20 _ (by simp [WE])
      (hQF _ _ _ 19 _ (by simp [WE]) hq)), ?_⟩, ?_⟩
    · simp [h14, h12, h13, h17, h18, h2, hle, h15]
    · simp [h11, h15]
  have hQ1s : Stable Q1 [11, 19] := stable_conj hQF (by simp [WE]) (by
    intro N R O d x hd h; simp at hd; rcases hd with rfl | rfl <;> simpa using h)
  have b1 := HT_bit (P := P) (inp := inp) 11 19 (by norm_num) (by norm_num) (by norm_num) hQ1s
    (fun N R O h => hQFwf _ _ _ h.1) s j
  set Q2 : Assn := fun N R O => QF N R O ∧ (N 14 = j ∧ j + 1 ≤ nn ∧ N 11 = s % 2 ^ j ∧
    N 19 = b2n sb ∧ N 13 = nm % 2 ^ (j + 1) ∧ N 17 = X ∧ N 18 = Y ∧ R 2 = C ∧ N 15 = 2 ^ j ∧
    N 21 = 0) with hQ2
  have hQ2s : Stable Q2 [12, 20] := stable_conj hQF (by simp [WE]) (by
    intro N R O d x hd h; simp at hd; rcases hd with rfl | rfl <;> simpa using h)
  have b2 := HT_bit (P := P) (inp := inp) 12 20 (by norm_num) (by norm_num) (by norm_num) hQ2s
    (fun N R O h => hQFwf _ _ _ h.1) pm j
  set Q3 : Assn := fun N R O => QF N R O ∧ (N 14 = j ∧ j + 1 ≤ nn ∧ N 11 = s % 2 ^ j ∧
    N 19 = b2n sb ∧ N 12 = pm % 2 ^ j ∧ N 20 = b2n pb ∧ N 17 = X ∧ N 18 = Y ∧ R 2 = C ∧
    N 15 = 2 ^ j) with hQ3
  have hQ3s : Stable Q3 [13, 21] := stable_conj hQF (by simp [WE]) (by
    intro N R O d x hd h; simp at hd; rcases hd with rfl | rfl <;> simpa using h)
  have b3 := HT_bit (P := P) (inp := inp) 13 21 (by norm_num) (by norm_num) (by norm_num) hQ3s
    (fun N R O h => hQFwf _ _ _ h.1) nm j
  set Q4 : Assn := fun N R O => QF N R O ∧ (N 14 = j ∧ j + 1 ≤ nn ∧ N 11 = s % 2 ^ j ∧
    N 12 = pm % 2 ^ j ∧ N 13 = nm % 2 ^ j ∧ N 17 = X ∧ R 2 = C ∧ N 15 = 2 ^ j) with hQ4
  have hQ4s : Stable Q4 [18, 23, 25] := stable_conj hQF (by simp [WE]) (by
    intro N R O d x hd h; simp at hd; rcases hd with rfl | rfl | rfl <;> simpa using h)
  have lg := HT_logic (P := P) (inp := inp) hQ4s (fun N R O h => hQFwf _ _ _ h.1) sb pb nb
    (2 ^ j) Y
  set Y' := Y + (if badb sb pb nb then 2 ^ j else 0) with hY'
  set Q5 : Assn := fun N R O => QF N R O ∧ (N 14 = j ∧ j + 1 ≤ nn ∧ N 11 = s % 2 ^ j ∧
    N 12 = pm % 2 ^ j ∧ N 13 = nm % 2 ^ j ∧ N 18 = Y') with hQ5
  have hQ5s : Stable Q5 [17] := stable_conj hQF (by simp [WE]) (by
    intro N R O d x hd h; simp at hd; rcases hd with rfl <;> simpa using h)
  have hQ5r : StableR Q5 [2, 3] := stableR_conj hQFR (by simp [WER]) (by
    intro N R O d x hd h; simp at hd; rcases hd with rfl | rfl <;> simpa using h)
  have ad := HT_addCmd (P := P) (inp := inp) hQ5s hQ5r (fun N R O h => hQFwf _ _ _ h.1)
    (tbn sb pb nb) (2 ^ j) X j k C Mv
  -- glue
  have g1 := HT_seq s0 (HT_seq s1 (HT_seq s2 (HT_seq (b1.conseq (fun _ _ _ h => h)
    (Post' := fun N R O => Q2 N R O ∧ N 12 = pm % 2 ^ (j + 1) ∧ N 15 = 2 ^ j ∧ N 20 = 0)
    (by
      rintro N R O ⟨⟨hq, h14, hle, h12, h13, h17, h18, h2, h15, h20, h21⟩, h11, h19⟩
      exact ⟨⟨hq, h14, hle, h11, h19, h13, h17, h18, h2, h15, h21⟩, h12, h15, h20⟩) le_rfl)
    (HT_seq (b2.conseq (fun _ _ _ h => h)
    (Post' := fun N R O => Q3 N R O ∧ N 13 = nm % 2 ^ (j + 1) ∧ N 15 = 2 ^ j ∧ N 21 = 0)
    (by
      rintro N R O ⟨⟨hq, h14, hle, h11, h19, h13, h17, h18, h2, h15, h21⟩, h12, h20⟩
      exact ⟨⟨hq, h14, hle, h11, h19, h12, h20, h17, h18, h2, h15⟩, h13, h15, h21⟩) le_rfl)
    (HT_seq (b3.conseq (fun _ _ _ h => h)
    (Post' := fun N R O => Q4 N R O ∧ N 19 = b2n sb ∧ N 20 = b2n pb ∧ N 21 = b2n nb ∧
        N 15 = 2 ^ j ∧ N 18 = Y)
    (by
      rintro N R O ⟨⟨hq, h14, hle, h11, h19, h12, h20, h17, h18, h2, h15⟩, h13, h21⟩
      exact ⟨⟨hq, h14, hle, h11, h12, h13, h17, h2, h15⟩, h19, h20, h21, h15, h18⟩) le_rfl)
    (HT_seq (lg.conseq (fun _ _ _ h => h)
    (Post' := fun N R O => Q5 N R O ∧ N 23 = tbn sb pb nb ∧ N 17 = X ∧ R 2 = C ∧ N 15 = 2 ^ j ∧
        N 14 = j ∧ N 22 = k ∧ R 0 = Mv ∧ R 6 = 0)
    (by
      rintro N R O ⟨⟨hq, h14, hle, h11, h12, h13, h17, h2, h15⟩, h18, h23⟩
      exact ⟨⟨hq, h14, hle, h11, h12, h13, h18⟩, h23, h17, h2, h15, h14, hq.2.2.2.2.2.1,
        hq.2.2.2.2.2.2.1, hq.2.2.2.2.2.2.2⟩) le_rfl) ad))))))
  apply g1.conseq (fun _ _ _ h => h) _ (by omega)
  rintro N R O ⟨⟨hq, h14, hle, h11, h12, h13, h18⟩, h17, h2⟩
  have hj : j < nn := by omega
  refine ⟨hq, h14, by omega, h11, h12, h13, ?_, ?_, ?_⟩
  · rw [h17, isum_step _ hj, hX]
    simp only [tf, sb, pb, nb, decide_eq_true_eq]
    split_ifs <;> omega
  · rw [h18, hY', isum_step _ hj, hY]
    simp only [bd, sb, pb, nb]
    split_ifs <;> simp_all <;> omega
  · rw [h2, csum_step _ _ hj, hC]
    simp only [tf, sb, pb, nb, decide_eq_true_eq]
    split_ifs <;> ring

def evalCmd : Cmd :=
  .seq (line [.natAdd 11 0 1, .natAdd 12 8 1, .natAdd 13 9 1, .natConst 17 0, .natConst 18 0,
      .realConst 2 0, .natAdd 14 3 1])
    (.seq (.whileN 1 14 evalBody) (line [.query 4 17, .realSub 5 4 2]))

def Beval (nn : ℕ) : ℕ := 7 + (nn * (4 * nn + 41 + 2) + 2) + 2

theorem HT_eval {Q : Assn} (hQ : Stable Q WE) (hQR : StableR Q WER)
    (hwf : ∀ N R O, Q N R O → WF N) (s pm nm nn k : ℕ) (Mv : ℝ) (hs : s < 2 ^ nn)
    (hpm : pm < 2 ^ nn) (hnm : nm < 2 ^ nn) :
    HT P inp evalCmd (EFrame Q s pm nm nn k Mv)
      (fun N R O => EFrame Q s pm nm nn k Mv N R O ∧ N 17 = rsum (tf s pm nm) nn ∧
        N 18 = rsum (bd s pm nm) nn ∧
        R 4 = inp.oracle (bundleOfMask n (rsum (tf s pm nm) nn)) ∧
        R 5 = R 4 - csum (tf s pm nm) (pr inp.reals Mv k) 0 nn) (Beval nn) := by
  have hQF : Stable (EFrame Q s pm nm nn k Mv) WE := EFrame_stable hQ s pm nm nn k Mv
  have hQFR : StableR (EFrame Q s pm nm nn k Mv) WER := EFrame_stableR hQR s pm nm nn k Mv
  set c := pr inp.reals Mv k
  have i0 : HT P inp (line [.natAdd 11 0 1, .natAdd 12 8 1, .natAdd 13 9 1, .natConst 17 0,
      .natConst 18 0, .realConst 2 0, .natAdd 14 3 1]) (EFrame Q s pm nm nn k Mv)
      (EInv Q s pm nm nn k Mv c nn) 7 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    intro N R O hq
    simp only [wpL, wp, sat, Instr.exec]
    have hw := hwf _ _ _ hq.1
    have hq0 := hq
    obtain ⟨_, h0, h8, h9, h3, _⟩ := hq
    refine ⟨hQFR _ _ _ 2 _ (by simp [WER]) ?_, ?_⟩
    · repeat' apply hQF _ _ _ _ _ (by simp [WE])
      exact hq0
    · simp [hw.1, h0, h8, h9, h3, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt hpm,
        Nat.mod_eq_of_lt hnm, isum_self, csum]
  have hloop := HT_while (P := P) (inp := inp) (a := 1) (b := 14) (body := evalBody)
    (Bb := 4 * nn + 41) (fun m => EInv Q s pm nm nn k Mv c m) (by
      intro m
      rcases m with _ | j
      · apply HT_false
        rintro N R O ⟨⟨_, h14, _⟩, hlt⟩
        omega
      · by_cases hj : j + 1 ≤ nn
        · apply (HT_evalBody hQ hQR hwf s pm nm nn k Mv j hj).conseq (fun N R O h => h.1)
            (fun N R O h => ⟨j, by omega, h⟩) le_rfl
        · apply HT_false
          rintro N R O ⟨⟨_, _, hle, _⟩, _⟩
          exact hj hle)
    (fun m N R O h => hwf _ _ _ h.1.1) nn
  have fin : HT P inp (line [.query 4 17, .realSub 5 4 2])
      (fun N R O => ∃ m', EInv Q s pm nm nn k Mv c m' N R O ∧ ¬ N 1 < N 14)
      (fun N R O => EFrame Q s pm nm nn k Mv N R O ∧ N 17 = rsum (tf s pm nm) nn ∧
        N 18 = rsum (bd s pm nm) nn ∧
        R 4 = inp.oracle (bundleOfMask n (rsum (tf s pm nm) nn)) ∧
        R 5 = R 4 - csum (tf s pm nm) c 0 nn) 2 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨m, ⟨hq, h14, hle, h11, h12, h13, h17, h18, h2⟩, hlt⟩
    have hw := hwf _ _ _ hq.1
    have hm : m = 0 := by rw [hw.1] at hlt; omega
    subst hm
    simp only [wpL, wp, sat, Instr.exec]
    refine ⟨hQFR _ _ _ 5 _ (by simp [WER]) (hQFR _ _ _ 4 _ (by simp [WER]) hq), ?_, ?_, ?_, ?_⟩
    · rw [h17, isum_zero]
    · rw [h18, isum_zero]
    · simp [h17, isum_zero]
    · simp [h2]
  exact (HT_seq i0 (HT_seq hloop fin)).conseq (fun _ _ _ h => h) (fun _ _ _ h => h)
    (by simp only [Beval]; omega)

end Alg
end DemandTypeContracts


open scoped BigOperators

namespace DemandTypeContracts
namespace Sim
open RAM Alg

/-! ### One-step semantics of a program -/

noncomputable def stepOnce (Q : Program) {n : ℕ} (inp : OracleInput n) (s : MachineState) : MachineState :=
  match Q[s.pc]? with
  | none => s
  | some .halt => s
  | some i => i.exec inp s

theorem stepOnce_of_get (Q : Program) {n : ℕ} (inp : OracleInput n) (s : MachineState) (i : Instr)
    (h : Q[s.pc]? = some i) (hne : i ≠ .halt) : stepOnce Q inp s = i.exec inp s := by
  unfold stepOnce; rw [h]
  cases i <;> first | exact absurd rfl hne | rfl

theorem run_succ' (Q : Program) {n : ℕ} (inp : OracleInput n) :
    ∀ t s, Q.run inp (t + 1) s = stepOnce Q inp (Q.run inp t s)
  | 0, s => by
      rcases h : Q[s.pc]? with _ | i
      · simp [Program.run, stepOnce, h]
      · by_cases hi : i = .halt
        · subst hi; simp [Program.run, stepOnce, h]
        · simp [Program.run, stepOnce, h]
  | t + 1, s => by
      rcases h : Q[s.pc]? with _ | i
      · rw [run_none Q inp s h, run_none Q inp s h]; simp [stepOnce, h]
      · by_cases hi : i = .halt
        · subst hi; rw [run_halt Q inp s h, run_halt Q inp s h]; simp [stepOnce, h]
        · rw [run_step Q inp s i h hi, run_step Q inp s i h hi]
          exact run_succ' Q inp t _

theorem run_halted_ge (Q : Program) {n : ℕ} (inp : OracleInput n) (s : MachineState) (t T : ℕ)
    (ht : t ≤ T) (hh : Q.IsHalted (Q.run inp t s)) : Q.run inp T s = Q.run inp t s := by
  rw [show T = t + (T - t) by omega, run_add, run_halted _ _ _ hh]

theorem output_prefix_step (Q : Program) {n : ℕ} (inp : OracleInput n) (s : MachineState) :
    s.output <+: (stepOnce Q inp s).output := by
  unfold stepOnce
  split
  · exact List.prefix_refl _
  · exact List.prefix_refl _
  · rename_i i _ _
    cases i <;> simp [Instr.exec]

theorem output_prefix (Q : Program) {n : ℕ} (inp : OracleInput n) (s : MachineState) (t : ℕ) :
    ∀ t', t ≤ t' → (Q.run inp t s).output <+: (Q.run inp t' s).output := by
  intro t' h
  induction t', h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ t' _ ih => rw [run_succ']; exact ih.trans (output_prefix_step Q inp _)

theorem lt_of_not_halted (Q : Program) {n : ℕ} (inp : OracleInput n) (s : MachineState) (t T : ℕ)
    (hT : Q.IsHalted (Q.run inp T s)) (ht : ¬ Q.IsHalted (Q.run inp t s)) : t < T := by
  by_contra h
  rw [not_lt] at h
  rw [run_halted_ge Q inp s T t h hT] at ht
  exact ht hT

/-! ### Register bound for programs run on the empty input -/

def natLits : Instr → ℕ
  | .natConst _ k => k
  | _ => 0

def maxLit (Q : Program) : ℕ := (Q.map natLits).foldr max 0

theorem natLits_le (Q : Program) (i : Instr) (hi : i ∈ Q) : natLits i ≤ maxLit Q := by
  unfold maxLit
  induction Q with
  | nil => simp at hi
  | cons j Q ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hi with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

def inp0 (n : ℕ) : OracleInput n := ⟨fun _ => 0, [], []⟩

theorem natReg_bound (Q : Program) (n : ℕ) :
    ∀ t r, (Q.run (inp0 n) t MachineState.init).natReg r ≤ (maxLit Q + n) * 2 ^ t := by
  intro t
  induction t with
  | zero => intro r; simp [Program.run, MachineState.init]
  | succ t ih =>
    intro r
    rw [run_succ']
    set s := Q.run (inp0 n) t MachineState.init
    have hpow : (maxLit Q + n) * 2 ^ t ≤ (maxLit Q + n) * 2 ^ (t + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by omega))
    unfold stepOnce
    rcases h : Q[s.pc]? with _ | i
    · exact le_trans (ih r) hpow
    · have hmem : i ∈ Q := List.mem_of_getElem? h
      cases i with
      | natConst d k =>
        simp only [Instr.exec, Function.update_apply]
        split_ifs
        · have := natLits_le Q _ hmem
          simp only [natLits] at this
          calc k ≤ maxLit Q := this
            _ ≤ (maxLit Q + n) * 2 ^ (t + 1) := by
              have : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
              nlinarith
        · exact le_trans (ih r) hpow
      | natAdd d a b =>
        simp only [Instr.exec, Function.update_apply]
        split_ifs
        · have h1 := ih a; have h2 := ih b
          rw [pow_succ]; nlinarith
        · exact le_trans (ih r) hpow
      | natSub d a b =>
        simp only [Instr.exec, Function.update_apply]
        split_ifs
        · exact le_trans (le_trans (Nat.sub_le _ _) (ih a)) hpow
        · exact le_trans (ih r) hpow
      | readDim d =>
        simp only [Instr.exec, Function.update_apply]
        split_ifs
        · have : 1 ≤ 2 ^ (t + 1) := Nat.one_le_two_pow
          nlinarith
        · exact le_trans (ih r) hpow
      | readNat d a =>
        simp only [Instr.exec, Function.update_apply]
        split_ifs
        · simp [inp0]
        · exact le_trans (ih r) hpow
      | halt => exact le_trans (ih r) hpow
      | _ => simp only [Instr.exec]; exact le_trans (ih r) hpow

/-! ### The interpreter -/

def trI (cb : Cmd) : Instr → Cmd
  | .natConst d k => line [.natConst (d + 40) k, Instr.natAdd 28 28 2]
  | .natAdd d a b => line [.natAdd (d + 40) (a + 40) (b + 40), Instr.natAdd 28 28 2]
  | .natSub d a b => line [.natSub (d + 40) (a + 40) (b + 40), Instr.natAdd 28 28 2]
  | .realConst d q => line [.realConst (d + 40) q, Instr.natAdd 28 28 2]
  | .realAdd d a b => line [.realAdd (d + 40) (a + 40) (b + 40), Instr.natAdd 28 28 2]
  | .realSub d a b => line [.realSub (d + 40) (a + 40) (b + 40), Instr.natAdd 28 28 2]
  | .realMul d a b => line [.realMul (d + 40) (a + 40) (b + 40), Instr.natAdd 28 28 2]
  | .realDiv d a b => line [.realDiv (d + 40) (a + 40) (b + 40), Instr.natAdd 28 28 2]
  | .natToReal d a => line [.natToReal (d + 40) (a + 40), Instr.natAdd 28 28 2]
  | .jumpIfNatLt a b t => .ifN (a + 40) (b + 40) (line [.natConst 28 t]) (line [Instr.natAdd 28 28 2])
  | .jumpIfRealLt a b t => .ifR (a + 40) (b + 40) (line [.natConst 28 t]) (line [Instr.natAdd 28 28 2])
  | .readDim d => line [.readDim (d + 40), Instr.natAdd 28 28 2]
  | .readReal d _ => line [.realConst (d + 40) 0, Instr.natAdd 28 28 2]
  | .readNat d _ => line [.natConst (d + 40) 0, Instr.natAdd 28 28 2]
  | .query d _ => line [.realConst (d + 40) 0, Instr.natAdd 28 28 2]
  | .emit a b => .seq (line [.natAdd 8 (a + 40) 1, .natAdd 9 (b + 40) 1]) (.seq cb (line [Instr.natAdd 28 28 2]))
  | .halt => line [.natConst 30 0]

def nregs : Instr → List ℕ
  | .natConst d _ => [d]
  | .natAdd d a b => [d, a, b]
  | .natSub d a b => [d, a, b]
  | .natToReal _ a => [a]
  | .jumpIfNatLt a b _ => [a, b]
  | .readDim d => [d]
  | .readNat d _ => [d]
  | .emit a b => [a, b]
  | _ => []

def rregs : Instr → List ℕ
  | .realConst d _ => [d]
  | .realAdd d a b => [d, a, b]
  | .realSub d a b => [d, a, b]
  | .realMul d a b => [d, a, b]
  | .realDiv d a b => [d, a, b]
  | .natToReal d _ => [d]
  | .jumpIfRealLt a b _ => [a, b]
  | .readReal d _ => [d]
  | .query d _ => [d]
  | _ => []

def SimR (RN RR : List ℕ) (st : MachineState) : Assn := fun N R _ =>
  N 28 = st.pc ∧ (∀ r ∈ RN, N (r + 40) = st.natReg r) ∧ (∀ r ∈ RR, R (r + 40) = st.realReg r)

def SimStable (G : Assn) : Prop :=
  (∀ N R O d x, (d = 28 ∨ d = 29 ∨ d = 30 ∨ 40 ≤ d) → G N R O → G (Function.update N d x) R O) ∧
  (∀ N R O d x, 40 ≤ d → G N R O → G N (Function.update R d x) O)

variable {P : Program} {n : ℕ} {inp : OracleInput n}

/-- one translated non-emitting, non-halting instruction -/
theorem HT_tr_basic (cb : Cmd) (RN RR : List ℕ) (i : Instr) (hiN : ∀ r ∈ nregs i, r ∈ RN)
    (hiR : ∀ r ∈ rregs i, r ∈ RR) (hne : i ≠ .halt) (hem : ∀ a b, i ≠ .emit a b)
    (st : MachineState) (G : Assn)
    (hGn : ∀ N R O d x, (d = 28 ∨ 40 ≤ d) → G N R O → G (Function.update N d x) R O)
    (hGr : ∀ N R O d x, 40 ≤ d → G N R O → G N (Function.update R d x) O)
    (hGwf : ∀ N R O, G N R O → WF N) :
    HT P inp (trI cb i) (fun N R O => SimR RN RR st N R O ∧ G N R O)
      (fun N R O => SimR RN RR (i.exec (inp0 n) st) N R O ∧ G N R O) 4 := by
  cases i
  case halt => exact absurd rfl hne
  case emit a b => exact absurd rfl (hem a b)
  case jumpIfNatLt a b t =>
    simp only [nregs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      at hiN
    apply HT_ifN (B1 := 1) (B2 := 1) _ _ (fun N R O h => hGwf _ _ _ h.2)
    · apply HT_line' _ (by simp [IsBasic]) _ le_rfl
      rintro N R O ⟨⟨⟨h28, hN, hR⟩, hg⟩, hlt⟩
      simp only [wpL, wp, sat, Instr.exec]
      rw [hN a hiN.1, hN b hiN.2] at hlt
      refine ⟨⟨by simp [hlt], fun r hr => ?_, fun r hr => hR r hr⟩, hGn _ _ _ _ _ (by simp) hg⟩
      simp [Function.update_apply, hN r hr]
    · apply HT_line' _ (by simp [IsBasic]) _ le_rfl
      rintro N R O ⟨⟨⟨h28, hN, hR⟩, hg⟩, hlt⟩
      simp only [wpL, wp, sat, Instr.exec]
      rw [hN a hiN.1, hN b hiN.2] at hlt
      refine ⟨⟨by simp [hlt, h28, (hGwf _ _ _ hg).2], fun r hr => ?_, fun r hr => hR r hr⟩,
        hGn _ _ _ _ _ (by simp) hg⟩
      simp [Function.update_apply, hN r hr]
  case jumpIfRealLt a b t =>
    simp only [rregs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      at hiR
    apply HT_ifR (B1 := 1) (B2 := 1) _ _ (fun N R O h => hGwf _ _ _ h.2)
    · apply HT_line' _ (by simp [IsBasic]) _ le_rfl
      rintro N R O ⟨⟨⟨h28, hN, hR⟩, hg⟩, hlt⟩
      simp only [wpL, wp, sat, Instr.exec]
      rw [hR a hiR.1, hR b hiR.2] at hlt
      refine ⟨⟨by simp [hlt], fun r hr => ?_, fun r hr => hR r hr⟩, hGn _ _ _ _ _ (by simp) hg⟩
      simp [Function.update_apply, hN r hr]
    · apply HT_line' _ (by simp [IsBasic]) _ le_rfl
      rintro N R O ⟨⟨⟨h28, hN, hR⟩, hg⟩, hlt⟩
      simp only [wpL, wp, sat, Instr.exec]
      rw [hR a hiR.1, hR b hiR.2] at hlt
      refine ⟨⟨by simp [hlt, h28, (hGwf _ _ _ hg).2], fun r hr => ?_, fun r hr => hR r hr⟩,
        hGn _ _ _ _ _ (by simp) hg⟩
      simp [Function.update_apply, hN r hr]
  all_goals
    apply HT_line' _ (by simp [IsBasic]) _ (by simp)
    rintro N R O ⟨⟨h28, hN, hR⟩, hg⟩
    have hw := hGwf _ _ _ hg
    simp only [nregs, rregs, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hiN hiR
    simp only [wpL, wp, sat, Instr.exec]
    refine ⟨⟨?_, fun r hr => ?_, fun r hr => ?_⟩, ?_⟩
    · simp [h28, hw.2]
    · have := hN r hr
      simp only [Function.update_apply]
      first | exact this | (split_ifs <;> simp_all [inp0])
    · have := hR r hr
      simp only [Function.update_apply]
      first | exact this | (split_ifs <;> simp_all [inp0])
    · first
        | exact hGn _ _ _ _ _ (by simp) (hGn _ _ _ _ _ (by simp) hg)
        | exact hGn _ _ _ _ _ (by simp) (hGr _ _ _ _ _ (by simp) hg)

theorem SimR_stable (RN RR : List ℕ) (st : MachineState) (W : List ℕ) (hW : ∀ d ∈ W, d < 28) :
    Stable (SimR RN RR st) W := by
  intro N R O d x hd ⟨h28, hN, hR⟩
  have := hW d hd
  refine ⟨by rw [Function.update_of_ne (by omega)]; exact h28, fun r hr => ?_, hR⟩
  rw [Function.update_of_ne (by omega)]; exact hN r hr

theorem SimR_stableR (RN RR : List ℕ) (st : MachineState) (W : List ℕ) (hW : ∀ d ∈ W, d < 40) :
    StableR (SimR RN RR st) W := by
  intro N R O d x hd ⟨h28, hN, hR⟩
  have := hW d hd
  refine ⟨h28, hN, fun r hr => ?_⟩
  rw [Function.update_of_ne (by omega)]; exact hR r hr

/-- the emitting instruction: the callback consumes the emitted pair -/
theorem HT_tr_emit (cb : Cmd) (Wcb Wcbr : List ℕ) (hW : ∀ d ∈ Wcb, d < 28)
    (hWr : ∀ d ∈ Wcbr, d < 40) (I : List (ℕ × ℕ) → Assn) (Bcb : ℕ)
    (RN RR : List ℕ) (a b : ℕ) (ha : a ∈ RN) (hb : b ∈ RN) (st : MachineState)
    (hcb : ∀ (Gc : Assn),
      Stable Gc Wcb → StableR Gc Wcbr → (∀ N R O, Gc N R O → WF N) →
      HT P inp cb (fun N R O => Gc N R O ∧ I st.output N R O ∧ N 8 = (st.natReg a, st.natReg b).1 ∧
          N 9 = (st.natReg a, st.natReg b).2)
        (fun N R O => Gc N R O ∧ I (st.output ++ [(st.natReg a, st.natReg b)]) N R O) Bcb)
    (G : Assn)
    (hGn : ∀ N R O d x, (d = 28 ∨ 40 ≤ d) → G N R O → G (Function.update N d x) R O)
    (hG89 : Stable G [8, 9]) (hGcb : Stable G Wcb) (hGcbr : StableR G Wcbr)
    (hI89 : ∀ ℓ, Stable (I ℓ) [8, 9]) (hI28 : ∀ ℓ, Stable (I ℓ) [28])
    (hGwf : ∀ N R O, G N R O → WF N) :
    HT P inp (trI cb (.emit a b))
      (fun N R O => (SimR RN RR st N R O ∧ G N R O) ∧ I st.output N R O)
      (fun N R O => (SimR RN RR ((Instr.emit a b).exec (inp0 n) st) N R O ∧ G N R O) ∧
        I ((Instr.emit a b).exec (inp0 n) st).output N R O) (2 + (Bcb + 1)) := by
  have h1 : HT P inp (line [.natAdd 8 (a + 40) 1, .natAdd 9 (b + 40) 1])
      (fun N R O => (SimR RN RR st N R O ∧ G N R O) ∧ I st.output N R O)
      (fun N R O => (SimR RN RR st N R O ∧ G N R O) ∧ I st.output N R O ∧
        N 8 = (st.natReg a, st.natReg b).1 ∧ N 9 = (st.natReg a, st.natReg b).2) 2 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨⟨hS, hg⟩, hi⟩
    have hw := hGwf _ _ _ hg
    obtain ⟨h28, hN, hR⟩ := hS
    simp only [wpL, wp, sat, Instr.exec]
    refine ⟨⟨SimR_stable RN RR st [8, 9] (by simp) _ _ _ 9 _ (by simp)
      (SimR_stable RN RR st [8, 9] (by simp) _ _ _ 8 _ (by simp) ⟨h28, hN, hR⟩),
      hG89 _ _ _ 9 _ (by simp) (hG89 _ _ _ 8 _ (by simp) hg)⟩,
      hI89 _ _ _ _ 9 _ (by simp) (hI89 _ _ _ _ 8 _ (by simp) hi), ?_, ?_⟩
    · simp [hN a ha, hw.1]
    · simp [hN b hb, hw.1]
  have h2 := hcb (fun N R O => SimR RN RR st N R O ∧ G N R O)
    (Stable.and (SimR_stable RN RR st Wcb hW) hGcb)
    (StableR.and (SimR_stableR RN RR st Wcbr hWr) hGcbr) (fun N R O h => hGwf _ _ _ h.2)
  have h3 : HT P inp (line [.natAdd 28 28 2])
      (fun N R O => (SimR RN RR st N R O ∧ G N R O) ∧
        I (st.output ++ [(st.natReg a, st.natReg b)]) N R O)
      (fun N R O => (SimR RN RR ((Instr.emit a b).exec (inp0 n) st) N R O ∧ G N R O) ∧
        I ((Instr.emit a b).exec (inp0 n) st).output N R O) 1 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨⟨⟨h28, hN, hR⟩, hg⟩, hi⟩
    have hw := hGwf _ _ _ hg
    simp only [wpL, wp, sat, Instr.exec]
    refine ⟨⟨⟨by simp [h28, hw.2], fun r hr => ?_, hR⟩, hGn _ _ _ _ _ (by simp) hg⟩,
      hI28 _ _ _ _ 28 _ (by simp) hi⟩
    rw [Function.update_of_ne (by omega)]; exact hN r hr
  exact HT_seq h1 (HT_seq (h2.conseq (fun _ _ _ h => h) (fun _ _ _ h => h) le_rfl) h3)

theorem HT_pure {Pu : Prop} {c : Cmd} {S Post : Assn} {B : ℕ}
    (h : Pu → HT P inp c S Post B) :
    HT P inp c (fun N R O => Pu ∧ S N R O) Post B := by
  intro off hc st hpc hst
  exact h hst.1 off hc st hpc hst.2

/-! ### Dispatch on the simulated program counter -/

def disp (cb : Cmd) : List Instr → ℕ → Cmd
  | [], _ => line [.natConst 30 0]
  | i :: l, k => .seq (line [.natConst 29 (k + 1)]) (.ifN 28 29 (trI cb i) (disp cb l (k + 1)))

theorem exec_output (i : Instr) (hem : ∀ a b, i ≠ .emit a b) (s : MachineState) {n : ℕ}
    (inp : OracleInput n) : (i.exec inp s).output = s.output := by
  cases i <;> simp_all [Instr.exec]

theorem mem_of_getElem? {PV : Program} {k : ℕ} {i : Instr} (h : PV[k]? = some i) : i ∈ PV :=
  List.mem_of_getElem? h

/-! ### Resetting the simulated registers -/

def resetN : List ℕ → Cmd
  | [] => .skip
  | r :: rs => .seq (.basic (.natConst (r + 40) 0)) (resetN rs)

def resetR : List ℕ → Cmd
  | [] => .skip
  | r :: rs => .seq (.basic (.realConst (r + 40) 0)) (resetR rs)

theorem HT_resetN : ∀ (rs : List ℕ) (Q : Assn),
    (∀ N R O d, 40 ≤ d → Q N R O → Q (Function.update N d 0) R O) →
    HT P inp (resetN rs) Q (fun N R O => Q N R O ∧ ∀ r ∈ rs, N (r + 40) = 0) rs.length
  | [], Q, _ => HT_skip (fun _ _ _ h => ⟨h, by simp⟩)
  | r :: rs, Q, hQ => by
    have h1 : HT P inp (.basic (.natConst (r + 40) 0)) Q
        (fun N R O => Q N R O ∧ N (r + 40) = 0) 1 :=
      HT_basic (by simp [IsBasic]) (fun s hs => by
        simp only [sat, Instr.exec] at *
        exact ⟨hQ _ _ _ (r + 40) (by omega) hs, by simp⟩)
    have h2 := HT_resetN rs (fun N R O => Q N R O ∧ N (r + 40) = 0)
      (fun N R O d hd h => ⟨hQ _ _ _ _ hd h.1, by
        rw [Function.update_apply]; split_ifs <;> simp [h.2]⟩)
    exact (HT_seq h1 h2).conseq (fun _ _ _ h => h)
      (fun N R O h => ⟨h.1.1, by simp only [List.forall_mem_cons]; exact ⟨h.1.2, h.2⟩⟩)
      (by simp; omega)

theorem HT_resetR : ∀ (rs : List ℕ) (Q : Assn),
    (∀ N R O d, 40 ≤ d → Q N R O → Q N (Function.update R d 0) O) →
    HT P inp (resetR rs) Q (fun N R O => Q N R O ∧ ∀ r ∈ rs, R (r + 40) = 0) rs.length
  | [], Q, _ => HT_skip (fun _ _ _ h => ⟨h, by simp⟩)
  | r :: rs, Q, hQ => by
    have h1 : HT P inp (.basic (.realConst (r + 40) 0)) Q
        (fun N R O => Q N R O ∧ R (r + 40) = 0) 1 :=
      HT_basic (by simp [IsBasic]) (fun s hs => by
        simp only [sat, Instr.exec, Rat.cast_zero] at *
        exact ⟨hQ _ _ _ (r + 40) (by omega) hs, by simp⟩)
    have h2 := HT_resetR rs (fun N R O => Q N R O ∧ R (r + 40) = 0)
      (fun N R O d hd h => ⟨hQ _ _ _ _ hd h.1, by
        rw [Function.update_apply]; split_ifs <;> simp [h.2]⟩)
    exact (HT_seq h1 h2).conseq (fun _ _ _ h => h)
      (fun N R O h => ⟨h.1.1, by simp only [List.forall_mem_cons]; exact ⟨h.1.2, h.2⟩⟩)
      (by simp; omega)

section
variable (PV : Program) (T0 : ℕ) (cb : Cmd) (Wcb Wcbr : List ℕ) (I : List (ℕ × ℕ) → Assn)
  (Bcb : ℕ) (G : Assn)

noncomputable def stt (n t : ℕ) : MachineState := PV.run (inp0 n) t MachineState.init

def RNs : List ℕ := PV.flatMap nregs
def RRs : List ℕ := PV.flatMap rregs

def JS (m : ℕ) : Assn := fun N R O =>
  ∃ t, t ≤ T0 ∧ m = 2 * (T0 - t) + N 30 ∧ (N 30 = 0 ∨ N 30 = 1) ∧
    (N 30 = 0 → PV.IsHalted (stt PV n t)) ∧ SimR (RNs PV) (RRs PV) (stt PV n t) N R O ∧
    G N R O ∧ I (stt PV n t).output N R O

theorem HT_disp (hT0 : PV.IsHalted (stt PV n T0))
    (hW : ∀ d ∈ Wcb, d < 28) (hWr : ∀ d ∈ Wcbr, d < 40)
    (hcb : ∀ (ℓ : List (ℕ × ℕ)) (x : ℕ × ℕ) (Gc : Assn),
      x.1 ≤ (maxLit PV + n) * 2 ^ T0 → x.2 ≤ (maxLit PV + n) * 2 ^ T0 →
      ℓ ++ [x] <+: (stt PV n T0).output → Stable Gc Wcb → StableR Gc Wcbr → (∀ N R O, Gc N R O → WF N) →
      HT P inp cb (fun N R O => Gc N R O ∧ I ℓ N R O ∧ N 8 = x.1 ∧ N 9 = x.2)
        (fun N R O => Gc N R O ∧ I (ℓ ++ [x]) N R O) Bcb)
    (hGs : SimStable G) (hG89 : Stable G [8, 9]) (hGcb : Stable G Wcb)
    (hGcbr : StableR G Wcbr) (hIs : ∀ ℓ, SimStable (I ℓ)) (hI89 : ∀ ℓ, Stable (I ℓ) [8, 9])
    (hGwf : ∀ N R O, G N R O → WF N) (t : ℕ) (ht : t ≤ T0) :
    ∀ (l : List Instr) (k : ℕ), PV.drop k = l →
      HT P inp (disp cb l k)
        (fun N R O => ((N 30 = 1 ∧ SimR (RNs PV) (RRs PV) (stt PV n t) N R O ∧ G N R O) ∧
          I (stt PV n t).output N R O) ∧ k ≤ N 28)
        (fun N R O => ∃ m' < 2 * (T0 - t) + 1, JS PV T0 I G (n := n) m' N R O)
        (l.length * (Bcb + 8) + 1) := by
  obtain ⟨hGn, hGr⟩ := hGs
  intro l
  induction l with
  | nil =>
    intro k hk
    apply HT_line' _ (by simp [IsBasic]) _ (by simp)
    rintro N R O ⟨⟨⟨h30, ⟨h28, hN, hR⟩, hg⟩, hi⟩, hk28⟩
    simp only [wpL, wp, sat, Instr.exec]
    have hlen : PV.length ≤ k := by
      have := congrArg List.length hk; simp at this; omega
    refine ⟨2 * (T0 - t), by omega, t, ht, by simp, by simp, fun _ => ?_,
      ⟨by simp [h28], fun r hr => by simp [hN r hr], hR⟩,
      hGn _ _ _ 30 _ (by simp) hg, (hIs _).1 _ _ _ 30 _ (by simp) hi⟩
    left
    rw [List.getElem?_eq_none]
    omega
  | cons i l ih =>
    intro k hk
    have hk1 : PV[k]? = some i := by
      have := congrArg (fun l => l[0]?) hk
      simpa using this
    have hk2 : PV.drop (k + 1) = l := by
      rw [← List.drop_drop, hk]; simp
    have hiPV : i ∈ PV := mem_of_getElem? hk1
    have hiN : ∀ r ∈ nregs i, r ∈ RNs PV := fun r hr =>
      List.mem_flatMap.mpr ⟨i, hiPV, hr⟩
    have hiR : ∀ r ∈ rregs i, r ∈ RRs PV := fun r hr =>
      List.mem_flatMap.mpr ⟨i, hiPV, hr⟩
    have hA : HT P inp (line [.natConst 29 (k + 1)])
        (fun N R O => ((N 30 = 1 ∧ SimR (RNs PV) (RRs PV) (stt PV n t) N R O ∧ G N R O) ∧
          I (stt PV n t).output N R O) ∧ k ≤ N 28)
        (fun N R O => (((N 30 = 1 ∧ SimR (RNs PV) (RRs PV) (stt PV n t) N R O ∧ G N R O) ∧
          I (stt PV n t).output N R O) ∧ k ≤ N 28) ∧ N 29 = k + 1) 1 := by
      apply HT_line' _ (by simp [IsBasic]) _ le_rfl
      rintro N R O ⟨⟨⟨h30, ⟨h28, hN, hR⟩, hg⟩, hi⟩, hk28⟩
      simp only [wpL, wp, sat, Instr.exec]
      refine ⟨⟨⟨⟨by simp [h30], ⟨by simp [h28], fun r hr => by simp [hN r hr], hR⟩,
        hGn _ _ _ 29 _ (by simp) hg⟩, (hIs _).1 _ _ _ 29 _ (by simp) hi⟩, by simp [hk28]⟩, by simp⟩
    have hpost_wf : ∀ N R O, (∃ m' < 2 * (T0 - t) + 1, JS PV T0 I G (n := n) m' N R O) → WF N := by
      rintro N R O ⟨m', _, t', _, _, _, _, _, hg, _⟩
      exact hGwf _ _ _ hg
    have hB1 : HT P inp (trI cb i)
        (fun N R O => ((((N 30 = 1 ∧ SimR (RNs PV) (RRs PV) (stt PV n t) N R O ∧ G N R O) ∧
          I (stt PV n t).output N R O) ∧ k ≤ N 28) ∧ N 29 = k + 1) ∧ N 28 < N 29)
        (fun N R O => ∃ m' < 2 * (T0 - t) + 1, JS PV T0 I G (n := n) m' N R O) (Bcb + 5) := by
      refine (HT_pure (Pu := (stt PV n t).pc = k) (S := fun N R O =>
        ((((N 30 = 1 ∧ SimR (RNs PV) (RRs PV) (stt PV n t) N R O ∧ G N R O) ∧
          I (stt PV n t).output N R O) ∧ k ≤ N 28) ∧ N 29 = k + 1) ∧ N 28 < N 29)
        (fun hpc => ?_)).conseq ?_ (fun _ _ _ h => h) le_rfl
      · have hget : PV[(stt PV n t).pc]? = some i := by rw [hpc]; exact hk1
        by_cases hih : i = .halt
        · subst hih
          apply HT_line' _ (by simp [IsBasic]) _ (by simp)
          rintro N R O ⟨⟨⟨⟨⟨h30, ⟨h28, hN, hR⟩, hg⟩, hi⟩, hk28⟩, h29⟩, _⟩
          simp only [wpL, wp, sat, Instr.exec]
          refine ⟨2 * (T0 - t), by omega, t, ht, by simp, by simp, fun _ => Or.inr hget,
            ⟨by simp [h28], fun r hr => by simp [hN r hr], hR⟩,
            hGn _ _ _ 30 _ (by simp) hg, (hIs _).1 _ _ _ 30 _ (by simp) hi⟩
        have hnh : ¬ PV.IsHalted (stt PV n t) := by
          rintro (h | h) <;> rw [hget] at h
          · exact absurd h (by simp)
          · exact hih (Option.some_injective _ h)
        have htT : t < T0 := lt_of_not_halted PV (inp0 n) _ t T0 hT0 hnh
        have hstep : stt PV n (t + 1) = i.exec (inp0 n) (stt PV n t) := by
          unfold stt; rw [run_succ']
          exact stepOnce_of_get PV (inp0 n) _ i hget hih
        by_cases hie : ∃ a b, i = .emit a b
        · obtain ⟨a, b, rfl⟩ := hie
          have hb := natReg_bound PV n t
          have hpw : (maxLit PV + n) * 2 ^ t ≤ (maxLit PV + n) * 2 ^ T0 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) ht)
          have hpre : (stt PV n t).output ++ [((stt PV n t).natReg a, (stt PV n t).natReg b)] <+:
              (stt PV n T0).output := by
            have h1 : (stt PV n (t + 1)).output =
                (stt PV n t).output ++ [((stt PV n t).natReg a, (stt PV n t).natReg b)] := by
              rw [hstep]; rfl
            rw [← h1]; exact output_prefix PV (inp0 n) _ (t + 1) T0 htT
          have he := HT_tr_emit (P := P) (inp := inp) cb Wcb Wcbr hW hWr I Bcb
            (RNs PV) (RRs PV) a b (hiN a (by simp [nregs]))
            (hiN b (by simp [nregs])) (stt PV n t)
            (fun Gc h1 h2 h3 => hcb _ _ Gc (le_trans (hb a) hpw) (le_trans (hb b) hpw) hpre h1 h2 h3)
            (fun N R O => N 30 = 1 ∧ G N R O)
            (fun N R O d x hd h => ⟨by rw [Function.update_of_ne (by omega)]; exact h.1,
              hGn _ _ _ _ _ (by omega) h.2⟩)
            (Stable.and (Stable.reg 30 (by simp) (fun v => v = 1)) hG89)
            (Stable.and (Stable.reg 30 (fun h => by have := hW 30 h; omega) (fun v => v = 1))
              hGcb)
            (StableR.and (StableR.nat _) hGcbr) hI89
            (fun ℓ N R O d x hd h => (hIs ℓ).1 _ _ _ _ _ (by simp at hd; omega) h)
            (fun N R O h => hGwf _ _ _ h.2)
          apply he.conseq _ _ (by omega)
          · rintro N R O ⟨⟨⟨⟨⟨h30, hS, hg⟩, hi⟩, _⟩, _⟩, _⟩
            exact ⟨⟨hS, h30, hg⟩, hi⟩
          · rintro N R O ⟨⟨hS, h30, hg⟩, hi⟩
            refine ⟨2 * (T0 - (t + 1)) + 1, by omega, t + 1, htT, by rw [h30], by simp [h30],
              fun h => by omega, ?_, hg, ?_⟩
            · rw [hstep]; exact hS
            · rw [hstep]; exact hi
        · push_neg at hie
          have hb := HT_tr_basic (P := P) (inp := inp) cb (RNs PV) (RRs PV) i hiN hiR hih hie
            (stt PV n t) (fun N R O => (N 30 = 1 ∧ G N R O) ∧ I (stt PV n t).output N R O)
            (fun N R O d x hd h => ⟨⟨by rw [Function.update_of_ne (by omega)]; exact h.1.1,
              hGn _ _ _ _ _ (by omega) h.1.2⟩, (hIs _).1 _ _ _ _ _ (by omega) h.2⟩)
            (fun N R O d x hd h => ⟨⟨h.1.1, hGr _ _ _ _ _ hd h.1.2⟩, (hIs _).2 _ _ _ _ _ hd h.2⟩)
            (fun N R O h => hGwf _ _ _ h.1.2)
          apply hb.conseq _ _ (by omega)
          · rintro N R O ⟨⟨⟨⟨⟨h30, hS, hg⟩, hi⟩, _⟩, _⟩, _⟩
            exact ⟨hS, ⟨h30, hg⟩, hi⟩
          · rintro N R O ⟨hS, ⟨h30, hg⟩, hi⟩
            refine ⟨2 * (T0 - (t + 1)) + 1, by omega, t + 1, htT, by rw [h30], by simp [h30],
              fun h => by omega, ?_, hg, ?_⟩
            · rw [hstep]; exact hS
            · rw [hstep, exec_output i hie]; exact hi
      · rintro N R O ⟨⟨⟨⟨⟨h30, ⟨h28, hN, hR⟩, hg⟩, hi⟩, hk28⟩, h29⟩, hlt⟩
        exact ⟨by omega, ⟨⟨⟨⟨h30, ⟨h28, hN, hR⟩, hg⟩, hi⟩, hk28⟩, h29⟩, hlt⟩
    have hB2 := ih (k + 1) hk2
    have hB := HT_ifN (P := P) (inp := inp) (a := 28) (b := 29) hB1
      (hB2.conseq (fun N R O h => ⟨h.1.1.1, by omega⟩)
        (fun _ _ _ h => h) le_rfl) hpost_wf
    have := HT_seq hA hB
    apply this.conseq (fun _ _ _ h => h) (fun _ _ _ h => h)
    simp only [List.length_cons]
    nlinarith

def simPass (cb : Cmd) : Cmd :=
  .seq (resetN (RNs PV)) (.seq (resetR (RRs PV)) (.seq (line [.natConst 28 0, .natConst 30 1])
    (.whileN 1 30 (disp cb PV 0))))

def Bsim (Bcb : ℕ) : ℕ :=
  (RNs PV).length + ((RRs PV).length + (2 + ((2 * T0 + 1) * (PV.length * (Bcb + 8) + 1 + 2) + 2)))

theorem HT_sim (hT0 : PV.IsHalted (stt PV n T0))
    (hW : ∀ d ∈ Wcb, d < 28) (hWr : ∀ d ∈ Wcbr, d < 40)
    (hcb : ∀ (ℓ : List (ℕ × ℕ)) (x : ℕ × ℕ) (Gc : Assn),
      x.1 ≤ (maxLit PV + n) * 2 ^ T0 → x.2 ≤ (maxLit PV + n) * 2 ^ T0 →
      ℓ ++ [x] <+: (stt PV n T0).output → Stable Gc Wcb →
      StableR Gc Wcbr → (∀ N R O, Gc N R O → WF N) →
      HT P inp cb (fun N R O => Gc N R O ∧ I ℓ N R O ∧ N 8 = x.1 ∧ N 9 = x.2)
        (fun N R O => Gc N R O ∧ I (ℓ ++ [x]) N R O) Bcb)
    (hGs : SimStable G) (hG89 : Stable G [8, 9]) (hGcb : Stable G Wcb)
    (hGcbr : StableR G Wcbr) (hIs : ∀ ℓ, SimStable (I ℓ)) (hI89 : ∀ ℓ, Stable (I ℓ) [8, 9])
    (hGwf : ∀ N R O, G N R O → WF N) :
    HT P inp (simPass PV cb) (fun N R O => G N R O ∧ I [] N R O)
      (fun N R O => G N R O ∧ I (stt PV n T0).output N R O) (Bsim PV T0 Bcb) := by
  have s1 := HT_resetN (P := P) (inp := inp) (RNs PV) (fun N R O => G N R O ∧ I [] N R O)
    (fun N R O d hd h => ⟨hGs.1 _ _ _ _ _ (Or.inr (Or.inr (Or.inr hd))) h.1,
      (hIs _).1 _ _ _ _ _ (Or.inr (Or.inr (Or.inr hd))) h.2⟩)
  have s2 := HT_resetR (P := P) (inp := inp) (RRs PV)
    (fun N R O => (G N R O ∧ I [] N R O) ∧ ∀ r ∈ RNs PV, N (r + 40) = 0)
    (fun N R O d hd h => ⟨⟨hGs.2 _ _ _ _ _ hd h.1.1, (hIs _).2 _ _ _ _ _ hd h.1.2⟩, h.2⟩)
  have s3 : HT P inp (line [.natConst 28 0, .natConst 30 1])
      (fun N R O => ((G N R O ∧ I [] N R O) ∧ ∀ r ∈ RNs PV, N (r + 40) = 0) ∧
        ∀ r ∈ RRs PV, R (r + 40) = 0)
      (JS PV T0 I G (n := n) (2 * T0 + 1)) 2 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨⟨⟨hg, hi⟩, hN⟩, hR⟩
    simp only [wpL, wp, sat, Instr.exec]
    have h0 : stt PV n 0 = MachineState.init := rfl
    refine ⟨0, Nat.zero_le _, by simp, by simp, by simp, ⟨by simp [h0, MachineState.init],
      fun r hr => ?_, fun r hr => ?_⟩, ?_, ?_⟩
    · simp [Function.update_apply, h0, MachineState.init, hN r hr]
    · simp [h0, MachineState.init, hR r hr]
    · exact hGs.1 _ _ _ _ _ (by simp) (hGs.1 _ _ _ _ _ (by simp) hg)
    · rw [h0]; exact (hIs _).1 _ _ _ _ _ (by simp) ((hIs _).1 _ _ _ _ _ (by simp) hi)
  have hbody : ∀ m, HT P inp (disp cb PV 0)
      (fun N R O => JS PV T0 I G (n := n) m N R O ∧ N 1 < N 30)
      (fun N R O => ∃ m' < m, JS PV T0 I G (n := n) m' N R O) (PV.length * (Bcb + 8) + 1) := by
    intro m
    apply (HT.exists_pre (α := ℕ) (Pre := fun t N R O => (t ≤ T0 ∧ m = 2 * (T0 - t) + 1) ∧
      (((N 30 = 1 ∧ SimR (RNs PV) (RRs PV) (stt PV n t) N R O ∧ G N R O) ∧
        I (stt PV n t).output N R O) ∧ 0 ≤ N 28)) ?_).conseq ?_ (fun _ _ _ h => h) le_rfl
    · intro t
      apply HT_pure
      rintro ⟨ht, rfl⟩
      exact HT_disp PV T0 cb Wcb Wcbr I Bcb G hT0 hW hWr hcb hGs hG89 hGcb hGcbr hIs hI89 hGwf
        t ht PV 0 (by simp)
    · rintro N R O ⟨⟨t, ht, hm, h30, _, hS, hg, hi⟩, hlt⟩
      have hw := hGwf _ _ _ hg
      have h1 : N 30 = 1 := by rw [hw.1] at hlt; omega
      exact ⟨t, ⟨ht, by omega⟩, ⟨⟨h1, hS, hg⟩, hi⟩, Nat.zero_le _⟩
  have hloop := HT_while (P := P) (inp := inp) (a := 1) (b := 30) (J := JS PV T0 I G (n := n))
    hbody (fun m N R O h => by obtain ⟨_, _, _, _, _, _, hg, _⟩ := h; exact hGwf _ _ _ hg)
    (2 * T0 + 1)
  have s4 := hloop.conseq (fun _ _ _ h => h) (Post' := fun N R O =>
    G N R O ∧ I (stt PV n T0).output N R O) (by
      rintro N R O ⟨m', ⟨t, ht, _, h30, hh, _, hg, hi⟩, hlt⟩
      have hw := hGwf _ _ _ hg
      have h0 : N 30 = 0 := by rw [hw.1] at hlt; omega
      have hst : stt PV n T0 = stt PV n t := run_halted_ge PV (inp0 n) _ t T0 ht (hh h0)
      exact ⟨hg, by rw [hst]; exact hi⟩) le_rfl
  exact (HT_seq s1 (HT_seq s2 (HT_seq s3 s4))).conseq (fun _ _ _ h => h) (fun _ _ _ h => h)
    (by simp [Bsim])
end

end Sim
end DemandTypeContracts


open scoped BigOperators

namespace DemandTypeContracts
namespace Alg
open RAM Bits

theorem rsum_eq_zero_iff (tb : ℕ → Bool) (m : ℕ) : rsum tb m = 0 ↔ ∀ j < m, tb j = false := by
  constructor
  · intro h j hj
    have := rsum_testBit tb m j
    rw [h, Nat.zero_testBit] at this
    simpa [hj] using this.symm
  · intro h
    unfold rsum
    apply Finset.sum_eq_zero
    intro j hj
    simp [h j (Finset.mem_range.mp hj)]

theorem mem_bundleOfMask_rsum {nn : ℕ} (tb : ℕ → Bool) (i : Fin nn) :
    i ∈ bundleOfMask nn (rsum tb nn) ↔ tb i.val = true := by
  rw [bundleOfMask_rsum]; simp

theorem bundleOfMask_eq_empty {nn x : ℕ} (hx : x < 2 ^ nn) :
    bundleOfMask nn x = ∅ ↔ x = 0 := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.zero_testBit]
    by_cases hi : i < nn
    · have : (⟨i, hi⟩ : Fin nn) ∉ bundleOfMask nn x := by rw [h]; simp
      simpa [bundleOfMask] using this
    · exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num)
        (by omega)))
  · rintro rfl; ext i; simp [bundleOfMask]

theorem testBit_mask_lt {nn x : ℕ} (hx : x < 2 ^ nn) (i : Fin nn) :
    x.testBit i.val = decide (i ∈ bundleOfMask nn x) := by
  simp [bundleOfMask]

/-- the target bit and the validity bit for one coordinate of a ternary vector -/
theorem coord_valid (sb : Bool) (z : ℤ) (hz : z = -1 ∨ z = 0 ∨ z = 1) :
    badb sb (decide (z = 1)) (decide (z = -1)) = false →
      ((if (tbn sb (decide (z = 1)) (decide (z = -1)) ≠ 0) then (1 : ℤ) else 0) -
        (if sb then 1 else 0) = z) := by
  rcases hz with rfl | rfl | rfl <;> cases sb <;> simp [badb, tbn]

theorem coord_of_diff (sb tb : Bool) (z : ℤ)
    (h : (if tb then (1 : ℤ) else 0) - (if sb then 1 else 0) = z) :
    badb sb (decide (z = 1)) (decide (z = -1)) = false ∧
      decide (tbn sb (decide (z = 1)) (decide (z = -1)) ≠ 0) = tb := by
  subst h; cases sb <;> cases tb <;> simp [badb, tbn]

section
variable {nn : ℕ}

/-- (a): a valid neighbour vector gives the bundle difference -/
theorem diff_of_valid (s : ℕ) (hs : s < 2 ^ nn) (v : SignedVector nn) (hv : IsTernary v)
    (hval : rsum (bd s (posMask v) (negMask v)) nn = 0) :
    (fun i => indicator (bundleOfMask nn (rsum (tf s (posMask v) (negMask v)) nn)) i -
      indicator (bundleOfMask nn s) i) = v := by
  funext i
  rw [rsum_eq_zero_iff] at hval
  have hb := hval i.val i.isLt
  simp only [bd, posMask_testBit, negMask_testBit] at hb
  have := coord_valid (s.testBit i.val) (v i) (hv i) hb
  rw [← this]
  simp only [indicator, mem_bundleOfMask_rsum, tf, posMask_testBit, negMask_testBit]
  simp [bundleOfMask]

/-- (b): a bundle difference in the list is detected as valid, with the right target -/
theorem valid_of_diff (s : ℕ) (v : SignedVector nn) (T : Bundle nn)
    (hT : (fun i => indicator T i - indicator (bundleOfMask nn s) i) = v) :
    rsum (bd s (posMask v) (negMask v)) nn = 0 ∧
      bundleOfMask nn (rsum (tf s (posMask v) (negMask v)) nn) = T := by
  have hc : ∀ i : Fin nn, badb (s.testBit i.val) (decide (v i = 1)) (decide (v i = -1)) = false ∧
      decide (tbn (s.testBit i.val) (decide (v i = 1)) (decide (v i = -1)) ≠ 0) =
        decide (i ∈ T) := by
    intro i
    apply coord_of_diff
    rw [← hT]
    simp [indicator, bundleOfMask]
  constructor
  · rw [rsum_eq_zero_iff]
    intro j hj
    have := (hc ⟨j, hj⟩).1
    have e1 := posMask_testBit v ⟨j, hj⟩
    have e2 := negMask_testBit v ⟨j, hj⟩
    simp only at e1 e2
    simp only [bd, e1, e2]; exact this
  · ext i
    rw [mem_bundleOfMask_rsum]
    have := (hc i).2
    rw [decide_eq_decide] at this
    simp only [tf, posMask_testBit, negMask_testBit, decide_eq_true_eq]
    exact this

theorem tf_zero (s : ℕ) (j : ℕ) : tf s 0 0 j = s.testBit j := by
  cases h : s.testBit j <;> simp [tf, tbn, h]

theorem bd_zero (s : ℕ) : rsum (bd s 0 0) nn = 0 := by
  rw [rsum_eq_zero_iff]; intro j _; cases h : s.testBit j <;> simp [bd, badb, h]

theorem bundle_tf_zero (s : ℕ) : bundleOfMask nn (rsum (tf s 0 0) nn) = bundleOfMask nn s := by
  ext i; rw [mem_bundleOfMask_rsum, tf_zero]; simp [bundleOfMask]

/-- the cost computed by the evaluation loop -/
theorem csum_eq_cost (p : Price nn) (Mv : ℝ) (k : ℕ) (tb : ℕ → Bool) :
    csum tb (pr (List.ofFn p) Mv k) 0 nn =
      bundleCost (stagedPrice p Mv k) (bundleOfMask nn (rsum tb nn)) := by
  unfold csum bundleCost
  rw [bundleOfMask_rsum, Finset.sum_filter, ← Finset.range_eq_Ico,
    ← Fin.sum_univ_eq_sum_range (fun j => if tb j then pr (List.ofFn p) Mv k j else 0) nn]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  split_ifs with h
  · simp [pr, stagedPrice]
  · rfl

end

end Alg
end DemandTypeContracts


open scoped BigOperators

namespace DemandTypeContracts

namespace C1

/-- For every set function and every item `i`, the basis vector `e_i` is a facet normal. -/
theorem basisVector_mem_facetNormals {n : ℕ} (f : Valuation n) (i : Fin n) :
    basisVector i ∈ facetNormals f := by
  classical
  set B : ℝ := ∑ S : Bundle n, |f S| with hB
  have hle : ∀ S, |f S| ≤ B := fun S =>
    Finset.single_le_sum (f := fun S => |f S|) (fun _ _ => abs_nonneg _) (Finset.mem_univ S)
  set a : ℝ := f {i} - f ∅ with ha
  set H : ℝ := 4 * B + 1 with hH
  set p : Price n := fun k => if k = i then a else H with hp
  have hcost : ∀ X : Bundle n, bundleCost p X =
      (if i ∈ X then a else 0) + H * (X.filter (fun k => k ≠ i)).card := by
    intro X
    unfold bundleCost
    rw [hp, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      Finset.filter_eq']
    split_ifs <;> simp [mul_comm]
  have hu0 : buyerUtility f p ∅ = f ∅ := by
    unfold buyerUtility; rw [hcost]; simp
  have hui : buyerUtility f p {i} = f ∅ := by
    unfold buyerUtility; rw [hcost]
    have : ({i} : Finset (Fin n)).filter (fun k => k ≠ i) = ∅ := by
      ext k; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty,
        iff_false, not_and]; intro h; exact absurd h
    rw [this]; simp [ha]
  have hother : ∀ X : Bundle n, X ≠ ∅ → X ≠ {i} → buyerUtility f p X < f ∅ := by
    intro X h0 hi
    have hj : ∃ j ∈ X, j ≠ i := by
      by_contra h
      push Not at h
      apply hi
      apply Finset.eq_singleton_iff_unique_mem.mpr
      obtain ⟨j, hjX⟩ := Finset.nonempty_iff_ne_empty.mpr h0
      have := h j hjX
      subst this
      exact ⟨hjX, h⟩
    obtain ⟨j, hjX, hji⟩ := hj
    have hcard : 1 ≤ (X.filter (fun k => k ≠ i)).card :=
      Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨hjX, hji⟩⟩
    have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hle ∅)
    have hH0 : 0 ≤ H := by rw [hH]; linarith
    have hHc : H ≤ H * (X.filter (fun k => k ≠ i)).card := by
      have : (1 : ℝ) ≤ (X.filter (fun k => k ≠ i)).card := by exact_mod_cast hcard
      nlinarith
    unfold buyerUtility
    rw [hcost]
    have h1 := abs_le.mp (hle X)
    have h2 := abs_le.mp (hle {i})
    have h3 := abs_le.mp (hle ∅)
    split_ifs <;> linarith
  have hD : demandSet f p = {({i} : Bundle n), ∅} := by
    ext X
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hX
      by_contra h
      push Not at h
      have := hX ∅
      have := hother X (Finset.nonempty_iff_ne_empty.mp h.2) h.1
      linarith
    · rintro (rfl | rfl)
      · intro T
        rw [hui]
        by_cases h0 : T = ∅
        · rw [h0, hu0]
        by_cases h1 : T = {i}
        · rw [h1, hui]
        exact (hother T h0 h1).le
      · intro T
        rw [hu0]
        by_cases h0 : T = ∅
        · rw [h0, hu0]
        by_cases h1 : T = {i}
        · rw [h1, hui]
        exact (hother T h0 h1).le
  have hne : ({i} : Bundle n) ≠ ∅ := Finset.singleton_ne_empty i
  have key := facetNormal_of_demandSet_pair f p {i} ∅ hne hD
  have hv : (fun k => indicator ({i} : Bundle n) k - indicator (∅ : Bundle n) k :
      SignedVector n) = basisVector i := by
    funext k
    simp [indicator, basisVector]
  rw [hv] at key
  exact key

end C1

end DemandTypeContracts



open scoped BigOperators

namespace DemandTypeContracts
namespace Alg
open RAM Bits

section
variable {n : ℕ} (V : Cover n) (f : Valuation n) (p : Price n) (L : List (SignedVector n))

def inpOf : OracleInput n := ⟨f, List.ofFn p, encodeCover L⟩

variable {P : Program}

def readv : Cmd := line [.readNat 8 6, .natAdd 6 6 2, .readNat 9 6, .natAdd 6 6 2, .natAdd 7 7 2]

theorem HT_readv {Q : Assn} (hQ : Stable Q [6, 7, 8, 9]) (hwf : ∀ N R O, Q N R O → WF N)
    (cnt : ℕ) (hc : cnt < L.length) :
    HT P (inpOf f p L) readv (fun N R O => Q N R O ∧ N 6 = 1 + 2 * cnt ∧ N 7 = cnt)
      (fun N R O => Q N R O ∧ N 6 = 1 + 2 * (cnt + 1) ∧ N 7 = cnt + 1 ∧
        N 8 = posMask (L[cnt]!) ∧ N 9 = negMask (L[cnt]!)) 5 := by
  apply HT_line' _ (by simp [IsBasic]) _ le_rfl
  rintro N R O ⟨hq, h6, h7⟩
  have hw := hwf _ _ _ hq
  simp only [wpL, wp, sat, Instr.exec]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · repeat' apply hQ _ _ _ _ _ (by simp)
    exact hq
  · simp [h6, hw.2]; ring
  · simp [h7, hw.2]
  · simpa [h6, inpOf] using encodeCover_getD_pos L cnt hc
  · simpa [h6, hw.2, inpOf] using encodeCover_getD_neg L cnt hc


theorem HT_pure {Pu : Prop} {c : Cmd} {S Post : Assn} {B : ℕ} {inp : OracleInput n}
    (h : Pu → HT P inp c S Post B) :
    HT P inp c (fun N R O => Pu ∧ S N R O) Post B := by
  intro off hc st hpc hst
  exact h hst.1 off hc st hpc hst.2

def Tm (s : ℕ) (v : SignedVector n) : ℕ := rsum (tf s (posMask v) (negMask v)) n
def Vd (s : ℕ) (v : SignedVector n) : Prop := rsum (bd s (posMask v) (negMask v)) n = 0

theorem Tm_lt (s : ℕ) (v : SignedVector n) : Tm s v < 2 ^ n := rsum_lt _ _

def MInv (cnt fl : ℕ) (M : ℝ) : Prop :=
  (fl = 0 ∧ ∀ j < cnt, Vd 0 L[j]! → Tm 0 L[j]! = 0) ∨
  (fl = 1 ∧ (∃ B, B ∈ adjacentBundles V ∅ ∧ B ≠ ∅ ∧ f B = M) ∧
    ∀ j < cnt, Vd 0 L[j]! → Tm 0 L[j]! ≠ 0 → f (bundleOfMask n (Tm 0 L[j]!)) ≤ M)

theorem bundleOfMask_zero : bundleOfMask n 0 = ∅ := by
  ext i; simp [bundleOfMask]

theorem mem_X (hV : ∀ v ∈ V, IsTernary v) (v : SignedVector n) (hv : v ∈ V) (hval : Vd 0 v)
    (hT : Tm 0 v ≠ 0) :
    bundleOfMask n (Tm 0 v) ∈ adjacentBundles V ∅ ∧ bundleOfMask n (Tm 0 v) ≠ ∅ := by
  refine ⟨Or.inr ?_, ?_⟩
  · have := diff_of_valid 0 (by positivity) v (hV v hv) hval
    rw [bundleOfMask_zero] at this
    unfold Tm; rw [this]; exact hv
  · rw [Ne, bundleOfMask_eq_empty (Tm_lt 0 v)]; exact hT

theorem MInv_step (hV : ∀ v ∈ V, IsTernary v) (cnt fl : ℕ) (M : ℝ) (hm : MInv V f L cnt fl M)
    (hv : L[cnt]! ∈ V) (fl' : ℕ) (M' : ℝ)
    (hcase : (¬ Vd 0 L[cnt]! ∧ fl' = fl ∧ M' = M) ∨
      (Vd 0 L[cnt]! ∧ Tm 0 L[cnt]! = 0 ∧ fl' = fl ∧ M' = M) ∨
      (Vd 0 L[cnt]! ∧ Tm 0 L[cnt]! ≠ 0 ∧ fl' = 1 ∧
        ((fl = 0 ∧ M' = f (bundleOfMask n (Tm 0 L[cnt]!))) ∨
         (fl ≠ 0 ∧ M < f (bundleOfMask n (Tm 0 L[cnt]!)) ∧
            M' = f (bundleOfMask n (Tm 0 L[cnt]!))) ∨
         (fl ≠ 0 ∧ ¬ M < f (bundleOfMask n (Tm 0 L[cnt]!)) ∧ M' = M)))) :
    MInv V f L (cnt + 1) fl' M' := by
  have hj : ∀ j, j < cnt + 1 → j < cnt ∨ j = cnt := fun j hj => by omega
  rcases hcase with ⟨hnv, rfl, rfl⟩ | ⟨hval, hz, rfl, rfl⟩ | ⟨hval, hz, rfl, hc⟩
  · rcases hm with ⟨h0, h⟩ | ⟨h1, hB, h⟩
    · refine Or.inl ⟨h0, fun j hjc hvj => ?_⟩
      rcases hj j hjc with hjc | rfl
      · exact h j hjc hvj
      · exact absurd hvj hnv
    · refine Or.inr ⟨h1, hB, fun j hjc hvj hT => ?_⟩
      rcases hj j hjc with hjc | rfl
      · exact h j hjc hvj hT
      · exact absurd hvj hnv
  · rcases hm with ⟨h0, h⟩ | ⟨h1, hB, h⟩
    · refine Or.inl ⟨h0, fun j hjc hvj => ?_⟩
      rcases hj j hjc with hjc | rfl
      · exact h j hjc hvj
      · exact hz
    · refine Or.inr ⟨h1, hB, fun j hjc hvj hT => ?_⟩
      rcases hj j hjc with hjc | rfl
      · exact h j hjc hvj hT
      · exact absurd hz hT
  · have hX := mem_X V hV _ hv hval hz
    rcases hc with ⟨rfl, rfl⟩ | ⟨hne, hlt, rfl⟩ | ⟨hne, hlt, rfl⟩
    · rcases hm with ⟨_, h⟩ | ⟨h1, _, _⟩
      · refine Or.inr ⟨rfl, ⟨_, hX.1, hX.2, rfl⟩, fun j hjc hvj hT => ?_⟩
        rcases hj j hjc with hjc | rfl
        · exact absurd (h j hjc hvj) hT
        · exact le_rfl
      · omega
    · rcases hm with ⟨h0, _⟩ | ⟨_, _, h⟩
      · exact absurd h0 hne
      · refine Or.inr ⟨rfl, ⟨_, hX.1, hX.2, rfl⟩, fun j hjc hvj hT => ?_⟩
        rcases hj j hjc with hjc | rfl
        · exact le_trans (h j hjc hvj hT) hlt.le
        · exact le_rfl
    · rcases hm with ⟨h0, _⟩ | ⟨_, hB, h⟩
      · exact absurd h0 hne
      · refine Or.inr ⟨rfl, hB, fun j hjc hvj hT => ?_⟩
        rcases hj j hjc with hjc | rfl
        · exact h j hjc hvj hT
        · exact not_lt.mp hlt

def mupd : Cmd :=
  ifz 18 .skip (ifz 17 (ifz 24 (.ifR 0 4 (line [.realAdd 0 4 6]) .skip)
    (line [.realAdd 0 4 6, .natConst 24 1])) .skip)

theorem HT_mupd (hV : ∀ v ∈ V, IsTernary v) {Q0 : Assn} (hQ : Stable Q0 [24])
    (hQR : StableR Q0 [0]) (hwf : ∀ N R O, Q0 N R O → WF N) (cnt fl : ℕ) (M : ℝ)
    (hm : MInv V f L cnt fl M) (hv : L[cnt]! ∈ V) {inp : OracleInput n} :
    HT P inp mupd (fun N R O => Q0 N R O ∧ N 24 = fl ∧ R 0 = M ∧ R 6 = 0 ∧
        N 17 = Tm 0 L[cnt]! ∧ N 18 = rsum (bd 0 (posMask L[cnt]!) (negMask L[cnt]!)) n ∧
        R 4 = f (bundleOfMask n (Tm 0 L[cnt]!)))
      (fun N R O => Q0 N R O ∧ MInv V f L (cnt + 1) (N 24) (R 0)) 11 := by
  have hqw : ∀ N R O, (Q0 N R O ∧ MInv V f L (cnt + 1) (N 24) (R 0)) → WF N :=
    fun N R O h => hwf _ _ _ h.1
  have hfl : fl = 0 ∨ fl = 1 := by rcases hm with ⟨h, _⟩ | ⟨h, _⟩ <;> simp [h]
  show HT P inp (ifz 18 _ _) _ _ (0 + 9 + 2)
  apply HT_ifz (B1 := 0) (B2 := 9) (fun N R O h => hwf _ _ _ h.1) _ _ hqw
  · apply HT_skip
    rintro N R O ⟨⟨hq, h24, h0, h6, h17, h18, h4⟩, hne⟩
    refine ⟨hq, ?_⟩
    rw [h24, h0]
    exact MInv_step V f L hV cnt fl M hm hv fl M (Or.inl ⟨by unfold Vd; rw [← h18]; exact hne,
      rfl, rfl⟩)
  apply HT_ifz (B1 := 7) (B2 := 0) (fun N R O h => hwf _ _ _ h.1.1) _ _ hqw
  · apply HT_ifz (B1 := 3) (B2 := 2) (fun N R O h => hwf _ _ _ h.1.1.1) _ _ hqw
    · apply HT_ifR (B1 := 1) (B2 := 0) _ _ hqw
      · apply HT_line' _ (by simp [IsBasic]) _ le_rfl
        rintro N R O ⟨⟨⟨⟨⟨hq, h24, h0, h6, h17, h18, h4⟩, h18z⟩, h17n⟩, h24n⟩, hlt⟩
        simp only [wpL, wp, sat, Instr.exec]
        refine ⟨hQR _ _ _ 0 _ (by simp) hq, ?_⟩
        rw [h0, h4] at hlt
        have := MInv_step V f L hV cnt fl M hm hv 1 (f (bundleOfMask n (Tm 0 L[cnt]!)))
          (Or.inr (Or.inr ⟨by unfold Vd; rw [← h18]; exact h18z, by rw [← h17]; exact h17n, rfl,
            Or.inr (Or.inl ⟨by rw [← h24]; exact h24n, hlt, rfl⟩)⟩))
        have hfl1 : fl = 1 := by omega
        simpa [h24, hfl1, h4, h6] using this
      · apply HT_skip
        rintro N R O ⟨⟨⟨⟨⟨hq, h24, h0, h6, h17, h18, h4⟩, h18z⟩, h17n⟩, h24n⟩, hlt⟩
        refine ⟨hq, ?_⟩
        rw [h0, h4] at hlt
        have := MInv_step V f L hV cnt fl M hm hv 1 M
          (Or.inr (Or.inr ⟨by unfold Vd; rw [← h18]; exact h18z, by rw [← h17]; exact h17n, rfl,
            Or.inr (Or.inr ⟨by rw [← h24]; exact h24n, hlt, rfl⟩)⟩))
        have hfl1 : fl = 1 := by omega
        rw [h24, hfl1, h0]; exact this
    · apply HT_line' _ (by simp [IsBasic]) _ le_rfl
      rintro N R O ⟨⟨⟨⟨hq, h24, h0, h6, h17, h18, h4⟩, h18z⟩, h17n⟩, h24z⟩
      simp only [wpL, wp, sat, Instr.exec]
      refine ⟨hQ _ _ _ 24 _ (by simp) (hQR _ _ _ 0 _ (by simp) hq), ?_⟩
      have := MInv_step V f L hV cnt fl M hm hv 1 (f (bundleOfMask n (Tm 0 L[cnt]!)))
          (Or.inr (Or.inr ⟨by unfold Vd; rw [← h18]; exact h18z, by rw [← h17]; exact h17n, rfl,
            Or.inl ⟨by rw [← h24]; exact h24z, rfl⟩⟩))
      simpa [h4, h6] using this
  · apply HT_skip
    rintro N R O ⟨⟨⟨hq, h24, h0, h6, h17, h18, h4⟩, h18z⟩, h17z⟩
    refine ⟨hq, ?_⟩
    rw [h24, h0]
    have e1 : Vd 0 L[cnt]! := by unfold Vd; rw [← h18]; exact h18z
    have e2 : Tm 0 L[cnt]! = 0 := by rw [← h17]; exact h17z
    exact MInv_step V f L hV cnt fl M hm hv fl M (Or.inr (Or.inl ⟨e1, e2, rfl, rfl⟩))


theorem getElem!_mem (cnt : ℕ) (hc : cnt < L.length) : L[cnt]! ∈ L := by
  rw [getElem!_pos L cnt hc]; exact List.getElem_mem hc

def mpass : Cmd :=
  .seq (line [.natConst 0 0, .natConst 24 0, .natConst 7 0, .natConst 6 1])
    (.whileN 7 4 (.seq readv (.seq evalCmd mupd)))

def MBase (N : ℕ → ℕ) (R : ℕ → ℝ) : Prop :=
  WF N ∧ N 3 = n ∧ N 4 = L.length ∧ N 22 = 0 ∧ R 6 = 0

def JM (m : ℕ) : Assn := fun N R O =>
  (MBase L N R ∧ N 0 = 0) ∧ N 7 + m = L.length ∧ N 6 = 1 + 2 * N 7 ∧ MInv V f L (N 7) (N 24) (R 0)

def Bmpass (nn len : ℕ) : ℕ := 4 + (len * (5 + (Beval nn + 11) + 2) + 2)

theorem HT_mpass (hV : ∀ v ∈ V, IsTernary v) (hLV : {v | v ∈ L} = V) :
    HT P (inpOf f p L) mpass (fun N R O => MBase L N R)
      (fun N R O => ∃ m', JM V f L m' N R O ∧ ¬ N 7 < N 4) (Bmpass n L.length) := by
  have i0 : HT P (inpOf f p L) (line [.natConst 0 0, .natConst 24 0, .natConst 7 0, .natConst 6 1])
      (fun N R O => MBase L N R) (JM V f L L.length) 4 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨hw, h3, h4, h22, h6⟩
    simp only [wpL, wp, sat, Instr.exec]
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
    · exact ⟨by simp [hw.1], by simp [hw.2]⟩
    all_goals simp [h3, h4, h22, h6]
    exact Or.inl ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  have hbody : ∀ m, HT P (inpOf f p L) (.seq readv (.seq evalCmd mupd))
      (fun N R O => JM V f L m N R O ∧ N 7 < N 4)
      (fun N R O => ∃ m' < m, JM V f L m' N R O) (5 + (Beval n + 11)) := by
    intro m
    apply (HT.exists_pre (α := ℕ × ℕ × ℝ) (Pre := fun x N R O =>
      (x.1 < L.length ∧ x.1 + m = L.length ∧ MInv V f L x.1 x.2.1 x.2.2) ∧
      (MBase L N R ∧ N 0 = 0 ∧ N 24 = x.2.1 ∧ R 0 = x.2.2) ∧ N 6 = 1 + 2 * x.1 ∧ N 7 = x.1)
      ?_).conseq ?_ (fun _ _ _ h => h) le_rfl
    · rintro ⟨cnt, fl, M⟩
      apply HT_pure
      rintro ⟨hc, hcm, hm⟩
      have hv : L[cnt]! ∈ V := by rw [← hLV]; exact getElem!_mem L cnt hc
      have r := HT_readv (P := P) f p L (Q := fun N R O => MBase L N R ∧ N 0 = 0 ∧ N 24 = fl ∧
        R 0 = M) (by
          intro N R O d x hd ⟨⟨hw, h3, h4, h22, h6⟩, h0, h24, hr0⟩
          simp at hd
          rcases hd with rfl | rfl | rfl | rfl <;>
            exact ⟨⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h3], by simp [h4], by simp [h22],
              h6⟩, by simp [h0], by simp [h24], hr0⟩)
        (fun N R O h => h.1.1) cnt hc
      set pm := posMask (L[cnt]!)
      set nm := negMask (L[cnt]!)
      set QE : Assn := fun N R O => WF N ∧ N 4 = L.length ∧ N 6 = 1 + 2 * (cnt + 1) ∧
        N 7 = cnt + 1 ∧ N 24 = fl with hQE
      have hQEs : Stable QE WE := by
        intro N R O d x hd ⟨hw, h4, h6, h7, h24⟩
        simp only [WE, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h4], by simp [h6], by simp [h7],
            by simp [h24]⟩
      have hQEr : StableR QE WER := fun N R O d x _ h => h
      have e := HT_eval (P := P) (inp := inpOf f p L) hQEs hQEr (fun N R O h => h.1) 0 pm nm n 0 M
        (by positivity) (posMask_lt _) (negMask_lt _)
      set Q0 : Assn := fun N R O => (WF N ∧ N 4 = L.length ∧ N 6 = 1 + 2 * (cnt + 1) ∧
        N 7 = cnt + 1) ∧ N 0 = 0 ∧ N 3 = n ∧ N 22 = 0 ∧ R 6 = 0 with hQ0
      have hQ0s : Stable Q0 [24] := by
        intro N R O d x hd ⟨⟨hw, h4, h6, h7⟩, h0, h3, h22, hr6⟩
        simp at hd; subst hd
        exact ⟨⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h4], by simp [h6], by simp [h7]⟩,
          by simp [h0], by simp [h3], by simp [h22], hr6⟩
      have hQ0r : StableR Q0 [0] := by
        intro N R O d x hd ⟨hA, h0, h3, h22, hr6⟩
        simp at hd; subst hd
        exact ⟨hA, h0, h3, h22, by simp [hr6]⟩
      have u := HT_mupd (P := P) (inp := inpOf f p L) V f L hV hQ0s hQ0r (fun N R O h => h.1.1)
        cnt fl M hm hv
      have e' : HT P (inpOf f p L) evalCmd
          (fun N R O => (MBase L N R ∧ N 0 = 0 ∧ N 24 = fl ∧ R 0 = M) ∧
            N 6 = 1 + 2 * (cnt + 1) ∧ N 7 = cnt + 1 ∧ N 8 = pm ∧ N 9 = nm)
          (fun N R O => Q0 N R O ∧ N 24 = fl ∧ R 0 = M ∧ R 6 = 0 ∧ N 17 = Tm 0 L[cnt]! ∧
            N 18 = rsum (bd 0 (posMask L[cnt]!) (negMask L[cnt]!)) n ∧
            R 4 = f (bundleOfMask n (Tm 0 L[cnt]!))) (Beval n) := by
        apply e.conseq _ _ le_rfl
        · rintro N R O ⟨⟨⟨hw, h3, h4, h22, h6⟩, h0, h24, hr0⟩, h6', h7, h8, h9⟩
          exact ⟨⟨hw, h4, h6', h7, h24⟩, h0, h8, h9, h3, h22, hr0, h6⟩
        · rintro N R O ⟨⟨⟨hw, h4, h6', h7, h24⟩, h0, h8, h9, h3, h22, hr0, h6⟩, h17, h18, h4', h5⟩
          exact ⟨⟨⟨hw, h4, h6', h7⟩, h0, h3, h22, h6⟩, h24, hr0, h6, h17, h18, h4'⟩
      have u' : HT P (inpOf f p L) mupd
          (fun N R O => Q0 N R O ∧ N 24 = fl ∧ R 0 = M ∧ R 6 = 0 ∧ N 17 = Tm 0 L[cnt]! ∧
            N 18 = rsum (bd 0 (posMask L[cnt]!) (negMask L[cnt]!)) n ∧
            R 4 = f (bundleOfMask n (Tm 0 L[cnt]!)))
          (fun N R O => ∃ m' < m, JM V f L m' N R O) 11 := by
        apply u.conseq (fun _ _ _ h => h) _ le_rfl
        rintro N R O ⟨⟨⟨hw, h4, h6', h7⟩, h0, h3, h22, hr6⟩, hm'⟩
        refine ⟨m - 1, by omega, ⟨⟨hw, h3, h4, h22, hr6⟩, h0⟩, by omega, by rw [h6', h7], ?_⟩
        rw [h7]; exact hm'
      exact HT_seq r (HT_seq e' u')
    · rintro N R O ⟨⟨⟨hb, h0⟩, h7m, h6, hm⟩, hlt⟩
      exact ⟨⟨N 7, N 24, R 0⟩, ⟨by rw [← hb.2.2.1]; exact hlt, h7m, hm⟩, ⟨hb, h0, rfl, rfl⟩, h6, rfl⟩
  have hloop := HT_while (P := P) (inp := inpOf f p L) (a := 7) (b := 4) (J := JM V f L) hbody
    (fun m N R O h => h.1.1.1) L.length
  exact (HT_seq i0 hloop).conseq (fun _ _ _ h => h) (fun _ _ _ h => h) (by simp [Bmpass])

end
end Alg
end DemandTypeContracts


/-! # Cleaning a raw emitted pair of masks

A cover-enumerating program emits arbitrary pairs `(pm, nm)` of natural numbers; the vector they
denote is `vectorOfMasks n pm nm`, which ignores bits `≥ n` and cancels overlapping bits. The
subroutine `clean` replaces `(N 8, N 9) = (pm, nm)` by the two masks
`posMask (vectorOfMasks n pm nm)` and `negMask (vectorOfMasks n pm nm)`, so that the evaluation
subroutine of Algorithm 1 can be reused unchanged. -/

open scoped BigOperators

namespace DemandTypeContracts
namespace Alg
open RAM Bits

/-- cleaned positive / negative bits of a raw pair of masks -/
def cpos (pm nm : ℕ) (j : ℕ) : Bool := pm.testBit j && !nm.testBit j
def cneg (pm nm : ℕ) (j : ℕ) : Bool := nm.testBit j && !pm.testBit j

theorem posMask_vectorOfMasks (n pm nm : ℕ) :
    posMask (vectorOfMasks n pm nm) = rsum (cpos pm nm) n := by
  rw [posMask_eq]; unfold rsum
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' : j < n := Finset.mem_range.mp hj
  simp only [hj', dif_pos, vectorOfMasks, cpos]
  rcases Bool.eq_false_or_eq_true (pm.testBit j) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (nm.testBit j) with h2 | h2 <;> simp [h1, h2]

theorem negMask_vectorOfMasks (n pm nm : ℕ) :
    negMask (vectorOfMasks n pm nm) = rsum (cneg pm nm) n := by
  rw [negMask_eq]; unfold rsum
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have hj' : j < n := Finset.mem_range.mp hj
  simp only [hj', dif_pos, vectorOfMasks, cneg]
  rcases Bool.eq_false_or_eq_true (pm.testBit j) with h1 | h1 <;>
    rcases Bool.eq_false_or_eq_true (nm.testBit j) with h2 | h2 <;> simp [h1, h2]

theorem cpos_b2n (pm nm j w : ℕ) :
    (if 0 < b2n (pm.testBit j) - b2n (nm.testBit j) then w else 0) =
      (if cpos pm nm j then w else 0) := by
  unfold cpos; cases pm.testBit j <;> cases nm.testBit j <;> simp [b2n]

theorem cneg_b2n (pm nm j w : ℕ) :
    (if 0 < b2n (nm.testBit j) - b2n (pm.testBit j) then w else 0) =
      (if cneg pm nm j then w else 0) := by
  unfold cneg; cases pm.testBit j <;> cases nm.testBit j <;> simp [b2n]

theorem isum_empty (tb : ℕ → Bool) {lo hi : ℕ} (h : hi ≤ lo) : isum tb lo hi = 0 := by
  simp [isum, Finset.Ico_eq_empty_of_le h]

variable {P : Program} {n : ℕ} {inp : OracleInput n}

def condAddG (a b d : ℕ) : Cmd := .ifN a b (line [.natAdd d d 15]) .skip

theorem HT_condAddG (a b d : ℕ) (ha : a ≠ d) (hb : b ≠ d) {Q : Assn} (hQ : Stable Q [d])
    (hwf : ∀ N R O, Q N R O → WF N) (va vb w x : ℕ) :
    HT P inp (condAddG a b d) (fun N R O => Q N R O ∧ N a = va ∧ N b = vb ∧ N 15 = w ∧ N d = x)
      (fun N R O => Q N R O ∧ N d = x + (if va < vb then w else 0)) 3 := by
  apply (HT_ifN (B1 := 1) (B2 := 0)
    (Pre := fun N R O => Q N R O ∧ N a = va ∧ N b = vb ∧ N 15 = w ∧ N d = x)
    (Post := fun N R O => Q N R O ∧ N d = x + (if va < vb then w else 0)) ?_ ?_
    (fun N R O h => hwf _ _ _ h.1)).conseq (fun _ _ _ h => h) (fun _ _ _ h => h) (by norm_num)
  · apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨⟨hq, ha', hb', h15, hd⟩, hc⟩
    simp only [wpL, wp, sat, Instr.exec]
    refine ⟨hQ _ _ _ d _ (by simp) hq, ?_⟩
    rw [ha', hb'] at hc
    simp [h15, hd, hc]
  · apply HT_skip
    rintro N R O ⟨⟨hq, ha', hb', h15, hd⟩, hc⟩
    rw [ha', hb'] at hc
    exact ⟨hq, by simp [hd, hc]⟩

/-- registers written by `clean` -/
def WC : List ℕ := [8, 9, 14, 15, 16, 19, 20, 23, 25, 26, 27]

def cupd : Cmd :=
  .ifN 14 3 (.seq (line [.natSub 23 19 20, .natSub 25 20 19])
    (.seq (condAddG 1 23 26) (condAddG 1 25 27))) .skip

def cbody : Cmd :=
  .seq (line [.natSub 14 14 2, .natConst 15 1, .natConst 16 0, .natConst 19 0, .natConst 20 0])
    (.seq pwLoop (.seq (bitCmd 8 19) (.seq (bitCmd 9 20) cupd)))

def CInv (Q : Assn) (pm nm j : ℕ) : Assn := fun N R O =>
  Q N R O ∧ N 3 = n ∧ N 14 = j ∧ N 8 = pm % 2 ^ j ∧ N 9 = nm % 2 ^ j ∧
    N 26 = isum (cpos pm nm) j n ∧ N 27 = isum (cneg pm nm) j n

theorem HT_cupd {Q : Assn} (hQ : Stable Q WC) (hwf : ∀ N R O, Q N R O → WF N) (pm nm j : ℕ) :
    HT P inp cupd
      (fun N R O => ((Q N R O ∧ N 3 = n ∧ N 14 = j ∧ N 26 = isum (cpos pm nm) (j + 1) n ∧
        N 27 = isum (cneg pm nm) (j + 1) n) ∧ N 15 = 2 ^ j ∧ N 8 = pm % 2 ^ j ∧
        N 19 = b2n (pm.testBit j)) ∧ N 9 = nm % 2 ^ j ∧ N 20 = b2n (nm.testBit j))
      (CInv (n := n) Q pm nm j) 10 := by
  set A : Assn := fun N R O => Q N R O ∧ N 3 = n ∧ N 14 = j ∧ N 8 = pm % 2 ^ j ∧
    N 9 = nm % 2 ^ j ∧ N 15 = 2 ^ j ∧ N 19 = b2n (pm.testBit j) ∧ N 20 = b2n (nm.testBit j)
    with hA
  set Pre : Assn := fun N R O => ((Q N R O ∧ N 3 = n ∧ N 14 = j ∧
    N 26 = isum (cpos pm nm) (j + 1) n ∧ N 27 = isum (cneg pm nm) (j + 1) n) ∧ N 15 = 2 ^ j ∧
    N 8 = pm % 2 ^ j ∧ N 19 = b2n (pm.testBit j)) ∧ N 9 = nm % 2 ^ j ∧
    N 20 = b2n (nm.testBit j) with hPre
  apply HT_ifN (B1 := 8) (B2 := 0) _ _ (fun N R O h => hwf _ _ _ h.1)
  · -- j < n : add the cleaned bits
    refine (HT_pure (Pu := j < n) (S := Pre) (fun hjn => ?_)).conseq ?_ (fun _ _ _ h => h) le_rfl
    · have l1 : HT P inp (line [.natSub 23 19 20, .natSub 25 20 19]) Pre
          (fun N R O => (A N R O ∧ N 27 = isum (cneg pm nm) (j + 1) n ∧
            N 25 = b2n (nm.testBit j) - b2n (pm.testBit j)) ∧ N 1 = 0 ∧
            N 23 = b2n (pm.testBit j) - b2n (nm.testBit j) ∧ N 15 = 2 ^ j ∧
            N 26 = isum (cpos pm nm) (j + 1) n) 2 := by
        apply HT_line' _ (by simp [IsBasic]) _ le_rfl
        rintro N R O ⟨⟨⟨hq, h3, h14, h26, h27⟩, h15, h8, h19⟩, h9, h20⟩
        have hw := hwf _ _ _ hq
        simp only [wpL, wp, sat, Instr.exec]
        refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
        · exact hQ _ _ _ 25 _ (by simp [WC]) (hQ _ _ _ 23 _ (by simp [WC]) hq)
        all_goals simp [Function.update_apply, h3, h14, h26, h27, h15, h8, h19, h9, h20, hw.1]
      have c1 := HT_condAddG (P := P) (inp := inp) 1 23 26 (by decide) (by decide)
        (Q := fun N R O => A N R O ∧ N 27 = isum (cneg pm nm) (j + 1) n ∧
          N 25 = b2n (nm.testBit j) - b2n (pm.testBit j))
        (by
          intro N R O d x hd ⟨⟨hq, h3, h14, h8, h9, h15, h19, h20⟩, h27, h25⟩
          simp only [List.mem_singleton] at hd; subst hd
          exact ⟨⟨hQ _ _ _ 26 _ (by simp [WC]) hq, by simp [h3], by simp [h14], by simp [h8],
            by simp [h9], by simp [h15], by simp [h19], by simp [h20]⟩, by simp [h27],
            by simp [h25]⟩)
        (fun N R O h => hwf _ _ _ h.1.1) 0 (b2n (pm.testBit j) - b2n (nm.testBit j)) (2 ^ j)
        (isum (cpos pm nm) (j + 1) n)
      have c2 := HT_condAddG (P := P) (inp := inp) 1 25 27 (by decide) (by decide)
        (Q := fun N R O => A N R O ∧ N 26 = isum (cpos pm nm) j n)
        (by
          intro N R O d x hd ⟨⟨hq, h3, h14, h8, h9, h15, h19, h20⟩, h26⟩
          simp only [List.mem_singleton] at hd; subst hd
          exact ⟨⟨hQ _ _ _ 27 _ (by simp [WC]) hq, by simp [h3], by simp [h14], by simp [h8],
            by simp [h9], by simp [h15], by simp [h19], by simp [h20]⟩, by simp [h26]⟩)
        (fun N R O h => hwf _ _ _ h.1.1) 0 (b2n (nm.testBit j) - b2n (pm.testBit j)) (2 ^ j)
        (isum (cneg pm nm) (j + 1) n)
      have c1' := c1.conseq (fun _ _ _ h => h) (Post' := fun N R O =>
        (A N R O ∧ N 26 = isum (cpos pm nm) j n) ∧ N 1 = 0 ∧
          N 25 = b2n (nm.testBit j) - b2n (pm.testBit j) ∧ N 15 = 2 ^ j ∧
          N 27 = isum (cneg pm nm) (j + 1) n) (by
        rintro N R O ⟨⟨hA', h27, h25⟩, h26⟩
        have hw := hwf _ _ _ hA'.1
        refine ⟨⟨hA', ?_⟩, hw.1, h25, hA'.2.2.2.2.2.1, h27⟩
        rw [h26, cpos_b2n, isum_step _ hjn]; omega) le_rfl
      have c2' := c2.conseq (fun _ _ _ h => h) (Post' := CInv (n := n) Q pm nm j) (by
        rintro N R O ⟨⟨⟨hq, h3, h14, h8, h9, h15, h19, h20⟩, h26⟩, h27⟩
        refine ⟨hq, h3, h14, h8, h9, h26, ?_⟩
        rw [h27, cneg_b2n, isum_step _ hjn]; omega) le_rfl
      exact (HT_seq l1 (HT_seq c1' c2')).conseq (fun _ _ _ h => h) (fun _ _ _ h => h)
        (by norm_num)
    · rintro N R O ⟨h, hlt⟩
      obtain ⟨⟨⟨_, h3, h14, _, _⟩, _, _, _⟩, _, _⟩ := id h
      exact ⟨by rw [h3, h14] at hlt; exact hlt, h⟩
  · -- j ≥ n : bits above `n` are dropped
    apply HT_skip
    rintro N R O ⟨⟨⟨⟨hq, h3, h14, h26, h27⟩, h15, h8, h19⟩, h9, h20⟩, hlt⟩
    rw [h3, h14] at hlt
    refine ⟨hq, h3, h14, h8, h9, ?_, ?_⟩
    · rw [h26, isum_empty _ (by omega), isum_empty _ (by omega)]
    · rw [h27, isum_empty _ (by omega), isum_empty _ (by omega)]

theorem HT_cbody {Q : Assn} (hQ : Stable Q WC) (hwf : ∀ N R O, Q N R O → WF N) (pm nm j : ℕ) :
    HT P inp cbody (CInv (n := n) Q pm nm (j + 1)) (CInv (n := n) Q pm nm j) (4 * j + 25) := by
  set QB : Assn := fun N R O => Q N R O ∧ N 3 = n ∧ N 14 = j ∧
    N 26 = isum (cpos pm nm) (j + 1) n ∧ N 27 = isum (cneg pm nm) (j + 1) n with hQBdef
  have hQB : ∀ W : List ℕ, (∀ d ∈ W, d ∈ WC ∧ d ≠ 3 ∧ d ≠ 14 ∧ d ≠ 26 ∧ d ≠ 27) →
      Stable QB W := by
    intro W hW N R O d x hd ⟨hq, h3, h14, h26, h27⟩
    obtain ⟨hc, a, b, c, e⟩ := hW d hd
    exact ⟨hQ _ _ _ _ _ hc hq, by rw [Function.update_of_ne (Ne.symm a)]; exact h3,
      by rw [Function.update_of_ne (Ne.symm b)]; exact h14,
      by rw [Function.update_of_ne (Ne.symm c)]; exact h26,
      by rw [Function.update_of_ne (Ne.symm e)]; exact h27⟩
  have hQBwf : ∀ N R O, QB N R O → WF N := fun N R O h => hwf _ _ _ h.1
  -- step 0: prepare
  set Q1 : Assn := fun N R O => (((QB N R O ∧ N 8 = pm % 2 ^ (j + 1)) ∧ N 9 = nm % 2 ^ (j + 1)) ∧
    N 19 = 0) ∧ N 20 = 0 with hQ1
  have l0 : HT P inp
      (line [.natSub 14 14 2, .natConst 15 1, .natConst 16 0, .natConst 19 0, .natConst 20 0])
      (CInv (n := n) Q pm nm (j + 1))
      (fun N R O => Q1 N R O ∧ N 14 = j ∧ N 15 = 1 ∧ N 16 = 0) 5 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨hq, h3, h14, h8, h9, h26, h27⟩
    have hw := hwf _ _ _ hq
    simp only [wpL, wp, sat, Instr.exec]
    refine ⟨⟨⟨⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
    · repeat' apply hQ _ _ _ _ _ (by simp [WC])
      exact hq
    all_goals simp [h3, h14, h26, h27, h8, h9, hw.2]
  have hQ1s : Stable Q1 [15, 16] :=
    Stable.and (Stable.and (Stable.and (Stable.and (hQB _ (by simp [WC]))
      (Stable.reg 8 (by decide) (· = pm % 2 ^ (j + 1))))
      (Stable.reg 9 (by decide) (· = nm % 2 ^ (j + 1)))) (Stable.reg 19 (by decide) (· = 0)))
      (Stable.reg 20 (by decide) (· = 0))
  have l1 := HT_pwLoop (P := P) (inp := inp) hQ1s (fun N R O h => hQBwf _ _ _ h.1.1.1.1) j
  -- extract the bit of pm
  have l2 := HT_bit (P := P) (inp := inp) 8 19 (by decide) (by decide) (by decide)
    (Q := fun N R O => ((QB N R O ∧ N 9 = nm % 2 ^ (j + 1)) ∧ N 20 = 0) ∧ N 15 = 2 ^ j)
    (Stable.and (Stable.and (Stable.and (hQB _ (by simp [WC]))
      (Stable.reg 9 (by decide) (· = nm % 2 ^ (j + 1)))) (Stable.reg 20 (by decide) (· = 0)))
      (Stable.reg 15 (by decide) (· = 2 ^ j)))
    (fun N R O h => hQBwf _ _ _ h.1.1.1) pm j
  have l3 := HT_bit (P := P) (inp := inp) 9 20 (by decide) (by decide) (by decide)
    (Q := fun N R O => ((QB N R O ∧ N 15 = 2 ^ j) ∧ N 8 = pm % 2 ^ j) ∧
      N 19 = b2n (pm.testBit j))
    (Stable.and (Stable.and (Stable.and (hQB _ (by simp [WC]))
      (Stable.reg 15 (by decide) (· = 2 ^ j))) (Stable.reg 8 (by decide) (· = pm % 2 ^ j)))
      (Stable.reg 19 (by decide) (· = b2n (pm.testBit j))))
    (fun N R O h => hQBwf _ _ _ h.1.1.1) nm j
  have l4 := HT_cupd (P := P) (inp := inp) (n := n) hQ hwf pm nm j
  have l1' := l1.conseq (fun _ _ _ h => h) (Post' := fun N R O =>
    (((QB N R O ∧ N 9 = nm % 2 ^ (j + 1)) ∧ N 20 = 0) ∧ N 15 = 2 ^ j) ∧
      N 8 = pm % 2 ^ (j + 1) ∧ N 15 = 2 ^ j ∧ N 19 = 0) (by
    rintro N R O ⟨⟨⟨⟨⟨hqb, h8⟩, h9⟩, h19⟩, h20⟩, h15⟩
    exact ⟨⟨⟨⟨hqb, h9⟩, h20⟩, h15⟩, h8, h15, h19⟩) le_rfl
  have l2' := l2.conseq (fun _ _ _ h => h) (Post' := fun N R O =>
    (((QB N R O ∧ N 15 = 2 ^ j) ∧ N 8 = pm % 2 ^ j) ∧ N 19 = b2n (pm.testBit j)) ∧
      N 9 = nm % 2 ^ (j + 1) ∧ N 15 = 2 ^ j ∧ N 20 = 0) (by
    rintro N R O ⟨⟨⟨⟨hqb, h9⟩, h20⟩, h15⟩, h8, h19⟩
    exact ⟨⟨⟨⟨hqb, h15⟩, h8⟩, h19⟩, h9, h15, h20⟩) le_rfl
  have l3' := l3.conseq (fun _ _ _ h => h) (Post' := fun N R O =>
    ((QB N R O ∧ N 15 = 2 ^ j ∧ N 8 = pm % 2 ^ j ∧ N 19 = b2n (pm.testBit j)) ∧
      N 9 = nm % 2 ^ j ∧ N 20 = b2n (nm.testBit j))) (by
    rintro N R O ⟨⟨⟨⟨hqb, h15⟩, h8⟩, h19⟩, h9, h20⟩
    exact ⟨⟨hqb, h15, h8, h19⟩, h9, h20⟩) le_rfl
  exact (HT_seq l0 (HT_seq l1' (HT_seq l2' (HT_seq l3' l4)))).conseq (fun _ _ _ h => h)
    (fun _ _ _ h => h) (by omega)

def cloop : Cmd := .whileN 1 14 cbody

theorem HT_cloop {Q : Assn} (hQ : Stable Q WC) (hwf : ∀ N R O, Q N R O → WF N) (pm nm K : ℕ)
    (m : ℕ) (hm : m ≤ K) :
    HT P inp cloop (CInv (n := n) Q pm nm m) (CInv (n := n) Q pm nm 0)
      (m * (4 * K + 25 + 2) + 2) := by
  have hbody : ∀ m, HT P inp cbody
      (fun N R O => (CInv (n := n) Q pm nm m N R O ∧ m ≤ K) ∧ N 1 < N 14)
      (fun N R O => ∃ m' < m, CInv (n := n) Q pm nm m' N R O ∧ m' ≤ K) (4 * K + 25) := by
    intro m
    rcases m with _ | j
    · apply HT_false
      rintro N R O ⟨⟨⟨hq, _, h14, _⟩, _⟩, hlt⟩
      have := (hwf _ _ _ hq).1; omega
    · refine (HT_pure (Pu := j + 1 ≤ K) (S := CInv (n := n) Q pm nm (j + 1)) (fun hjK => ?_)).conseq
        (fun N R O h => ⟨h.1.2, h.1.1⟩) (fun _ _ _ h => h) le_rfl
      exact (HT_cbody hQ hwf pm nm j).conseq (fun _ _ _ h => h)
        (fun N R O h => ⟨j, by omega, h, by omega⟩) (by omega)
  have := HT_while (P := P) (inp := inp) (a := 1) (b := 14)
    (J := fun m N R O => CInv (n := n) Q pm nm m N R O ∧ m ≤ K) hbody
    (fun m N R O h => hwf _ _ _ h.1.1) m
  apply this.conseq (fun N R O h => ⟨h, hm⟩) _ le_rfl
  rintro N R O ⟨m', ⟨⟨hq, h3, h14, h8, h9, h26, h27⟩, _⟩, hlt⟩
  have := (hwf _ _ _ hq).1
  have hm0 : m' = 0 := by omega
  subst hm0
  exact ⟨hq, h3, h14, h8, h9, h26, h27⟩

def dbl : Cmd := .whileN 15 25 (line [.natAdd 15 15 15, .natAdd 14 14 2])

def clean : Cmd :=
  .seq (line [.natAdd 25 8 9, .natAdd 25 25 2, .natAdd 14 3 1, .natConst 15 1, .natConst 16 0])
    (.seq pwLoop (.seq dbl (.seq (line [.natConst 26 0, .natConst 27 0])
      (.seq cloop (line [.natAdd 8 26 1, .natAdd 9 27 1])))))

def Bclean (K : ℕ) : ℕ := K * (4 * K + 35) + 15

theorem HT_clean {Q : Assn} (hQ : Stable Q WC) (hwf : ∀ N R O, Q N R O → WF N) (pm nm K : ℕ)
    (hK : pm + nm < 2 ^ K) (hnK : n ≤ K) :
    HT P inp clean (fun N R O => Q N R O ∧ N 3 = n ∧ N 8 = pm ∧ N 9 = nm)
      (fun N R O => Q N R O ∧ N 3 = n ∧ N 8 = posMask (vectorOfMasks n pm nm) ∧
        N 9 = negMask (vectorOfMasks n pm nm)) (Bclean K) := by
  have hSK : Nat.size (pm + nm) ≤ K := Nat.size_le.mpr hK
  set QD : Assn := fun N R O => Q N R O ∧ N 3 = n ∧ N 8 = pm ∧ N 9 = nm ∧ N 25 = pm + nm + 1
    with hQD
  have hQD : ∀ W : List ℕ, (∀ d ∈ W, d ∈ WC ∧ d ≠ 3 ∧ d ≠ 8 ∧ d ≠ 9 ∧ d ≠ 25) →
      Stable QD W := by
    intro W hW N R O d x hd ⟨hq, h3, h8, h9, h25⟩
    obtain ⟨hc, a, b, c, e⟩ := hW d hd
    exact ⟨hQ _ _ _ _ _ hc hq, by rw [Function.update_of_ne (Ne.symm a)]; exact h3,
      by rw [Function.update_of_ne (Ne.symm b)]; exact h8,
      by rw [Function.update_of_ne (Ne.symm c)]; exact h9,
      by rw [Function.update_of_ne (Ne.symm e)]; exact h25⟩
  have hQDwf : ∀ N R O, QD N R O → WF N := fun N R O h => hwf _ _ _ h.1
  have l0 : HT P inp
      (line [.natAdd 25 8 9, .natAdd 25 25 2, .natAdd 14 3 1, .natConst 15 1, .natConst 16 0])
      (fun N R O => Q N R O ∧ N 3 = n ∧ N 8 = pm ∧ N 9 = nm)
      (fun N R O => (QD N R O ∧ N 14 = n) ∧ N 14 = n ∧ N 15 = 1 ∧ N 16 = 0) 5 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨hq, h3, h8, h9⟩
    have hw := hwf _ _ _ hq
    simp only [wpL, wp, sat, Instr.exec]
    refine ⟨⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
    · repeat' apply hQ _ _ _ _ _ (by simp [WC])
      exact hq
    all_goals simp [h3, h8, h9, hw.1, hw.2]
  have l1 := HT_pwLoop (P := P) (inp := inp)
    (Q := fun N R O => QD N R O ∧ N 14 = n)
    (Stable.and (hQD _ (by simp [WC])) (Stable.reg 14 (by decide) (· = n)))
    (fun N R O h => hQDwf _ _ _ h.1) n
  -- doubling until `2 ^ h > pm + nm`
  set S := Nat.size (pm + nm) with hS
  set J1 : ℕ → Assn := fun m N R O => QD N R O ∧ ∃ h, N 14 = h ∧ N 15 = 2 ^ h ∧ n ≤ h ∧
    h ≤ K ∧ m + h = max n S with hJ1
  have hb1 : ∀ m, HT P inp (line [.natAdd 15 15 15, .natAdd 14 14 2])
      (fun N R O => J1 m N R O ∧ N 15 < N 25) (fun N R O => ∃ m' < m, J1 m' N R O) 2 := by
    intro m
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨⟨hqd, h, h14, h15, hnh, hhK, hm⟩, hlt⟩
    obtain ⟨hq, h3, h8, h9, h25⟩ := hqd
    have hw := hwf _ _ _ hq
    rw [h15, h25] at hlt
    have hhS : h < S := Nat.lt_size.mpr (by omega)
    simp only [wpL, wp, sat, Instr.exec]
    refine ⟨m - 1, by omega, ⟨?_, by simp [h3], by simp [h8], by simp [h9], by simp [h25]⟩,
      h + 1, by simp [h14, hw.2], by simp [h15, pow_succ]; ring, by omega, by omega, by omega⟩
    exact hQ _ _ _ 14 _ (by simp [WC]) (hQ _ _ _ 15 _ (by simp [WC]) hq)
  have l2 := HT_while (P := P) (inp := inp) (a := 15) (b := 25) (J := J1) hb1
    (fun m N R O h => hQDwf _ _ _ h.1) (max n S - n)
  -- start the cleaning loop at the bit length
  have l3 : HT P inp (line [.natConst 26 0, .natConst 27 0])
      (fun N R O => ∃ m', J1 m' N R O ∧ ¬ N 15 < N 25)
      (fun N R O => ∃ h, h ≤ K ∧ CInv (n := n) Q pm nm h N R O) 2 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨m', ⟨⟨hq, h3, h8, h9, h25⟩, h, h14, h15, hnh, hhK, hm⟩, hlt⟩
    rw [h15, h25] at hlt
    simp only [wpL, wp, sat, Instr.exec]
    refine ⟨h, hhK, ?_, by simp [h3], by simp [h14], ?_, ?_, ?_, ?_⟩
    · exact hQ _ _ _ 27 _ (by simp [WC]) (hQ _ _ _ 26 _ (by simp [WC]) hq)
    · simp [h8]; exact (Nat.mod_eq_of_lt (by omega)).symm
    · simp [h9]; exact (Nat.mod_eq_of_lt (by omega)).symm
    · simp [isum_empty _ hnh]
    · simp [isum_empty _ hnh]
  have l4 : HT P inp cloop (fun N R O => ∃ h, h ≤ K ∧ CInv (n := n) Q pm nm h N R O)
      (CInv (n := n) Q pm nm 0) (K * (4 * K + 25 + 2) + 2) := by
    apply HT.exists_pre
    intro h
    apply HT_pure
    intro hhK
    exact (HT_cloop hQ hwf pm nm K h hhK).conseq (fun _ _ _ h => h) (fun _ _ _ h => h)
      (by nlinarith)
  have l5 : HT P inp (line [.natAdd 8 26 1, .natAdd 9 27 1]) (CInv (n := n) Q pm nm 0)
      (fun N R O => Q N R O ∧ N 3 = n ∧ N 8 = posMask (vectorOfMasks n pm nm) ∧
        N 9 = negMask (vectorOfMasks n pm nm)) 2 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨hq, h3, h14, h8, h9, h26, h27⟩
    have hw := hwf _ _ _ hq
    simp only [wpL, wp, sat, Instr.exec]
    refine ⟨hQ _ _ _ 9 _ (by simp [WC]) (hQ _ _ _ 8 _ (by simp [WC]) hq), by simp [h3], ?_, ?_⟩
    · simp [h26, hw.1, posMask_vectorOfMasks, isum_zero]
    · simp [h27, hw.1, negMask_vectorOfMasks, isum_zero]
  have l1' := l1.conseq (fun _ _ _ h => h) (Post' := J1 (max n S - n)) (by
    rintro N R O ⟨⟨hqd, h14⟩, h15⟩
    exact ⟨hqd, n, h14, h15, le_rfl, hnK, by omega⟩) le_rfl
  exact (HT_seq l0 (HT_seq l1' (HT_seq l2 (HT_seq l3 (HT_seq l4 l5))))).conseq
    (fun _ _ _ h => h) (fun _ _ _ h => h) (by
      simp only [Bclean]
      have : max n S - n ≤ K := by omega
      nlinarith)

end Alg
end DemandTypeContracts


open scoped BigOperators

namespace DemandTypeContracts
namespace Alg
open RAM Bits

section
variable {n : ℕ} (V : Cover n) (f : Valuation n) (p : Price n) (L : List (SignedVector n))
variable {P : Program}

/-- data invariant of the scan of stage `k` (computing `S_{k}` from `S_{k-1}` = mask `s`) -/
def SInv (Mv : ℝ) (s k cnt best : ℕ) (bu : ℝ) : Prop :=
  best < 2 ^ n ∧ bundleOfMask n best ∈ adjacentBundles V (bundleOfMask n s) ∧
    bu = buyerUtility f (stagedPrice p Mv k) (bundleOfMask n best) ∧
    buyerUtility f (stagedPrice p Mv k) (bundleOfMask n s) ≤ bu ∧
    ∀ j < cnt, Vd s L[j]! →
      buyerUtility f (stagedPrice p Mv k) (bundleOfMask n (Tm s L[j]!)) ≤ bu

theorem SInv_step (hV : ∀ v ∈ V, IsTernary v) (Mv : ℝ) (s k cnt best : ℕ) (bu : ℝ)
    (hs : s < 2 ^ n) (h : SInv V f p L Mv s k cnt best bu) (hv : L[cnt]! ∈ V)
    (best' : ℕ) (bu' : ℝ)
    (hcase : (¬ Vd s L[cnt]! ∧ best' = best ∧ bu' = bu) ∨
      (Vd s L[cnt]! ∧ bu < buyerUtility f (stagedPrice p Mv k) (bundleOfMask n (Tm s L[cnt]!)) ∧
        best' = Tm s L[cnt]! ∧
        bu' = buyerUtility f (stagedPrice p Mv k) (bundleOfMask n (Tm s L[cnt]!))) ∨
      (Vd s L[cnt]! ∧ ¬ bu < buyerUtility f (stagedPrice p Mv k) (bundleOfMask n (Tm s L[cnt]!)) ∧
        best' = best ∧ bu' = bu)) :
    SInv V f p L Mv s k (cnt + 1) best' bu' := by
  obtain ⟨hb, hadj, hbu, hS, hall⟩ := h
  have hj : ∀ j, j < cnt + 1 → j < cnt ∨ j = cnt := fun j hj => by omega
  rcases hcase with ⟨hnv, rfl, rfl⟩ | ⟨hval, hlt, rfl, rfl⟩ | ⟨hval, hlt, rfl, rfl⟩
  · refine ⟨hb, hadj, hbu, hS, fun j hjc hvj => ?_⟩
    rcases hj j hjc with hjc | rfl
    · exact hall j hjc hvj
    · exact absurd hvj hnv
  · refine ⟨Tm_lt _ _, Or.inr ?_, rfl, le_trans hS hlt.le, fun j hjc hvj => ?_⟩
    · have := diff_of_valid s hs _ (hV _ hv) hval
      unfold Tm; rw [this]; exact hv
    · rcases hj j hjc with hjc | rfl
      · exact le_trans (hall j hjc hvj) hlt.le
      · exact le_rfl
  · refine ⟨hb, hadj, hbu, hS, fun j hjc hvj => ?_⟩
    rcases hj j hjc with hjc | rfl
    · exact hall j hjc hvj
    · exact not_lt.mp hlt

def supd : Cmd := ifz 18 .skip (.ifR 1 5 (line [.natAdd 10 17 1, .realAdd 1 5 6]) .skip)

theorem HT_supd (hV : ∀ v ∈ V, IsTernary v) {Q0 : Assn} (hQ : Stable Q0 [10])
    (hQR : StableR Q0 [1]) (hwf : ∀ N R O, Q0 N R O → WF N) (Mv : ℝ) (s k cnt best : ℕ)
    (bu : ℝ) (hs : s < 2 ^ n) (h : SInv V f p L Mv s k cnt best bu) (hv : L[cnt]! ∈ V)
    {inp : OracleInput n} :
    HT P inp supd (fun N R O => Q0 N R O ∧ N 10 = best ∧ R 1 = bu ∧ R 6 = 0 ∧
        N 17 = Tm s L[cnt]! ∧ N 18 = rsum (bd s (posMask L[cnt]!) (negMask L[cnt]!)) n ∧
        R 5 = buyerUtility f (stagedPrice p Mv k) (bundleOfMask n (Tm s L[cnt]!)))
      (fun N R O => Q0 N R O ∧ SInv V f p L Mv s k (cnt + 1) (N 10) (R 1)) 6 := by
  have hqw : ∀ N R O, (Q0 N R O ∧ SInv V f p L Mv s k (cnt + 1) (N 10) (R 1)) → WF N :=
    fun N R O h => hwf _ _ _ h.1
  show HT P inp (ifz 18 _ _) _ _ (0 + 4 + 2)
  apply HT_ifz (B1 := 0) (B2 := 4) (fun N R O h => hwf _ _ _ h.1) _ _ hqw
  · apply HT_skip
    rintro N R O ⟨⟨hq, h10, h1, h6, h17, h18, h5⟩, hne⟩
    refine ⟨hq, ?_⟩
    have e1 : ¬ Vd s L[cnt]! := by unfold Vd; rw [← h18]; exact hne
    rw [h10, h1]
    exact SInv_step V f p L hV Mv s k cnt best bu hs h hv best bu (Or.inl ⟨e1, rfl, rfl⟩)
  · apply HT_ifR (B1 := 2) (B2 := 0) _ _ hqw
    · apply HT_line' _ (by simp [IsBasic]) _ le_rfl
      rintro N R O ⟨⟨⟨hq, h10, h1, h6, h17, h18, h5⟩, h18z⟩, hlt⟩
      have hw := hwf _ _ _ hq
      simp only [wpL, wp, sat, Instr.exec]
      refine ⟨hQR _ _ _ 1 _ (by simp) (hQ _ _ _ 10 _ (by simp) hq), ?_⟩
      have e1 : Vd s L[cnt]! := by unfold Vd; rw [← h18]; exact h18z
      rw [h1, h5] at hlt
      have := SInv_step V f p L hV Mv s k cnt best bu hs h hv _ _
        (Or.inr (Or.inl ⟨e1, hlt, rfl, rfl⟩))
      simpa [h17, h5, h6, hw.1] using this
    · apply HT_skip
      rintro N R O ⟨⟨⟨hq, h10, h1, h6, h17, h18, h5⟩, h18z⟩, hlt⟩
      refine ⟨hq, ?_⟩
      have e1 : Vd s L[cnt]! := by unfold Vd; rw [← h18]; exact h18z
      rw [h1, h5] at hlt
      rw [h10, h1]
      exact SInv_step V f p L hV Mv s k cnt best bu hs h hv _ _
        (Or.inr (Or.inr ⟨e1, hlt, rfl, rfl⟩))


def scan : Cmd := .whileN 7 4 (.seq readv (.seq evalCmd supd))

def SB (Mv : ℝ) (s i : ℕ) (N : ℕ → ℕ) (R : ℕ → ℝ) : Prop :=
  WF N ∧ N 3 = n ∧ N 4 = L.length ∧ R 0 = Mv ∧ R 6 = 0 ∧ N 0 = s ∧ N 5 = i ∧ N 22 = i + 1

def JC (Mv : ℝ) (s i : ℕ) (m : ℕ) : Assn := fun N R O =>
  SB L Mv s i N R ∧ N 7 + m = L.length ∧ N 6 = 1 + 2 * N 7 ∧
    SInv V f p L Mv s (i + 1) (N 7) (N 10) (R 1)

theorem util_eval (Mv : ℝ) (k s pm nm : ℕ) (r4 r5 : ℝ)
    (h4 : r4 = (inpOf f p L).oracle (bundleOfMask n (rsum (tf s pm nm) n)))
    (h5 : r5 = r4 - csum (tf s pm nm) (pr (inpOf f p L).reals Mv k) 0 n) :
    r5 = buyerUtility f (stagedPrice p Mv k) (bundleOfMask n (rsum (tf s pm nm) n)) := by
  rw [h5, h4]
  simp only [inpOf, buyerUtility]
  rw [csum_eq_cost]

theorem HT_scan (hV : ∀ v ∈ V, IsTernary v) (hLV : {v | v ∈ L} = V) (Mv : ℝ) (s i : ℕ)
    (hs : s < 2 ^ n) :
    ∀ m, HT P (inpOf f p L) scan (JC V f p L Mv s i m)
      (fun N R O => ∃ m', JC V f p L Mv s i m' N R O ∧ ¬ N 7 < N 4)
      (m * (5 + (Beval n + 6) + 2) + 2) := by
  have hbody : ∀ m, HT P (inpOf f p L) (.seq readv (.seq evalCmd supd))
      (fun N R O => JC V f p L Mv s i m N R O ∧ N 7 < N 4)
      (fun N R O => ∃ m' < m, JC V f p L Mv s i m' N R O) (5 + (Beval n + 6)) := by
    intro m
    apply (HT.exists_pre (α := ℕ × ℕ × ℝ) (Pre := fun x N R O =>
      (x.1 < L.length ∧ x.1 + m = L.length ∧ SInv V f p L Mv s (i + 1) x.1 x.2.1 x.2.2) ∧
      (SB L Mv s i N R ∧ N 10 = x.2.1 ∧ R 1 = x.2.2) ∧ N 6 = 1 + 2 * x.1 ∧ N 7 = x.1)
      ?_).conseq ?_ (fun _ _ _ h => h) le_rfl
    · rintro ⟨cnt, best, bu⟩
      apply HT_pure
      rintro ⟨hc, hcm, hm⟩
      have hv : L[cnt]! ∈ V := by rw [← hLV]; exact getElem!_mem L cnt hc
      have r := HT_readv (P := P) f p L (Q := fun N R O => SB L Mv s i N R ∧ N 10 = best ∧
        R 1 = bu) (by
          intro N R O d x hd ⟨⟨hw, h3, h4, h0, h6, hs0, h5, h22⟩, h10, h1⟩
          simp at hd
          rcases hd with rfl | rfl | rfl | rfl <;>
            exact ⟨⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h3], by simp [h4], h0, h6,
              by simp [hs0], by simp [h5], by simp [h22]⟩, by simp [h10], h1⟩)
        (fun N R O h => h.1.1) cnt hc
      set pm := posMask (L[cnt]!)
      set nm := negMask (L[cnt]!)
      set QE : Assn := fun N R O => WF N ∧ N 4 = L.length ∧ N 6 = 1 + 2 * (cnt + 1) ∧
        N 7 = cnt + 1 ∧ N 5 = i ∧ N 10 = best ∧ R 1 = bu with hQE
      have hQEs : Stable QE WE := by
        intro N R O d x hd ⟨hw, h4, h6, h7, h5, h10, h1⟩
        simp only [WE, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact ⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h4], by simp [h6], by simp [h7],
            by simp [h5], by simp [h10], h1⟩
      have hQEr : StableR QE WER := by
        intro N R O d x hd ⟨hw, h4, h6, h7, h5, h10, h1⟩
        simp only [WER, List.mem_cons, List.not_mem_nil, or_false] at hd
        rcases hd with rfl | rfl | rfl | rfl <;> exact ⟨hw, h4, h6, h7, h5, h10, by simp [h1]⟩
      have e := HT_eval (P := P) (inp := inpOf f p L) hQEs hQEr (fun N R O h => h.1) s pm nm n
        (i + 1) Mv hs (posMask_lt _) (negMask_lt _)
      set Q0 : Assn := fun N R O => (WF N ∧ N 4 = L.length ∧ N 6 = 1 + 2 * (cnt + 1) ∧
        N 7 = cnt + 1) ∧ N 0 = s ∧ N 3 = n ∧ N 22 = i + 1 ∧ N 5 = i ∧ R 0 = Mv ∧ R 6 = 0 with hQ0
      have hQ0s : Stable Q0 [10] := by
        intro N R O d x hd ⟨⟨hw, h4, h6, h7⟩, h0, h3, h22, h5, hr⟩
        simp at hd; subst hd
        exact ⟨⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h4], by simp [h6], by simp [h7]⟩,
          by simp [h0], by simp [h3], by simp [h22], by simp [h5], hr⟩
      have hQ0r : StableR Q0 [1] := by
        intro N R O d x hd ⟨hA, h0, h3, h22, h5, hr0, hr6⟩
        simp at hd; subst hd
        exact ⟨hA, h0, h3, h22, h5, by simp [hr0], by simp [hr6]⟩
      have u := HT_supd (P := P) (inp := inpOf f p L) V f p L hV hQ0s hQ0r (fun N R O h => h.1.1)
        Mv s (i + 1) cnt best bu hs hm hv
      have e' : HT P (inpOf f p L) evalCmd
          (fun N R O => (SB L Mv s i N R ∧ N 10 = best ∧ R 1 = bu) ∧
            N 6 = 1 + 2 * (cnt + 1) ∧ N 7 = cnt + 1 ∧ N 8 = pm ∧ N 9 = nm)
          (fun N R O => Q0 N R O ∧ N 10 = best ∧ R 1 = bu ∧ R 6 = 0 ∧ N 17 = Tm s L[cnt]! ∧
            N 18 = rsum (bd s (posMask L[cnt]!) (negMask L[cnt]!)) n ∧
            R 5 = buyerUtility f (stagedPrice p Mv (i + 1)) (bundleOfMask n (Tm s L[cnt]!)))
          (Beval n) := by
        apply e.conseq _ _ le_rfl
        · rintro N R O ⟨⟨⟨hw, h3, h4, hr0, h6, hs0, h5, h22⟩, h10, h1⟩, h6', h7, h8, h9⟩
          exact ⟨⟨hw, h4, h6', h7, h5, h10, h1⟩, hs0, h8, h9, h3, h22, hr0, h6⟩
        · rintro N R O ⟨⟨⟨hw, h4, h6', h7, h5, h10, h1⟩, hs0, h8, h9, h3, h22, hr0, h6⟩, h17, h18,
            h4', h5'⟩
          exact ⟨⟨⟨hw, h4, h6', h7⟩, hs0, h3, h22, h5, hr0, h6⟩, h10, h1, h6, h17, h18,
            util_eval f p L Mv (i + 1) s pm nm _ _ h4' h5'⟩
      have u' : HT P (inpOf f p L) supd
          (fun N R O => Q0 N R O ∧ N 10 = best ∧ R 1 = bu ∧ R 6 = 0 ∧ N 17 = Tm s L[cnt]! ∧
            N 18 = rsum (bd s (posMask L[cnt]!) (negMask L[cnt]!)) n ∧
            R 5 = buyerUtility f (stagedPrice p Mv (i + 1)) (bundleOfMask n (Tm s L[cnt]!)))
          (fun N R O => ∃ m' < m, JC V f p L Mv s i m' N R O) 6 := by
        apply u.conseq (fun _ _ _ h => h) _ le_rfl
        rintro N R O ⟨⟨⟨hw, h4, h6', h7⟩, hs0, h3, h22, h5, hr0, hr6⟩, hm'⟩
        refine ⟨m - 1, by omega, ⟨hw, h3, h4, hr0, hr6, hs0, h5, h22⟩, by omega, by rw [h6', h7], ?_⟩
        rw [h7]; exact hm'
      exact HT_seq r (HT_seq e' u')
    · rintro N R O ⟨⟨hb, h7m, h6, hm⟩, hlt⟩
      exact ⟨⟨N 7, N 10, R 1⟩, ⟨by rw [← hb.2.2.1]; exact hlt, h7m, hm⟩, ⟨hb, rfl, rfl⟩, h6, rfl⟩
  exact HT_while (P := P) (inp := inpOf f p L) (a := 7) (b := 4) (J := JC V f p L Mv s i) hbody
    (fun m N R O h => h.1.1)

end
end Alg
end DemandTypeContracts


open scoped BigOperators

namespace DemandTypeContracts
namespace Alg
open RAM Bits

section
variable {n : ℕ} (V : Cover n) (f : Valuation n) (p : Price n) (L : List (SignedVector n))
variable {P : Program}

def StepP (Mv : ℝ) (tr : ℕ → Bundle n) (j : ℕ) : Prop :=
  tr (j + 1) ∈ adjacentBundles V (tr j) ∧ ∀ T ∈ adjacentBundles V (tr j),
    buyerUtility f (stagedPrice p Mv (j + 1)) T ≤ buyerUtility f (stagedPrice p Mv (j + 1)) (tr (j + 1))

def TrInv (Mv : ℝ) (i s : ℕ) : Prop :=
  ∃ tr : ℕ → Bundle n, tr 0 = ∅ ∧ (∀ j < i, StepP V f p Mv tr j) ∧ bundleOfMask n s = tr i

theorem mem_L (hLV : {v | v ∈ L} = V) (v : SignedVector n) (hv : v ∈ V) :
    ∃ j < L.length, L[j]! = v := by
  rw [← hLV] at hv
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  exact ⟨j, hj, getElem!_pos L j hj⟩

theorem ext_trace (hLV : {v | v ∈ L} = V) (Mv : ℝ) (i s best : ℕ) (bu : ℝ)
    (ht : TrInv V f p Mv i s) (hS : SInv V f p L Mv s (i + 1) L.length best bu) :
    TrInv V f p Mv (i + 1) best := by
  obtain ⟨tr, h0, hstep, hs⟩ := ht
  obtain ⟨_, hadj, hbu, hSle, hall⟩ := hS
  refine ⟨fun j => if j ≤ i then tr j else bundleOfMask n best, by simp [h0], ?_, by simp⟩
  intro j hj
  by_cases hji : j < i
  · have := hstep j hji
    simp only [StepP] at this ⊢
    simp only [show j ≤ i by omega, show j + 1 ≤ i by omega, if_true]
    exact this
  · have hji : j = i := by omega
    subst hji
    simp only [StepP, le_refl, if_true, show ¬ j + 1 ≤ j by omega, if_false]
    rw [← hs]
    refine ⟨hadj, fun T hT => ?_⟩
    rw [← hbu]
    rcases hT with rfl | hT
    · exact hSle
    · obtain ⟨k, hk, hkv⟩ := mem_L V L hLV _ hT
      obtain ⟨hval, hTm⟩ := valid_of_diff s (L[k]!) T (by rw [hkv])
      have := hall k hk hval
      unfold Tm at this
      rw [hTm] at this
      exact this

theorem mpass_max (hn : 0 < n) (hf : facetNormals f ⊆ V) (hLV : {v | v ∈ L} = V)
    (fl : ℕ) (M : ℝ) (hm : MInv V f L L.length fl M) :
    IsMaximumOn f ({S | S ∈ adjacentBundles V ∅ ∧ S ≠ ∅}) M := by
  -- the singleton {0} is adjacent to the empty bundle
  have h0 : (fun i => indicator ({⟨0, hn⟩} : Bundle n) i - indicator (∅ : Bundle n) i) =
      basisVector ⟨0, hn⟩ := by
    funext i; simp [indicator, basisVector]
  have hbv : basisVector ⟨0, hn⟩ ∈ V := hf (C1.basisVector_mem_facetNormals f _)
  rcases hm with ⟨_, h⟩ | ⟨_, hB, h⟩
  · exfalso
    obtain ⟨k, hk, hkv⟩ := mem_L V L hLV _ hbv
    obtain ⟨hval, hTm⟩ := valid_of_diff 0 (L[k]!) ({⟨0, hn⟩} : Bundle n) (by
      rw [bundleOfMask_zero, h0, hkv])
    have := h k hk hval
    unfold Tm at this
    rw [this, bundleOfMask_zero] at hTm
    exact absurd hTm.symm (Finset.singleton_ne_empty _)
  · refine ⟨by obtain ⟨B, hB1, hB2, hB3⟩ := hB; exact ⟨B, ⟨hB1, hB2⟩, hB3⟩, ?_⟩
    rintro S ⟨hS, hSne⟩
    rcases hS with rfl | hS
    · exact absurd rfl hSne
    · obtain ⟨k, hk, hkv⟩ := mem_L V L hLV _ hS
      obtain ⟨hval, hTm⟩ := valid_of_diff 0 (L[k]!) S (by rw [bundleOfMask_zero, hkv])
      have hT : Tm 0 L[k]! ≠ 0 := by
        intro hz
        unfold Tm at hz
        rw [hz, bundleOfMask_zero] at hTm
        exact hSne hTm.symm
      have := h k hk hval hT
      unfold Tm at this
      rw [hTm] at this
      exact this


def stageCmd : Cmd :=
  .seq (line [.natAdd 22 5 2, .natAdd 8 1 1, .natAdd 9 1 1]) (.seq evalCmd
    (.seq (line [.natAdd 10 17 1, .realAdd 1 5 6, .natConst 7 0, .natConst 6 1])
      (.seq scan (line [.natAdd 0 10 1, .natAdd 5 5 2]))))

def JS (Mv : ℝ) (m : ℕ) : Assn := fun N R O =>
  (WF N ∧ N 3 = n ∧ N 4 = L.length ∧ R 0 = Mv ∧ R 6 = 0) ∧ N 5 + m = n ∧ N 0 < 2 ^ n ∧
    TrInv V f p Mv (N 5) (N 0)

def Bstage (nn len : ℕ) : ℕ :=
  3 + (Beval nn + (4 + ((len * (5 + (Beval nn + 6) + 2) + 2) + 2)))

theorem HT_stage (hV : ∀ v ∈ V, IsTernary v) (hLV : {v | v ∈ L} = V) (Mv : ℝ) (m : ℕ) :
    HT P (inpOf f p L) stageCmd (fun N R O => JS V f p L Mv m N R O ∧ N 5 < N 3)
      (fun N R O => ∃ m' < m, JS V f p L Mv m' N R O) (Bstage n L.length) := by
  apply (HT.exists_pre (α := ℕ × ℕ) (Pre := fun x N R O =>
      (x.1 < n ∧ x.1 + m = n ∧ x.2 < 2 ^ n ∧ TrInv V f p Mv x.1 x.2) ∧
      ((WF N ∧ N 3 = n ∧ N 4 = L.length ∧ R 0 = Mv ∧ R 6 = 0) ∧ N 5 = x.1 ∧ N 0 = x.2))
      ?_).conseq ?_ (fun _ _ _ h => h) le_rfl
  · rintro ⟨i, s⟩
    apply HT_pure
    rintro ⟨hi, him, hs, htr⟩
    set QE : Assn := fun N R O => WF N ∧ N 4 = L.length ∧ N 5 = i with hQE
    have hQEs : Stable QE WE := by
      intro N R O d x hd ⟨hw, h4, h5⟩
      simp only [WE, List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h4], by simp [h5]⟩
    have hQEr : StableR QE WER := fun N R O d x _ h => h
    have sa : HT P (inpOf f p L) (line [.natAdd 22 5 2, .natAdd 8 1 1, .natAdd 9 1 1])
        (fun N R O => (WF N ∧ N 3 = n ∧ N 4 = L.length ∧ R 0 = Mv ∧ R 6 = 0) ∧ N 5 = i ∧ N 0 = s)
        (EFrame QE s 0 0 n (i + 1) Mv) 3 := by
      apply HT_line' _ (by simp [IsBasic]) _ le_rfl
      rintro N R O ⟨⟨hw, h3, h4, hr0, hr6⟩, h5, h0⟩
      simp only [wpL, wp, sat, Instr.exec]
      exact ⟨⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h4], by simp [h5]⟩, by simp [h0],
        by simp [hw.1], by simp [hw.1], by simp [h3], by simp [h5, hw.2], hr0, hr6⟩
    have sb := HT_eval (P := P) (inp := inpOf f p L) hQEs hQEr (fun N R O h => h.1) s 0 0 n
      (i + 1) Mv hs (by positivity) (by positivity)
    have sc : HT P (inpOf f p L)
        (line [.natAdd 10 17 1, .realAdd 1 5 6, .natConst 7 0, .natConst 6 1])
        (fun N R O => EFrame QE s 0 0 n (i + 1) Mv N R O ∧ N 17 = rsum (tf s 0 0) n ∧
          N 18 = rsum (bd s 0 0) n ∧
          R 4 = (inpOf f p L).oracle (bundleOfMask n (rsum (tf s 0 0) n)) ∧
          R 5 = R 4 - csum (tf s 0 0) (pr (inpOf f p L).reals Mv (i + 1)) 0 n)
        (JC V f p L Mv s i L.length) 4 := by
      apply HT_line' _ (by simp [IsBasic]) _ le_rfl
      rintro N R O ⟨⟨⟨hw, h4, h5⟩, h0, h8, h9, h3, h22, hr0, hr6⟩, h17, h18, h4', h5'⟩
      have hu := util_eval f p L Mv (i + 1) s 0 0 _ _ h4' h5'
      rw [bundle_tf_zero] at hu
      simp only [wpL, wp, sat, Instr.exec]
      refine ⟨⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h3], by simp [h4], by simp [hr0],
        by simp [hr6], by simp [h0], by simp [h5], by simp [h22]⟩, by simp, by simp, ?_⟩
      refine ⟨by simp [h17, hw.1, rsum_lt], ?_, ?_, ?_, ?_⟩
      · simp [h17, hw.1, bundle_tf_zero]; exact Or.inl rfl
      · simp [h17, hw.1, bundle_tf_zero, hu, hr6]
      · simp [hu, hr6]
      · simp
    have sd := HT_scan (P := P) V f p L hV hLV Mv s i hs L.length
    have se : HT P (inpOf f p L) (line [.natAdd 0 10 1, .natAdd 5 5 2])
        (fun N R O => ∃ m', JC V f p L Mv s i m' N R O ∧ ¬ N 7 < N 4)
        (fun N R O => ∃ m' < m, JS V f p L Mv m' N R O) 2 := by
      apply HT_line' _ (by simp [IsBasic]) _ le_rfl
      rintro N R O ⟨m', ⟨⟨hw, h3, h4, hr0, hr6, h0, h5, h22⟩, h7m, h6, hS⟩, hlt⟩
      have h7 : N 7 = L.length := by omega
      rw [h7] at hS
      have htr' := ext_trace V f p L hLV Mv i s (N 10) (R 1) htr hS
      simp only [wpL, wp, sat, Instr.exec]
      refine ⟨m - 1, by omega, ⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h3], by simp [h4],
        hr0, hr6⟩, by simp [h5, hw.2]; omega, by simp [hw.1]; exact hS.1, ?_⟩
      simp [h5, hw.1, hw.2]
      exact htr'
    exact HT_seq sa (HT_seq sb (HT_seq sc (HT_seq sd se)))
  · rintro N R O ⟨⟨hb, h5m, h0, htr⟩, hlt⟩
    exact ⟨⟨N 5, N 0⟩, ⟨by rw [← hb.2.1]; exact hlt, h5m, h0, htr⟩, hb, rfl, rfl⟩


def stages : Cmd := .seq (line [.natConst 5 0]) (.whileN 5 3 stageCmd)

def prog : Cmd :=
  .seq (line [.natConst 2 1, .readDim 3, .readNat 4 1]) (.seq mpass stages)

def Btot (nn len : ℕ) : ℕ :=
  3 + (Bmpass nn len + (1 + (nn * (Bstage nn len + 2) + 2)))

def FinalPost : Assn := fun N R O =>
  ∃ Mv, IsMaximumOn f ({S | S ∈ adjacentBundles V ∅ ∧ S ≠ ∅}) Mv ∧
    ∃ m', JS V f p L Mv m' N R O ∧ ¬ N 5 < N 3

theorem HT_prog (hn : 0 < n) (hV : ∀ v ∈ V, IsTernary v) (hLV : {v | v ∈ L} = V)
    (hf : facetNormals f ⊆ V) :
    HT P (inpOf f p L) prog (fun N R O => N = (fun _ => 0) ∧ R = (fun _ => 0))
      (FinalPost V f p L) (Btot n L.length) := by
  have s0 : HT P (inpOf f p L) (line [.natConst 2 1, .readDim 3, .readNat 4 1])
      (fun N R O => N = (fun _ => 0) ∧ R = (fun _ => 0)) (fun N R O => MBase L N R) 3 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨rfl, rfl⟩
    simp only [wpL, wp, sat, Instr.exec]
    refine ⟨⟨by simp, by simp⟩, by simp, ?_, by simp, by simp⟩
    simp [inpOf, encodeCover]
  have s1 := HT_mpass (P := P) V f p L hV hLV
  have s2 : HT P (inpOf f p L) stages
      (fun N R O => ∃ m', JM V f L m' N R O ∧ ¬ N 7 < N 4) (FinalPost V f p L)
      (1 + (n * (Bstage n L.length + 2) + 2)) := by
    apply (HT.exists_pre (α := ℝ) (Pre := fun Mv N R O =>
      IsMaximumOn f ({S | S ∈ adjacentBundles V ∅ ∧ S ≠ ∅}) Mv ∧
      ((WF N ∧ N 3 = n ∧ N 4 = L.length ∧ R 0 = Mv ∧ R 6 = 0) ∧ N 0 = 0)) ?_).conseq ?_
      (fun _ _ _ h => h) le_rfl
    · intro Mv
      apply HT_pure
      intro hmax
      have l0 : HT P (inpOf f p L) (line [.natConst 5 0])
          (fun N R O => (WF N ∧ N 3 = n ∧ N 4 = L.length ∧ R 0 = Mv ∧ R 6 = 0) ∧ N 0 = 0)
          (JS V f p L Mv n) 1 := by
        apply HT_line' _ (by simp [IsBasic]) _ le_rfl
        rintro N R O ⟨⟨hw, h3, h4, hr0, hr6⟩, h0⟩
        simp only [wpL, wp, sat, Instr.exec]
        refine ⟨⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h3], by simp [h4], hr0, hr6⟩, by simp,
          by simp [h0], ?_⟩
        refine ⟨fun _ => ∅, rfl, fun j hj => absurd hj (by simp), ?_⟩
        simp [h0, bundleOfMask_zero]
      have lw := HT_while (P := P) (inp := inpOf f p L) (a := 5) (b := 3) (J := JS V f p L Mv)
        (HT_stage V f p L hV hLV Mv) (fun m N R O h => h.1.1) n
      exact HT_seq l0 (lw.conseq (fun _ _ _ h => h) (fun N R O h => ⟨Mv, hmax, h⟩) le_rfl)
    · rintro N R O ⟨m', ⟨⟨⟨hw, h3, h4, h22, hr6⟩, h0⟩, h7m, h6, hm⟩, hlt⟩
      have h7 : N 7 = L.length := by omega
      rw [h7] at hm
      exact ⟨R 0, mpass_max V f L hn hf hLV _ _ hm, ⟨hw, h3, h4, rfl, hr6⟩, h0⟩
  exact (HT_seq s0 (HT_seq s1 s2)).conseq (fun _ _ _ h => h) (fun _ _ _ h => h)
    (by simp [Btot])

theorem Btot_le (nn len : ℕ) : Btot nn len ≤ 1000 * ((nn + 1) * (len + 1)) ^ 3 := by
  have h1 : Btot nn len ≤ 1000 * ((nn + 1) ^ 3 * (len + 1)) := by
    simp only [Btot, Bmpass, Bstage, Beval]
    ring_nf
    nlinarith [Nat.zero_le (nn * len), Nat.zero_le (nn ^ 2 * len), Nat.zero_le (nn ^ 3 * len),
      Nat.zero_le (nn ^ 3), Nat.zero_le (nn ^ 2)]
  have h2 : (nn + 1) ^ 3 * (len + 1) ≤ ((nn + 1) * (len + 1)) ^ 3 := by
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) _)
  omega

end

theorem implementation :
    ∃ (P : Program) (a d : ℕ), ∀ n, 0 < n → ∀ (V : Cover n), IsDemandCover V →
      ∀ (L : List (SignedVector n)), L.Nodup → {v | v ∈ L} = V →
        ∀ (f : Valuation n), f ∈ demandType V → ∀ (p : Price n),
          let s := P.after (⟨f, List.ofFn p, encodeCover L⟩ : OracleInput n)
            (a * ((n + 1) * (L.length + 1)) ^ d)
          P.IsHalted s ∧ ∃ R : AlgorithmOneRun V f p, R.output = bundleOfMask n (s.natReg 0) := by
  refine ⟨mkProgram prog, 1000, 3, ?_⟩
  intro n hn V hV L _ hLV f hf p
  have h := HT_prog (P := mkProgram prog) V f p L hn hV.1 hLV hf.2
  obtain ⟨hhalt, hpost⟩ := mkProgram_after h (by simp [sat, MachineState.init])
    (1000 * ((n + 1) * (L.length + 1)) ^ 3) (Btot_le n L.length)
  refine ⟨hhalt, ?_⟩
  obtain ⟨Mv, hmax, m', ⟨⟨hw, h3, _, _, _⟩, h5m, _, htr⟩, hlt⟩ := hpost
  have h5 : ((mkProgram prog).after (inpOf f p L) (1000 * ((n + 1) * (L.length + 1)) ^ 3)).natReg 5
      = n := by rw [h3] at hlt; omega
  rw [h5] at htr
  obtain ⟨tr, h0, hstep, hs⟩ := htr
  exact ⟨⟨Mv, tr, h0, hmax, fun i hi => hstep i hi⟩, hs.symm⟩

end Alg
end DemandTypeContracts


/-! # Theorem 5.1: the passes of Algorithm 1 over a simulated cover enumeration

Each pass of Algorithm 1 (line 1, and each of the `n` stages) re-runs the cover-enumerating
program `P_V` under the interpreter of `Solutions/Sim.lean`; every emitted pair of masks is
cleaned (`Solutions/Clean.lean`) and then processed exactly as in the list-based implementation
of Theorem 5.3, with the list replaced by the vectors emitted so far. -/

open scoped BigOperators

namespace DemandTypeContracts
namespace S51
open RAM Alg Bits

def vecs (n : ℕ) (ℓ : List (ℕ × ℕ)) : List (SignedVector n) :=
  ℓ.map (fun x => vectorOfMasks n x.1 x.2)

theorem getElem!_append_left' {α : Type} [Inhabited α] (L L' : List α) (j : ℕ)
    (hj : j < L.length) : (L ++ L')[j]! = L[j]! := by
  rw [getElem!_pos (L ++ L') j (by simp; omega), getElem!_pos L j hj,
    List.getElem_append_left hj]

theorem vecs_last (n : ℕ) (ℓ : List (ℕ × ℕ)) (x : ℕ × ℕ) :
    (vecs n (ℓ ++ [x]))[ℓ.length]! = vectorOfMasks n x.1 x.2 := by
  rw [getElem!_pos _ _ (by simp [vecs])]
  simp [vecs]

theorem vecs_append (n : ℕ) (ℓ : List (ℕ × ℕ)) (x : ℕ × ℕ) :
    vecs n (ℓ ++ [x]) = vecs n ℓ ++ [vectorOfMasks n x.1 x.2] := by
  simp [vecs]

theorem length_vecs (n : ℕ) (ℓ : List (ℕ × ℕ)) : (vecs n ℓ).length = ℓ.length := by
  simp [vecs]

section
variable {n : ℕ} (V : Cover n) (f : Valuation n) (p : Price n)

theorem MInv_append (L L' : List (SignedVector n)) (cnt fl : ℕ) (M : ℝ)
    (hm : MInv V f L cnt fl M) (hc : cnt ≤ L.length) : MInv V f (L ++ L') cnt fl M := by
  unfold MInv at *
  rcases hm with ⟨h0, h⟩ | ⟨h1, hB, h⟩
  · refine Or.inl ⟨h0, fun j hj => ?_⟩
    rw [getElem!_append_left' L L' j (by omega)]; exact h j hj
  · refine Or.inr ⟨h1, hB, fun j hj => ?_⟩
    rw [getElem!_append_left' L L' j (by omega)]; exact h j hj

theorem SInv_append (L L' : List (SignedVector n)) (Mv : ℝ) (s k cnt best : ℕ) (bu : ℝ)
    (hm : SInv V f p L Mv s k cnt best bu) (hc : cnt ≤ L.length) :
    SInv V f p (L ++ L') Mv s k cnt best bu := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hm
  refine ⟨h1, h2, h3, h4, fun j hj => ?_⟩
  rw [getElem!_append_left' L L' j (by omega)]; exact h5 j hj

/-- the oracle input of a demand query -/
def inp1 : OracleInput n := ⟨f, List.ofFn p, []⟩

theorem util_eval1 (Mv : ℝ) (k s pm nm : ℕ) (r4 r5 : ℝ)
    (h4 : r4 = (inp1 f p).oracle (bundleOfMask n (rsum (tf s pm nm) n)))
    (h5 : r5 = r4 - csum (tf s pm nm) (pr (inp1 f p).reals Mv k) 0 n) :
    r5 = buyerUtility f (stagedPrice p Mv k) (bundleOfMask n (rsum (tf s pm nm) n)) := by
  rw [h5, h4]
  simp only [inp1, buyerUtility]
  rw [csum_eq_cost]

variable {P : Program}

/-! ### The callback of line 1 (the maximum `M`) -/

def cbM : Cmd := .seq clean (.seq evalCmd mupd)

def IM (ℓ : List (ℕ × ℕ)) : Assn := fun N R O =>
  (N 0 = 0 ∧ N 3 = n ∧ N 22 = 0 ∧ R 6 = 0) ∧
    ∃ fl M, N 24 = fl ∧ R 0 = M ∧ MInv V f (vecs n ℓ) ℓ.length fl M

def WM : List ℕ := WC ++ WE ++ [24]
def WMR : List ℕ := WER ++ [0]

theorem HT_cbM (hV : ∀ v ∈ V, IsTernary v) (K : ℕ) (hnK : n ≤ K) (ℓ : List (ℕ × ℕ))
    (x : ℕ × ℕ) (Gc : Assn) (hK : x.1 + x.2 < 2 ^ K) (hxV : vectorOfMasks n x.1 x.2 ∈ V)
    (hGs : Stable Gc WM) (hGr : StableR Gc WMR) (hGwf : ∀ N R O, Gc N R O → WF N) :
    HT P (inp1 f p) cbM (fun N R O => Gc N R O ∧ IM V f ℓ N R O ∧ N 8 = x.1 ∧ N 9 = x.2)
      (fun N R O => Gc N R O ∧ IM V f (ℓ ++ [x]) N R O) (Bclean K + (Beval n + 11)) := by
  set v := vectorOfMasks n x.1 x.2 with hvdef
  set L := vecs n (ℓ ++ [x]) with hL
  set cnt := ℓ.length
  have hLc : L[cnt]! = v := vecs_last n ℓ x
  have hv : L[cnt]! ∈ V := by rw [hLc]; exact hxV
  apply (HT.exists_pre (α := ℕ × ℝ) (Pre := fun y N R O =>
    MInv V f (vecs n ℓ) cnt y.1 y.2 ∧ ((Gc N R O ∧ (N 0 = 0 ∧ N 3 = n ∧ N 22 = 0 ∧ R 6 = 0) ∧
      N 24 = y.1 ∧ R 0 = y.2) ∧ N 3 = n ∧ N 8 = x.1 ∧ N 9 = x.2)) ?_).conseq ?_
    (fun _ _ _ h => h) le_rfl
  · rintro ⟨fl, M⟩
    apply Alg.HT_pure
    intro hm0
    have hm : MInv V f L cnt fl M := by
      rw [hL, vecs_append]
      exact MInv_append V f _ _ cnt fl M hm0 (by rw [length_vecs])
    set Qc : Assn := fun N R O => Gc N R O ∧ (N 0 = 0 ∧ N 3 = n ∧ N 22 = 0 ∧ R 6 = 0) ∧
      N 24 = fl ∧ R 0 = M with hQc
    have hQcs : Stable Qc WC := by
      intro N R O d y hd ⟨hg, ⟨h0, h3, h22, h6⟩, h24, hr0⟩
      have hd' : d ∈ WM := by simp [WM]; exact Or.inl hd
      simp only [WC, List.mem_cons, List.not_mem_nil, or_false] at hd
      refine ⟨hGs _ _ _ _ _ hd' hg, ⟨?_, ?_, ?_, h6⟩, ?_, hr0⟩ <;>
        rw [Function.update_of_ne (by omega)] <;> assumption
    have c1 := HT_clean (P := P) (inp := inp1 f p) (n := n) hQcs (fun N R O h => hGwf _ _ _ h.1)
      x.1 x.2 K hK hnK
    set pm := posMask v
    set nm := negMask v
    set QE : Assn := fun N R O => Gc N R O ∧ N 24 = fl with hQE
    have hQEs : Stable QE WE := by
      intro N R O d y hd ⟨hg, h24⟩
      have hd' : d ∈ WM := by simp [WM]; exact Or.inr (Or.inl hd)
      simp only [WE, List.mem_cons, List.not_mem_nil, or_false] at hd
      exact ⟨hGs _ _ _ _ _ hd' hg, by rw [Function.update_of_ne (by omega)]; exact h24⟩
    have hQEr : StableR QE WER := by
      intro N R O d y hd ⟨hg, h24⟩
      exact ⟨hGr _ _ _ _ _ (by simp [WMR]; exact Or.inl hd) hg, h24⟩
    have c2 := HT_eval (P := P) (inp := inp1 f p) hQEs hQEr (fun N R O h => hGwf _ _ _ h.1)
      0 pm nm n 0 M (by positivity) (posMask_lt _) (negMask_lt _)
    set Q0 : Assn := fun N R O => Gc N R O ∧ N 0 = 0 ∧ N 3 = n ∧ N 22 = 0 ∧ R 6 = 0 with hQ0
    have hQ0s : Stable Q0 [24] := by
      intro N R O d y hd ⟨hg, h0, h3, h22, h6⟩
      simp only [List.mem_singleton] at hd; subst hd
      exact ⟨hGs _ _ _ _ _ (by simp [WM]) hg, by simp [h0], by simp [h3], by simp [h22], h6⟩
    have hQ0r : StableR Q0 [0] := by
      intro N R O d y hd ⟨hg, h0, h3, h22, h6⟩
      simp only [List.mem_singleton] at hd; subst hd
      exact ⟨hGr _ _ _ _ _ (by simp [WMR]) hg, h0, h3, h22, by simp [h6]⟩
    have c3 := HT_mupd (P := P) (inp := inp1 f p) V f L hV hQ0s hQ0r (fun N R O h => hGwf _ _ _ h.1)
      cnt fl M hm hv
    have c2' := c2.conseq (Pre' := fun N R O => Qc N R O ∧ N 3 = n ∧ N 8 = pm ∧ N 9 = nm)
      (by
        rintro N R O ⟨⟨hg, ⟨h0, h3, h22, h6⟩, h24, hr0⟩, _, h8, h9⟩
        exact ⟨⟨hg, h24⟩, h0, h8, h9, h3, h22, hr0, h6⟩)
      (Post' := fun N R O => Q0 N R O ∧ N 24 = fl ∧ R 0 = M ∧ R 6 = 0 ∧ N 17 = Tm 0 L[cnt]! ∧
        N 18 = rsum (bd 0 (posMask L[cnt]!) (negMask L[cnt]!)) n ∧
        R 4 = f (bundleOfMask n (Tm 0 L[cnt]!)))
      (by
        rintro N R O ⟨⟨⟨hg, h24⟩, h0, h8, h9, h3, h22, hr0, h6⟩, h17, h18, h4, _⟩
        refine ⟨⟨hg, h0, h3, h22, h6⟩, h24, hr0, h6, ?_, ?_, ?_⟩
        · rw [hLc]; exact h17
        · rw [hLc]; exact h18
        · rw [hLc]; exact h4) le_rfl
    have c3' := c3.conseq (fun _ _ _ h => h) (Post' := fun N R O => Gc N R O ∧ IM V f (ℓ ++ [x]) N R O)
      (by
        rintro N R O ⟨⟨hg, h0, h3, h22, h6⟩, hm'⟩
        refine ⟨hg, ⟨h0, h3, h22, h6⟩, N 24, R 0, rfl, rfl, ?_⟩
        simpa [cnt, hL] using hm') le_rfl
    exact HT_seq c1 (HT_seq c2' c3')
  · rintro N R O ⟨hg, ⟨hb, fl, M, h24, hr0, hm⟩, h8, h9⟩
    exact ⟨⟨fl, M⟩, hm, ⟨hg, hb, h24, hr0⟩, hb.2.1, h8, h9⟩

/-! ### The callback of a stage -/

def cbS : Cmd := .seq clean (.seq evalCmd supd)

def IS (Mv : ℝ) (s i : ℕ) (ℓ : List (ℕ × ℕ)) : Assn := fun N R O =>
  (N 0 = s ∧ N 3 = n ∧ N 22 = i + 1 ∧ R 0 = Mv ∧ R 6 = 0) ∧
    ∃ best bu, N 10 = best ∧ R 1 = bu ∧ SInv V f p (vecs n ℓ) Mv s (i + 1) ℓ.length best bu

def WS : List ℕ := WC ++ WE ++ [10]
def WSR : List ℕ := WER ++ [1]

theorem HT_cbS (hV : ∀ v ∈ V, IsTernary v) (Mv : ℝ) (s i : ℕ) (hs : s < 2 ^ n) (K : ℕ)
    (hnK : n ≤ K) (ℓ : List (ℕ × ℕ))
    (x : ℕ × ℕ) (Gc : Assn) (hK : x.1 + x.2 < 2 ^ K) (hxV : vectorOfMasks n x.1 x.2 ∈ V)
    (hGs : Stable Gc WS) (hGr : StableR Gc WSR) (hGwf : ∀ N R O, Gc N R O → WF N) :
    HT P (inp1 f p) cbS
      (fun N R O => Gc N R O ∧ IS V f p Mv s i ℓ N R O ∧ N 8 = x.1 ∧ N 9 = x.2)
      (fun N R O => Gc N R O ∧ IS V f p Mv s i (ℓ ++ [x]) N R O) (Bclean K + (Beval n + 6)) := by
  set v := vectorOfMasks n x.1 x.2 with hvdef
  set L := vecs n (ℓ ++ [x]) with hL
  set cnt := ℓ.length
  have hLc : L[cnt]! = v := vecs_last n ℓ x
  have hv : L[cnt]! ∈ V := by rw [hLc]; exact hxV
  apply (HT.exists_pre (α := ℕ × ℝ) (Pre := fun y N R O =>
    SInv V f p (vecs n ℓ) Mv s (i + 1) cnt y.1 y.2 ∧
      ((Gc N R O ∧ (N 0 = s ∧ N 3 = n ∧ N 22 = i + 1 ∧ R 0 = Mv ∧ R 6 = 0) ∧
      N 10 = y.1 ∧ R 1 = y.2) ∧ N 3 = n ∧ N 8 = x.1 ∧ N 9 = x.2)) ?_).conseq ?_
    (fun _ _ _ h => h) le_rfl
  · rintro ⟨best, bu⟩
    apply Alg.HT_pure
    intro hm0
    have hm : SInv V f p L Mv s (i + 1) cnt best bu := by
      rw [hL, vecs_append]
      exact SInv_append V f p _ _ Mv s (i + 1) cnt best bu hm0 (by rw [length_vecs])
    set Qc : Assn := fun N R O => Gc N R O ∧ (N 0 = s ∧ N 3 = n ∧ N 22 = i + 1 ∧ R 0 = Mv ∧
      R 6 = 0) ∧ N 10 = best ∧ R 1 = bu with hQc
    have hQcs : Stable Qc WC := by
      intro N R O d y hd ⟨hg, ⟨h0, h3, h22, hr0, h6⟩, h10, hr1⟩
      have hd' : d ∈ WS := by simp [WS]; exact Or.inl hd
      simp only [WC, List.mem_cons, List.not_mem_nil, or_false] at hd
      refine ⟨hGs _ _ _ _ _ hd' hg, ⟨?_, ?_, ?_, hr0, h6⟩, ?_, hr1⟩ <;>
        rw [Function.update_of_ne (by omega)] <;> assumption
    have c1 := HT_clean (P := P) (inp := inp1 f p) (n := n) hQcs (fun N R O h => hGwf _ _ _ h.1)
      x.1 x.2 K hK hnK
    set pm := posMask v
    set nm := negMask v
    set QE : Assn := fun N R O => Gc N R O ∧ N 10 = best ∧ R 1 = bu with hQE
    have hQEs : Stable QE WE := by
      intro N R O d y hd ⟨hg, h10, hr1⟩
      have hd' : d ∈ WS := by simp [WS]; exact Or.inr (Or.inl hd)
      simp only [WE, List.mem_cons, List.not_mem_nil, or_false] at hd
      exact ⟨hGs _ _ _ _ _ hd' hg, by rw [Function.update_of_ne (by omega)]; exact h10, hr1⟩
    have hQEr : StableR QE WER := by
      intro N R O d y hd ⟨hg, h10, hr1⟩
      have hd' := hd
      simp only [WER, List.mem_cons, List.not_mem_nil, or_false] at hd'
      exact ⟨hGr _ _ _ _ _ (by simp [WSR]; exact Or.inl hd) hg, h10,
        by rw [Function.update_of_ne (by omega)]; exact hr1⟩
    have c2 := HT_eval (P := P) (inp := inp1 f p) hQEs hQEr (fun N R O h => hGwf _ _ _ h.1)
      s pm nm n (i + 1) Mv hs (posMask_lt _) (negMask_lt _)
    set Q0 : Assn := fun N R O => Gc N R O ∧ N 0 = s ∧ N 3 = n ∧ N 22 = i + 1 ∧ R 0 = Mv ∧
      R 6 = 0 with hQ0
    have hQ0s : Stable Q0 [10] := by
      intro N R O d y hd ⟨hg, h0, h3, h22, hr0, h6⟩
      simp only [List.mem_singleton] at hd; subst hd
      exact ⟨hGs _ _ _ _ _ (by simp [WS]) hg, by simp [h0], by simp [h3], by simp [h22], hr0, h6⟩
    have hQ0r : StableR Q0 [1] := by
      intro N R O d y hd ⟨hg, h0, h3, h22, hr0, h6⟩
      simp only [List.mem_singleton] at hd; subst hd
      exact ⟨hGr _ _ _ _ _ (by simp [WSR]) hg, h0, h3, h22, by simp [hr0], by simp [h6]⟩
    have c3 := HT_supd (P := P) (inp := inp1 f p) V f p L hV hQ0s hQ0r
      (fun N R O h => hGwf _ _ _ h.1) Mv s (i + 1) cnt best bu hs hm hv
    have c2' := c2.conseq (Pre' := fun N R O => Qc N R O ∧ N 3 = n ∧ N 8 = pm ∧ N 9 = nm)
      (by
        rintro N R O ⟨⟨hg, ⟨h0, h3, h22, hr0, h6⟩, h10, hr1⟩, _, h8, h9⟩
        exact ⟨⟨hg, h10, hr1⟩, h0, h8, h9, h3, h22, hr0, h6⟩)
      (Post' := fun N R O => Q0 N R O ∧ N 10 = best ∧ R 1 = bu ∧ R 6 = 0 ∧
        N 17 = Tm s L[cnt]! ∧ N 18 = rsum (bd s (posMask L[cnt]!) (negMask L[cnt]!)) n ∧
        R 5 = buyerUtility f (stagedPrice p Mv (i + 1)) (bundleOfMask n (Tm s L[cnt]!)))
      (by
        rintro N R O ⟨⟨⟨hg, h10, hr1⟩, h0, h8, h9, h3, h22, hr0, h6⟩, h17, h18, h4, h5⟩
        refine ⟨⟨hg, h0, h3, h22, hr0, h6⟩, h10, hr1, h6, ?_, ?_, ?_⟩
        · rw [hLc]; exact h17
        · rw [hLc]; exact h18
        · rw [hLc]; exact util_eval1 f p Mv (i + 1) s pm nm _ _ h4 h5) le_rfl
    have c3' := c3.conseq (fun _ _ _ h => h)
      (Post' := fun N R O => Gc N R O ∧ IS V f p Mv s i (ℓ ++ [x]) N R O)
      (by
        rintro N R O ⟨⟨hg, h0, h3, h22, hr0, h6⟩, hm'⟩
        refine ⟨hg, ⟨h0, h3, h22, hr0, h6⟩, N 10, R 1, rfl, rfl, ?_⟩
        simpa [cnt, hL] using hm') le_rfl
    exact HT_seq c1 (HT_seq c2' c3')
  · rintro N R O ⟨hg, ⟨hb, best, bu, h10, hr1, hm⟩, h8, h9⟩
    exact ⟨⟨best, bu⟩, hm, ⟨hg, hb, h10, hr1⟩, hb.2.1, h8, h9⟩

/-! ### The two kinds of passes -/

/-- the bit bound used by the cleaning subroutine -/
def Kb (PV : Program) (n T0 : ℕ) : ℕ := Sim.maxLit PV + n + T0 + 1

theorem Kb_bound (PV : Program) (n T0 : ℕ) (x : ℕ × ℕ)
    (h1 : x.1 ≤ (Sim.maxLit PV + n) * 2 ^ T0) (h2 : x.2 ≤ (Sim.maxLit PV + n) * 2 ^ T0) :
    x.1 + x.2 < 2 ^ Kb PV n T0 := by
  have h := Nat.lt_two_pow_self (n := Sim.maxLit PV + n)
  have h3 : (Sim.maxLit PV + n) * 2 ^ T0 < 2 ^ (Sim.maxLit PV + n) * 2 ^ T0 :=
    Nat.mul_lt_mul_of_pos_right h (Nat.two_pow_pos _)
  unfold Kb
  rw [pow_succ, pow_add]
  omega

theorem stable_WF (W : List ℕ) (h : ∀ d ∈ W, d ≠ 1 ∧ d ≠ 2) : Stable (fun N _ _ => WF N) W := by
  intro N R O d x hd hw
  obtain ⟨h1, h2⟩ := h d hd
  exact ⟨by rw [Function.update_of_ne (Ne.symm h1)]; exact hw.1,
    by rw [Function.update_of_ne (Ne.symm h2)]; exact hw.2⟩

theorem simStable_WF : Sim.SimStable (fun N _ _ => WF N) := by
  constructor
  · intro N R O d x hd hw
    exact stable_WF [d] (by simp; omega) N R O d x (by simp) hw
  · intro N R O d x _ hw; exact hw

def BcbM (n K : ℕ) : ℕ := Bclean K + (Beval n + 11)
def BcbS (n K : ℕ) : ℕ := Bclean K + (Beval n + 6)

theorem HT_passM (hV : ∀ v ∈ V, IsTernary v) (PV : Program) (T0 : ℕ)
    (hT0 : PV.IsHalted (Sim.stt PV n T0))
    (hOV : ∀ y ∈ (Sim.stt PV n T0).output, vectorOfMasks n y.1 y.2 ∈ V) :
    HT P (inp1 f p) (Sim.simPass PV cbM) (fun N R O => WF N ∧ IM V f [] N R O)
      (fun N R O => WF N ∧ IM V f (Sim.stt PV n T0).output N R O)
      (Sim.Bsim PV T0 (BcbM n (Kb PV n T0))) := by
  apply Sim.HT_sim PV T0 cbM WM WMR (IM V f) (BcbM n (Kb PV n T0)) (fun N _ _ => WF N) hT0
  · intro d hd; simp [WM, WC, WE] at hd; omega
  · intro d hd; simp [WMR, WER] at hd; omega
  · intro ℓ x Gc hx1 hx2 hpre hGs hGr hGwf
    exact HT_cbM V f p hV (Kb PV n T0) (by unfold Kb; omega) ℓ x Gc (Kb_bound PV n T0 x hx1 hx2)
      (hOV x (hpre.subset (by simp))) hGs hGr hGwf
  · exact simStable_WF
  · exact stable_WF _ (by simp)
  · exact stable_WF _ (by intro d hd; simp [WM, WC, WE] at hd; omega)
  · intro N R O d x _ hw; exact hw
  · intro ℓ
    constructor
    · intro N R O d x hd ⟨⟨h0, h3, h22, h6⟩, fl, M, h24, hr0, hm⟩
      refine ⟨⟨?_, ?_, ?_, h6⟩, fl, M, ?_, hr0, hm⟩ <;>
        rw [Function.update_of_ne (by omega)] <;> assumption
    · intro N R O d x hd ⟨⟨h0, h3, h22, h6⟩, fl, M, h24, hr0, hm⟩
      refine ⟨⟨h0, h3, h22, ?_⟩, fl, M, h24, ?_, hm⟩ <;>
        rw [Function.update_of_ne (by omega)] <;> assumption
  · intro ℓ N R O d x hd ⟨⟨h0, h3, h22, h6⟩, fl, M, h24, hr0, hm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    refine ⟨⟨?_, ?_, ?_, h6⟩, fl, M, ?_, hr0, hm⟩ <;>
      rw [Function.update_of_ne (by omega)] <;> assumption
  · intro N R O h; exact h

theorem HT_passS (hV : ∀ v ∈ V, IsTernary v) (PV : Program) (T0 : ℕ)
    (hT0 : PV.IsHalted (Sim.stt PV n T0))
    (hOV : ∀ y ∈ (Sim.stt PV n T0).output, vectorOfMasks n y.1 y.2 ∈ V)
    (Mv : ℝ) (s i : ℕ) (hs : s < 2 ^ n) :
    HT P (inp1 f p) (Sim.simPass PV cbS)
      (fun N R O => (WF N ∧ N 5 = i) ∧ IS V f p Mv s i [] N R O)
      (fun N R O => (WF N ∧ N 5 = i) ∧ IS V f p Mv s i (Sim.stt PV n T0).output N R O)
      (Sim.Bsim PV T0 (BcbS n (Kb PV n T0))) := by
  apply Sim.HT_sim PV T0 cbS WS WSR (IS V f p Mv s i) (BcbS n (Kb PV n T0))
    (fun N _ _ => WF N ∧ N 5 = i) hT0
  · intro d hd; simp [WS, WC, WE] at hd; omega
  · intro d hd; simp [WSR, WER] at hd; omega
  · intro ℓ x Gc hx1 hx2 hpre hGs hGr hGwf
    exact HT_cbS V f p hV Mv s i hs (Kb PV n T0) (by unfold Kb; omega) ℓ x Gc
      (Kb_bound PV n T0 x hx1 hx2) (hOV x (hpre.subset (by simp))) hGs hGr hGwf
  · constructor
    · intro N R O d x hd ⟨hw, h5⟩
      exact ⟨stable_WF [d] (by simp; omega) N R O d x (by simp) hw,
        by rw [Function.update_of_ne (by omega)]; exact h5⟩
    · intro N R O d x _ hw; exact hw
  · intro N R O d x hd ⟨hw, h5⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    exact ⟨stable_WF [d] (by simp; omega) N R O d x (by simp) hw,
      by rw [Function.update_of_ne (by omega)]; exact h5⟩
  · intro N R O d x hd ⟨hw, h5⟩
    have hd' := hd
    simp [WS, WC, WE] at hd'
    exact ⟨stable_WF [d] (by simp; omega) N R O d x (by simp) hw,
      by rw [Function.update_of_ne (by omega)]; exact h5⟩
  · intro N R O d x _ hw; exact hw
  · intro ℓ
    constructor
    · intro N R O d x hd ⟨⟨h0, h3, h22, hr0, h6⟩, best, bu, h10, hr1, hm⟩
      refine ⟨⟨?_, ?_, ?_, hr0, h6⟩, best, bu, ?_, hr1, hm⟩ <;>
        rw [Function.update_of_ne (by omega)] <;> assumption
    · intro N R O d x hd ⟨⟨h0, h3, h22, hr0, h6⟩, best, bu, h10, hr1, hm⟩
      refine ⟨⟨h0, h3, h22, ?_, ?_⟩, best, bu, h10, ?_, hm⟩ <;>
        rw [Function.update_of_ne (by omega)] <;> assumption
  · intro ℓ N R O d x hd ⟨⟨h0, h3, h22, hr0, h6⟩, best, bu, h10, hr1, hm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    refine ⟨⟨?_, ?_, ?_, hr0, h6⟩, best, bu, ?_, hr1, hm⟩ <;>
      rw [Function.update_of_ne (by omega)] <;> assumption
  · intro N R O h; exact h.1

end
end S51
end DemandTypeContracts


/-! # Theorem 5.1: the whole program -/

open scoped BigOperators

namespace DemandTypeContracts
namespace S51
open RAM Alg Bits

section
variable {n : ℕ} (V : Cover n) (f : Valuation n) (p : Price n) (PV : Program)
variable {P : Program}

/-- one stage of Algorithm 1: evaluate `S` itself, then scan the simulated cover -/
def stage51 : Cmd :=
  .seq (line [.natAdd 22 5 2, .natAdd 8 1 1, .natAdd 9 1 1]) (.seq evalCmd
    (.seq (line [.natAdd 10 17 1, .realAdd 1 5 6])
      (.seq (Sim.simPass PV cbS) (line [.natAdd 0 10 1, .natAdd 5 5 2]))))

def JT (Mv : ℝ) (m : ℕ) : Assn := fun N R O =>
  (WF N ∧ N 3 = n ∧ R 0 = Mv ∧ R 6 = 0) ∧ N 5 + m = n ∧ N 0 < 2 ^ n ∧
    TrInv V f p Mv (N 5) (N 0)

def Bstage51 (n T0 : ℕ) : ℕ :=
  3 + (Beval n + (2 + (Sim.Bsim PV T0 (BcbS n (Kb PV n T0)) + 2)))

theorem HT_stage51 (hV : ∀ v ∈ V, IsTernary v) (T0 : ℕ) (hT0 : PV.IsHalted (Sim.stt PV n T0))
    (hOV : ∀ y ∈ (Sim.stt PV n T0).output, vectorOfMasks n y.1 y.2 ∈ V)
    (hLV : {v | v ∈ vecs n (Sim.stt PV n T0).output} = V) (Mv : ℝ) (m : ℕ) :
    HT P (inp1 f p) (stage51 PV) (fun N R O => JT V f p Mv m N R O ∧ N 5 < N 3)
      (fun N R O => ∃ m' < m, JT V f p Mv m' N R O) (Bstage51 PV n T0) := by
  apply (HT.exists_pre (α := ℕ × ℕ) (Pre := fun x N R O =>
      (x.1 < n ∧ x.1 + m = n ∧ x.2 < 2 ^ n ∧ TrInv V f p Mv x.1 x.2) ∧
      ((WF N ∧ N 3 = n ∧ R 0 = Mv ∧ R 6 = 0) ∧ N 5 = x.1 ∧ N 0 = x.2))
      ?_).conseq ?_ (fun _ _ _ h => h) le_rfl
  · rintro ⟨i, s⟩
    apply Alg.HT_pure
    rintro ⟨hi, him, hs, htr⟩
    set QE : Assn := fun N R O => WF N ∧ N 5 = i with hQE
    have hQEs : Stable QE WE := by
      intro N R O d x hd ⟨hw, h5⟩
      simp only [WE, List.mem_cons, List.not_mem_nil, or_false] at hd
      exact ⟨stable_WF [d] (by simp; omega) N R O d x (by simp) hw,
        by rw [Function.update_of_ne (by omega)]; exact h5⟩
    have hQEr : StableR QE WER := fun N R O d x _ h => h
    have sa : HT P (inp1 f p) (line [.natAdd 22 5 2, .natAdd 8 1 1, .natAdd 9 1 1])
        (fun N R O => (WF N ∧ N 3 = n ∧ R 0 = Mv ∧ R 6 = 0) ∧ N 5 = i ∧ N 0 = s)
        (EFrame QE s 0 0 n (i + 1) Mv) 3 := by
      apply HT_line' _ (by simp [IsBasic]) _ le_rfl
      rintro N R O ⟨⟨hw, h3, hr0, hr6⟩, h5, h0⟩
      simp only [wpL, wp, sat, Instr.exec]
      exact ⟨⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h5]⟩, by simp [h0],
        by simp [hw.1], by simp [hw.1], by simp [h3], by simp [h5, hw.2], hr0, hr6⟩
    have sb := HT_eval (P := P) (inp := inp1 f p) hQEs hQEr (fun N R O h => h.1) s 0 0 n
      (i + 1) Mv hs (by positivity) (by positivity)
    have sc : HT P (inp1 f p) (line [.natAdd 10 17 1, .realAdd 1 5 6])
        (fun N R O => EFrame QE s 0 0 n (i + 1) Mv N R O ∧ N 17 = rsum (tf s 0 0) n ∧
          N 18 = rsum (bd s 0 0) n ∧
          R 4 = (inp1 f p).oracle (bundleOfMask n (rsum (tf s 0 0) n)) ∧
          R 5 = R 4 - csum (tf s 0 0) (pr (inp1 f p).reals Mv (i + 1)) 0 n)
        (fun N R O => (WF N ∧ N 5 = i) ∧ IS V f p Mv s i [] N R O) 2 := by
      apply HT_line' _ (by simp [IsBasic]) _ le_rfl
      rintro N R O ⟨⟨⟨hw, h5⟩, h0, h8, h9, h3, h22, hr0, hr6⟩, h17, h18, h4', h5'⟩
      have hu := util_eval1 f p Mv (i + 1) s 0 0 _ _ h4' h5'
      rw [bundle_tf_zero] at hu
      simp only [wpL, wp, sat, Instr.exec]
      refine ⟨⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h5]⟩, ⟨by simp [h0], by simp [h3],
        by simp [h22], by simp [hr0], by simp [hr6]⟩, _, _, rfl, rfl, ?_⟩
      refine ⟨by simp [h17, hw.1, rsum_lt], ?_, ?_, ?_, ?_⟩
      · simp [h17, hw.1, bundle_tf_zero]; exact Or.inl rfl
      · simp [h17, hw.1, bundle_tf_zero, hu, hr6]
      · simp [hu, hr6]
      · simp
    have sd := HT_passS (P := P) V f p hV PV T0 hT0 hOV Mv s i hs
    have se : HT P (inp1 f p) (line [.natAdd 0 10 1, .natAdd 5 5 2])
        (fun N R O => (WF N ∧ N 5 = i) ∧ IS V f p Mv s i (Sim.stt PV n T0).output N R O)
        (fun N R O => ∃ m' < m, JT V f p Mv m' N R O) 2 := by
      apply HT_line' _ (by simp [IsBasic]) _ le_rfl
      rintro N R O ⟨⟨hw, h5⟩, ⟨h0, h3, h22, hr0, hr6⟩, best, bu, h10, hr1, hS⟩
      rw [← length_vecs n] at hS
      have htr' := ext_trace V f p _ hLV Mv i s best bu htr hS
      simp only [wpL, wp, sat, Instr.exec]
      refine ⟨m - 1, by omega, ⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h3], hr0, hr6⟩,
        by simp [h5, hw.2]; omega, by simp [hw.1, h10]; exact hS.1, ?_⟩
      simp [h5, hw.1, hw.2, h10]
      exact htr'
    exact HT_seq sa (HT_seq sb (HT_seq sc (HT_seq sd se)))
  · rintro N R O ⟨⟨hb, h5m, h0, htr⟩, hlt⟩
    exact ⟨⟨N 5, N 0⟩, ⟨by rw [← hb.2.1]; exact hlt, h5m, h0, htr⟩, hb, rfl, rfl⟩

def prog51 : Cmd :=
  .seq (line [.natConst 2 1, .readDim 3]) (.seq (Sim.simPass PV cbM)
    (.seq (line [.natConst 5 0]) (.whileN 5 3 (stage51 PV))))

def Btot51 (n T0 : ℕ) : ℕ :=
  2 + (Sim.Bsim PV T0 (BcbM n (Kb PV n T0)) + (1 + (n * (Bstage51 PV n T0 + 2) + 2)))

def FinalPost51 : Assn := fun N R O =>
  ∃ Mv, IsMaximumOn f ({S | S ∈ adjacentBundles V ∅ ∧ S ≠ ∅}) Mv ∧
    ∃ m', JT V f p Mv m' N R O ∧ ¬ N 5 < N 3

theorem HT_prog51 (hn : 0 < n) (hV : ∀ v ∈ V, IsTernary v) (hf : facetNormals f ⊆ V) (T0 : ℕ)
    (hT0 : PV.IsHalted (Sim.stt PV n T0))
    (hOV : ∀ y ∈ (Sim.stt PV n T0).output, vectorOfMasks n y.1 y.2 ∈ V)
    (hLV : {v | v ∈ vecs n (Sim.stt PV n T0).output} = V) :
    HT P (inp1 f p) (prog51 PV) (fun N R O => N = (fun _ => 0) ∧ R = (fun _ => 0))
      (FinalPost51 V f p) (Btot51 PV n T0) := by
  have s0 : HT P (inp1 f p) (line [.natConst 2 1, .readDim 3])
      (fun N R O => N = (fun _ => 0) ∧ R = (fun _ => 0))
      (fun N R O => WF N ∧ IM V f [] N R O) 2 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨rfl, rfl⟩
    simp only [wpL, wp, sat, Instr.exec]
    refine ⟨⟨by simp, by simp⟩, ⟨by simp, by simp, by simp, by simp⟩, 0, 0, by simp, by simp,
      Or.inl ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩⟩
  have s1 := HT_passM (P := P) V f p hV PV T0 hT0 hOV
  have s2 : HT P (inp1 f p) (.seq (line [.natConst 5 0]) (.whileN 5 3 (stage51 PV)))
      (fun N R O => WF N ∧ IM V f (Sim.stt PV n T0).output N R O) (FinalPost51 V f p)
      (1 + (n * (Bstage51 PV n T0 + 2) + 2)) := by
    apply (HT.exists_pre (α := ℝ) (Pre := fun Mv N R O =>
      IsMaximumOn f ({S | S ∈ adjacentBundles V ∅ ∧ S ≠ ∅}) Mv ∧
      ((WF N ∧ N 3 = n ∧ R 0 = Mv ∧ R 6 = 0) ∧ N 0 = 0)) ?_).conseq ?_
      (fun _ _ _ h => h) le_rfl
    · intro Mv
      apply Alg.HT_pure
      intro hmax
      have l0 : HT P (inp1 f p) (line [.natConst 5 0])
          (fun N R O => (WF N ∧ N 3 = n ∧ R 0 = Mv ∧ R 6 = 0) ∧ N 0 = 0)
          (JT V f p Mv n) 1 := by
        apply HT_line' _ (by simp [IsBasic]) _ le_rfl
        rintro N R O ⟨⟨hw, h3, hr0, hr6⟩, h0⟩
        simp only [wpL, wp, sat, Instr.exec]
        refine ⟨⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h3], hr0, hr6⟩, by simp,
          by simp [h0], ?_⟩
        refine ⟨fun _ => ∅, rfl, fun j hj => absurd hj (by simp), ?_⟩
        simp [h0, bundleOfMask_zero]
      have lw := HT_while (P := P) (inp := inp1 f p) (a := 5) (b := 3) (J := JT V f p Mv)
        (HT_stage51 V f p PV hV T0 hT0 hOV hLV Mv) (fun m N R O h => h.1.1) n
      exact HT_seq l0 (lw.conseq (fun _ _ _ h => h) (fun N R O h => ⟨Mv, hmax, h⟩) le_rfl)
    · rintro N R O ⟨hw, ⟨h0, h3, h22, hr6⟩, fl, M, h24, hr0, hm⟩
      rw [← length_vecs n] at hm
      exact ⟨R 0, by rw [hr0]; exact mpass_max V f _ hn hf hLV fl M hm, ⟨hw, h3, rfl, hr6⟩, h0⟩
  exact (HT_seq s0 (HT_seq s1 s2)).conseq (fun _ _ _ h => h) (fun _ _ _ h => h)
    (by simp [Btot51])

end
end S51
end DemandTypeContracts


/-! # Corollary 5.2: pure facts about the agent's upper envelope

The agent's utility at a linear contract `α` is the affine function
`α ↦ α f(S) - c(S)` of `α`; the upper envelope of these `2^n` lines governs best responses. -/

open scoped BigOperators

namespace DemandTypeContracts
namespace Env

variable {n : ℕ}

/-! ### Scaling the valuation -/

theorem demandSet_scale (f : Valuation n) (A : ℝ) (hA : 0 < A) (q : Price n) :
    demandSet (fun S => A * f S) (fun i => A * q i) = demandSet f q := by
  ext S
  simp only [demandSet, Set.mem_setOf_eq, IsDemanded, buyerUtility, bundleCost]
  have key : ∀ T : Bundle n, A * f T - ∑ i ∈ T, A * q i = A * (f T - ∑ i ∈ T, q i) := by
    intro T; rw [← Finset.mul_sum]; ring
  simp only [key]
  constructor
  · intro h T; exact le_of_mul_le_mul_left (h T) hA
  · intro h T; exact mul_le_mul_of_nonneg_left (h T) hA.le

theorem locus_scale (f : Valuation n) (A : ℝ) (hA : 0 < A) (q : Price n) :
    (fun i => A * q i) ∈ locus (fun S => A * f S) ↔ q ∈ locus f := by
  simp only [locus, Set.mem_setOf_eq, demandSet_scale f A hA q]

theorem facetNormal_of_scale (f : Valuation n) (A : ℝ) (hA : 0 < A) (v : SignedVector n)
    (h : IsFacetNormal (fun S => A * f S) v) : IsFacetNormal f v := by
  obtain ⟨ht, hv0, p, ε, hε, hp⟩ := h
  refine ⟨ht, hv0, fun i => p i / A, ε / A, div_pos hε hA, fun q hq => ?_⟩
  have hAq : (fun i => A * q i) = A • q := rfl
  have hp' : p = A • (fun i => p i / A) := by
    funext i; simp only [Pi.smul_apply, smul_eq_mul]; field_simp
  have hd : dist (fun i => A * q i) p < ε := by
    rw [hAq, hp', dist_smul₀, Real.norm_eq_abs, abs_of_pos hA]
    rwa [lt_div_iff₀' hA] at hq
  have := hp _ hd
  rw [locus_scale f A hA q] at this
  rw [this]
  simp only [normalDot, Pi.sub_apply]
  have e : ∑ i, (A * q i - p i) * (v i : ℝ) = A * ∑ i, (q i - p i / A) * (v i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    field_simp
  rw [e]
  constructor
  · intro h0; exact (mul_eq_zero.mp h0).resolve_left hA.ne'
  · intro h0; rw [h0, mul_zero]

theorem demandType_scale (V : Cover n) (f : Valuation n) (hf : f ∈ demandType V) (A : ℝ)
    (hA : 0 < A) : (fun S => A * f S) ∈ demandType V := by
  refine ⟨fun S => mul_nonneg hA.le (hf.1 S), fun v hv => hf.2 ?_⟩
  exact facetNormal_of_scale f A hA v hv

theorem agent_of_demanded (f : Valuation n) (c : Price n) (A : ℝ) (S : Bundle n)
    (h : IsDemanded (fun S => A * f S) c S) : IsAgentBestResponse f c A S := by
  intro T; exact h T

end Env
end DemandTypeContracts

namespace DemandTypeContracts
namespace Env

variable {n : ℕ} (f : Valuation n) (c : Price n)

/-- the agent's utility is affine in the contract -/
theorem agentUtility_affine (α β : ℝ) (S T : Bundle n) :
    (agentUtility f c β T - agentUtility f c β S) =
      (agentUtility f c α T - agentUtility f c α S) + (β - α) * (f T - f S) := by
  simp only [agentUtility]; ring

/-- (W1) a bundle optimal at two contracts is optimal in between -/
theorem br_between {a b β : ℝ} (L : Bundle n) (ha : IsAgentBestResponse f c a L)
    (hb : IsAgentBestResponse f c b L) (hab : a ≤ β) (hβb : β ≤ b) :
    IsAgentBestResponse f c β L := by
  intro T
  have h1 := ha T
  have h2 := hb T
  simp only [agentUtility] at *
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact h1
  have t : 0 ≤ (β - a) / (b - a) := div_nonneg (by linarith) (by linarith)
  have t1 : (β - a) / (b - a) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have e : β = a + (β - a) / (b - a) * (b - a) := by
    rw [div_mul_cancel₀ _ (by linarith : b - a ≠ 0)]; ring
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left (sub_nonneg.mpr h2) t,
    mul_le_mul_of_nonneg_left (sub_nonneg.mpr h1) (sub_nonneg.mpr t1)]

/-- (W2) slopes of the optimal lines at `β` are bounded by the slope of a line optimal at `β`
and at a larger contract -/
theorem slope_le {β b : ℝ} (L T : Bundle n) (hL : IsAgentBestResponse f c b L)
    (hT : IsAgentBestResponse f c β T) (hLβ : IsAgentBestResponse f c β L) (hβb : β < b) :
    f T ≤ f L := by
  have e1 := hL T
  have e2 := hLβ T
  have e3 := hT L
  have := agentUtility_affine f c β b L T
  nlinarith

/-- the kink lemma: if `R` is optimal at `t1` but beaten at `t0 < t1`, then at some
`γ ∈ (t0, t1]` the bundle `R` and a bundle of different value are both optimal -/
theorem kink {t0 t1 : ℝ} (h01 : t0 < t1) (R : Bundle n) (hR : IsAgentBestResponse f c t1 R)
    (S : Bundle n) (hS : agentUtility f c t0 R < agentUtility f c t0 S) :
    ∃ γ, t0 < γ ∧ γ ≤ t1 ∧ ∃ T, IsAgentBestResponse f c γ R ∧
      IsAgentBestResponse f c γ T ∧ f T ≠ f R := by
  set Λ := Finset.univ.filter (fun T : Bundle n => agentUtility f c t0 R < agentUtility f c t0 T)
  have hΛ : Λ.Nonempty := ⟨S, by simp [Λ, hS]⟩
  -- every bundle of `Λ` has a smaller slope than `R`
  have hslope : ∀ T ∈ Λ, f T < f R := by
    intro T hT
    simp only [Λ, Finset.mem_filter, Finset.mem_univ, true_and] at hT
    have e1 := hR T
    have := agentUtility_affine f c t0 t1 R T
    nlinarith
  -- the crossing point with `R`
  set cr : Bundle n → ℝ := fun T =>
    t0 + (agentUtility f c t0 T - agentUtility f c t0 R) / (f R - f T)
  obtain ⟨T0, hT0, hmax⟩ := Λ.exists_max_image cr hΛ
  have hs0 := hslope T0 hT0
  have hT0' : agentUtility f c t0 R < agentUtility f c t0 T0 := by
    simpa [Λ] using hT0
  have hpos : 0 < f R - f T0 := by linarith
  set γ := cr T0 with hγ
  have hγ0 : t0 < γ := by
    simp only [γ, cr]; have := div_pos (sub_pos.mpr hT0') hpos; linarith
  -- utilities of `T0` and `R` agree at `γ`
  have heq : agentUtility f c γ T0 = agentUtility f c γ R := by
    have := agentUtility_affine f c t0 γ R T0
    have hd : (γ - t0) * (f T0 - f R) = -(agentUtility f c t0 T0 - agentUtility f c t0 R) := by
      simp only [γ, cr]; field_simp; ring
    linarith
  have hγ1 : γ ≤ t1 := by
    by_contra hlt
    push_neg at hlt
    have e1 := hR T0
    have := agentUtility_affine f c γ t1 R T0
    nlinarith
  -- `R` is optimal at `γ`
  have hRγ : IsAgentBestResponse f c γ R := by
    intro T'
    by_contra hgt
    push_neg at hgt
    by_cases h0 : agentUtility f c t0 R < agentUtility f c t0 T'
    · have hT'Λ : T' ∈ Λ := by simp [Λ, h0]
      have hle := hmax T' hT'Λ
      have hs' := hslope T' hT'Λ
      have hp' : 0 < f R - f T' := by linarith
      -- at its crossing point `T'` meets `R`; beyond it `T'` is below `R`
      have hcr : agentUtility f c (cr T') T' = agentUtility f c (cr T') R := by
        have := agentUtility_affine f c t0 (cr T') R T'
        have hd : (cr T' - t0) * (f T' - f R) =
            -(agentUtility f c t0 T' - agentUtility f c t0 R) := by
          simp only [cr]; field_simp; ring
        linarith
      have := agentUtility_affine f c (cr T') γ R T'
      nlinarith
    · push_neg at h0
      have e1 := hR T'
      have a1 := agentUtility_affine f c t0 γ R T'
      have a2 := agentUtility_affine f c γ t1 R T'
      have hsl : 0 < f T' - f R := by nlinarith
      nlinarith
  refine ⟨γ, hγ0, hγ1, T0, hRγ, ?_, hs0.ne⟩
  intro T'; rw [heq]; exact hRγ T'

/-- a contract in `(0,1)` with two optimal bundles of different value is critical -/
theorem mem_critical {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (S T : Bundle n)
    (hS : IsAgentBestResponse f c x S) (hT : IsAgentBestResponse f c x T) (hne : f S ≠ f T) :
    x ∈ criticalValues f c :=
  ⟨⟨hx0, hx1⟩, S, T, hS, hT, hne⟩

/-- the principal's utility on a piece of the envelope -/
theorem principal_bound (hf0 : ∀ S, 0 ≤ f S) {a b β : ℝ} (L T : Bundle n)
    (ha : IsAgentBestResponse f c a L) (hb : IsAgentBestResponse f c b L) (hab : a ≤ β)
    (hβb : β < b) (hb1 : b ≤ 1) (hT : IsAgentBestResponse f c β T) :
    (1 - β) * f T ≤ (1 - a) * f L := by
  have hLβ := br_between f c L ha hb hab hβb.le
  have hs := slope_le f c L T hb hT hLβ hβb
  have h1 : (1 - β) * f T ≤ (1 - β) * f L := mul_le_mul_of_nonneg_left hs (by linarith)
  have h2 : (1 - β) * f L ≤ (1 - a) * f L := mul_le_mul_of_nonneg_right (by linarith) (hf0 L)
  linarith

/-- an optimal bundle with the largest value (tie-breaking in favour of the principal) -/
theorem exists_tieBroken (α : ℝ) (L : Bundle n) (hL : IsAgentBestResponse f c α L) :
    ∃ S, IsTieBrokenBestResponse f c α S ∧ f L ≤ f S := by
  classical
  set B := Finset.univ.filter (fun S : Bundle n => IsAgentBestResponse f c α S)
  have hB : B.Nonempty := ⟨L, by simp [B, hL]⟩
  obtain ⟨S, hS, hmax⟩ := B.exists_max_image f hB
  have hS' : IsAgentBestResponse f c α S := by simpa [B] using hS
  refine ⟨S, ⟨hS', fun T hT => hmax T (by simp [B, hT])⟩, hmax L (by simp [B, hL])⟩

end Env
end DemandTypeContracts


/-! # Corollary 5.2: the demand subroutine at a scaled valuation

For a contract `α > 0` held in the real register `R 7`, the agent's best response to `α` is a
demanded bundle of the valuation `α f` at the prices `c`. The passes of Theorem 5.1 are rerun with
the evaluation subroutine followed by a multiplication of the queried value by `R 7`. -/

open scoped BigOperators

namespace DemandTypeContracts
namespace S52
open RAM Alg Bits S51

def gA {n : ℕ} (f : Valuation n) (A : ℝ) : Valuation n := fun S => A * f S

def evalCmdA : Cmd := .seq evalCmd (line [.realSub 2 4 5, .realMul 4 4 7, .realSub 5 4 2])

def BevalA (nn : ℕ) : ℕ := Beval nn + 3

section
variable {P : Program} {n : ℕ} {inp : OracleInput n}

theorem HT_evalA {Q : Assn} (hQ : Stable Q WE) (hQR : StableR Q WER)
    (hwf : ∀ N R O, Q N R O → WF N) (A : ℝ) (hA : ∀ N R O, Q N R O → R 7 = A)
    (s pm nm nn k : ℕ) (Mv : ℝ) (hs : s < 2 ^ nn) (hpm : pm < 2 ^ nn) (hnm : nm < 2 ^ nn) :
    HT P inp evalCmdA (EFrame Q s pm nm nn k Mv)
      (fun N R O => EFrame Q s pm nm nn k Mv N R O ∧ N 17 = rsum (tf s pm nm) nn ∧
        N 18 = rsum (bd s pm nm) nn ∧
        R 4 = A * inp.oracle (bundleOfMask n (rsum (tf s pm nm) nn)) ∧
        R 5 = R 4 - csum (tf s pm nm) (pr inp.reals Mv k) 0 nn) (BevalA nn) := by
  have e := HT_eval (P := P) (inp := inp) hQ hQR hwf s pm nm nn k Mv hs hpm hnm
  have hQFR : StableR (EFrame Q s pm nm nn k Mv) WER := EFrame_stableR hQR s pm nm nn k Mv
  have l : HT P inp (line [.realSub 2 4 5, .realMul 4 4 7, .realSub 5 4 2])
      (fun N R O => EFrame Q s pm nm nn k Mv N R O ∧ N 17 = rsum (tf s pm nm) nn ∧
        N 18 = rsum (bd s pm nm) nn ∧
        R 4 = inp.oracle (bundleOfMask n (rsum (tf s pm nm) nn)) ∧
        R 5 = R 4 - csum (tf s pm nm) (pr inp.reals Mv k) 0 nn)
      (fun N R O => EFrame Q s pm nm nn k Mv N R O ∧ N 17 = rsum (tf s pm nm) nn ∧
        N 18 = rsum (bd s pm nm) nn ∧
        R 4 = A * inp.oracle (bundleOfMask n (rsum (tf s pm nm) nn)) ∧
        R 5 = R 4 - csum (tf s pm nm) (pr inp.reals Mv k) 0 nn) 3 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨hq, h17, h18, h4, h5⟩
    have h7 := hA _ _ _ hq.1
    simp only [wpL, wp, sat, Instr.exec]
    refine ⟨hQFR _ _ _ 5 _ (by simp [WER]) (hQFR _ _ _ 4 _ (by simp [WER])
      (hQFR _ _ _ 2 _ (by simp [WER]) hq)), h17, h18, ?_, ?_⟩
    · simp [h4, h7, mul_comm]
    · simp [h4, h5, h7]
  exact (HT_seq e l).conseq (fun _ _ _ h => h) (fun _ _ _ h => h) (by simp [BevalA])

end

section
variable {n : ℕ} (V : Cover n) (f : Valuation n) (p : Price n) (A : ℝ)
variable {P : Program}

theorem util_evalA (Mv : ℝ) (k s pm nm : ℕ) (r4 r5 : ℝ)
    (h4 : r4 = A * (inp1 f p).oracle (bundleOfMask n (rsum (tf s pm nm) n)))
    (h5 : r5 = r4 - csum (tf s pm nm) (pr (inp1 f p).reals Mv k) 0 n) :
    r5 = buyerUtility (gA f A) (stagedPrice p Mv k) (bundleOfMask n (rsum (tf s pm nm) n)) := by
  rw [h5, h4]
  simp only [inp1, buyerUtility, gA]
  rw [csum_eq_cost]

/-! ### The callback of line 1 (the maximum `M`) -/

def cbMA : Cmd := .seq clean (.seq evalCmdA mupd)

def IMA (ℓ : List (ℕ × ℕ)) : Assn := fun N R O =>
  (N 0 = 0 ∧ N 3 = n ∧ N 22 = 0 ∧ R 6 = 0 ∧ R 7 = A) ∧
    ∃ fl M, N 24 = fl ∧ R 0 = M ∧ MInv V (gA f A) (vecs n ℓ) ℓ.length fl M


theorem HT_cbMA (hV : ∀ v ∈ V, IsTernary v) (K : ℕ) (hnK : n ≤ K) (ℓ : List (ℕ × ℕ))
    (x : ℕ × ℕ) (Gc : Assn) (hK : x.1 + x.2 < 2 ^ K) (hxV : vectorOfMasks n x.1 x.2 ∈ V)
    (hGs : Stable Gc WM) (hGr : StableR Gc WMR) (hGwf : ∀ N R O, Gc N R O → WF N) :
    HT P (inp1 f p) cbMA (fun N R O => Gc N R O ∧ IMA V f A ℓ N R O ∧ N 8 = x.1 ∧ N 9 = x.2)
      (fun N R O => Gc N R O ∧ IMA V f A (ℓ ++ [x]) N R O) (Bclean K + (BevalA n + 11)) := by
  set v := vectorOfMasks n x.1 x.2 with hvdef
  set L := vecs n (ℓ ++ [x]) with hL
  set cnt := ℓ.length
  have hLc : L[cnt]! = v := vecs_last n ℓ x
  have hv : L[cnt]! ∈ V := by rw [hLc]; exact hxV
  apply (HT.exists_pre (α := ℕ × ℝ) (Pre := fun y N R O =>
    MInv V (gA f A) (vecs n ℓ) cnt y.1 y.2 ∧ ((Gc N R O ∧ (N 0 = 0 ∧ N 3 = n ∧ N 22 = 0 ∧
      R 6 = 0 ∧ R 7 = A) ∧ N 24 = y.1 ∧ R 0 = y.2) ∧ N 3 = n ∧ N 8 = x.1 ∧ N 9 = x.2)) ?_).conseq ?_
    (fun _ _ _ h => h) le_rfl
  · rintro ⟨fl, M⟩
    apply Alg.HT_pure
    intro hm0
    have hm : MInv V (gA f A) L cnt fl M := by
      rw [hL, vecs_append]
      exact MInv_append V (gA f A) _ _ cnt fl M hm0 (by rw [length_vecs])
    set Qc : Assn := fun N R O => Gc N R O ∧ (N 0 = 0 ∧ N 3 = n ∧ N 22 = 0 ∧ R 6 = 0 ∧
      R 7 = A) ∧ N 24 = fl ∧ R 0 = M with hQc
    have hQcs : Stable Qc WC := by
      intro N R O d y hd ⟨hg, ⟨h0, h3, h22, h6, h7⟩, h24, hr0⟩
      have hd' : d ∈ WM := by simp [WM]; exact Or.inl hd
      simp only [WC, List.mem_cons, List.not_mem_nil, or_false] at hd
      refine ⟨hGs _ _ _ _ _ hd' hg, ⟨?_, ?_, ?_, h6, h7⟩, ?_, hr0⟩ <;>
        rw [Function.update_of_ne (by omega)] <;> assumption
    have c1 := HT_clean (P := P) (inp := inp1 f p) (n := n) hQcs (fun N R O h => hGwf _ _ _ h.1)
      x.1 x.2 K hK hnK
    set pm := posMask v
    set nm := negMask v
    set QE : Assn := fun N R O => Gc N R O ∧ N 24 = fl ∧ R 7 = A with hQE
    have hQEs : Stable QE WE := by
      intro N R O d y hd ⟨hg, h24, h7⟩
      have hd' : d ∈ WM := by simp [WM]; exact Or.inr (Or.inl hd)
      simp only [WE, List.mem_cons, List.not_mem_nil, or_false] at hd
      exact ⟨hGs _ _ _ _ _ hd' hg, by rw [Function.update_of_ne (by omega)]; exact h24, h7⟩
    have hQEr : StableR QE WER := by
      intro N R O d y hd ⟨hg, h24, h7⟩
      have hd'' := hd
      simp only [WER, List.mem_cons, List.not_mem_nil, or_false] at hd''
      exact ⟨hGr _ _ _ _ _ (by simp [WMR]; exact Or.inl hd) hg, h24,
        by rw [Function.update_of_ne (by omega)]; exact h7⟩
    have c2 := HT_evalA (P := P) (inp := inp1 f p) hQEs hQEr (fun N R O h => hGwf _ _ _ h.1)
      A (fun N R O h => h.2.2) 0 pm nm n 0 M (by positivity) (posMask_lt _) (negMask_lt _)
    set Q0 : Assn := fun N R O => Gc N R O ∧ N 0 = 0 ∧ N 3 = n ∧ N 22 = 0 ∧ R 6 = 0 ∧
      R 7 = A with hQ0
    have hQ0s : Stable Q0 [24] := by
      intro N R O d y hd ⟨hg, h0, h3, h22, h6, h7⟩
      simp only [List.mem_singleton] at hd; subst hd
      exact ⟨hGs _ _ _ _ _ (by simp [WM]) hg, by simp [h0], by simp [h3], by simp [h22], h6, h7⟩
    have hQ0r : StableR Q0 [0] := by
      intro N R O d y hd ⟨hg, h0, h3, h22, h6, h7⟩
      simp only [List.mem_singleton] at hd; subst hd
      exact ⟨hGr _ _ _ _ _ (by simp [WMR]) hg, h0, h3, h22, by simp [h6], by simp [h7]⟩
    have c3 := HT_mupd (P := P) (inp := inp1 f p) V (gA f A) L hV hQ0s hQ0r
      (fun N R O h => hGwf _ _ _ h.1) cnt fl M hm hv
    have c2' := c2.conseq (Pre' := fun N R O => Qc N R O ∧ N 3 = n ∧ N 8 = pm ∧ N 9 = nm)
      (by
        rintro N R O ⟨⟨hg, ⟨h0, h3, h22, h6, h7⟩, h24, hr0⟩, _, h8, h9⟩
        exact ⟨⟨hg, h24, h7⟩, h0, h8, h9, h3, h22, hr0, h6⟩)
      (Post' := fun N R O => Q0 N R O ∧ N 24 = fl ∧ R 0 = M ∧ R 6 = 0 ∧ N 17 = Tm 0 L[cnt]! ∧
        N 18 = rsum (bd 0 (posMask L[cnt]!) (negMask L[cnt]!)) n ∧
        R 4 = gA f A (bundleOfMask n (Tm 0 L[cnt]!)))
      (by
        rintro N R O ⟨⟨⟨hg, h24, h7⟩, h0, h8, h9, h3, h22, hr0, h6⟩, h17, h18, h4, _⟩
        refine ⟨⟨hg, h0, h3, h22, h6, h7⟩, h24, hr0, h6, ?_, ?_, ?_⟩
        · rw [hLc]; exact h17
        · rw [hLc]; exact h18
        · rw [hLc]; exact h4) le_rfl
    have c3' := c3.conseq (fun _ _ _ h => h) (Post' := fun N R O => Gc N R O ∧ IMA V f A (ℓ ++ [x]) N R O)
      (by
        rintro N R O ⟨⟨hg, h0, h3, h22, h6, h7⟩, hm'⟩
        refine ⟨hg, ⟨h0, h3, h22, h6, h7⟩, N 24, R 0, rfl, rfl, ?_⟩
        simpa [cnt, hL] using hm') le_rfl
    exact HT_seq c1 (HT_seq c2' c3')
  · rintro N R O ⟨hg, ⟨hb, fl, M, h24, hr0, hm⟩, h8, h9⟩
    exact ⟨⟨fl, M⟩, hm, ⟨hg, hb, h24, hr0⟩, hb.2.1, h8, h9⟩

/-! ### The callback of a stage -/

def cbSA : Cmd := .seq clean (.seq evalCmdA supd)

def ISA (Mv : ℝ) (s i : ℕ) (ℓ : List (ℕ × ℕ)) : Assn := fun N R O =>
  (N 0 = s ∧ N 3 = n ∧ N 22 = i + 1 ∧ R 0 = Mv ∧ R 6 = 0 ∧ R 7 = A) ∧
    ∃ best bu, N 10 = best ∧ R 1 = bu ∧ SInv V (gA f A) p (vecs n ℓ) Mv s (i + 1) ℓ.length best bu


theorem HT_cbSA (hV : ∀ v ∈ V, IsTernary v) (Mv : ℝ) (s i : ℕ) (hs : s < 2 ^ n) (K : ℕ)
    (hnK : n ≤ K) (ℓ : List (ℕ × ℕ))
    (x : ℕ × ℕ) (Gc : Assn) (hK : x.1 + x.2 < 2 ^ K) (hxV : vectorOfMasks n x.1 x.2 ∈ V)
    (hGs : Stable Gc WS) (hGr : StableR Gc WSR) (hGwf : ∀ N R O, Gc N R O → WF N) :
    HT P (inp1 f p) cbSA
      (fun N R O => Gc N R O ∧ ISA V f p A Mv s i ℓ N R O ∧ N 8 = x.1 ∧ N 9 = x.2)
      (fun N R O => Gc N R O ∧ ISA V f p A Mv s i (ℓ ++ [x]) N R O) (Bclean K + (BevalA n + 6)) := by
  set v := vectorOfMasks n x.1 x.2 with hvdef
  set L := vecs n (ℓ ++ [x]) with hL
  set cnt := ℓ.length
  have hLc : L[cnt]! = v := vecs_last n ℓ x
  have hv : L[cnt]! ∈ V := by rw [hLc]; exact hxV
  apply (HT.exists_pre (α := ℕ × ℝ) (Pre := fun y N R O =>
    SInv V (gA f A) p (vecs n ℓ) Mv s (i + 1) cnt y.1 y.2 ∧
      ((Gc N R O ∧ (N 0 = s ∧ N 3 = n ∧ N 22 = i + 1 ∧ R 0 = Mv ∧ R 6 = 0 ∧ R 7 = A) ∧
      N 10 = y.1 ∧ R 1 = y.2) ∧ N 3 = n ∧ N 8 = x.1 ∧ N 9 = x.2)) ?_).conseq ?_
    (fun _ _ _ h => h) le_rfl
  · rintro ⟨best, bu⟩
    apply Alg.HT_pure
    intro hm0
    have hm : SInv V (gA f A) p L Mv s (i + 1) cnt best bu := by
      rw [hL, vecs_append]
      exact SInv_append V (gA f A) p _ _ Mv s (i + 1) cnt best bu hm0 (by rw [length_vecs])
    set Qc : Assn := fun N R O => Gc N R O ∧ (N 0 = s ∧ N 3 = n ∧ N 22 = i + 1 ∧ R 0 = Mv ∧
      R 6 = 0 ∧ R 7 = A) ∧ N 10 = best ∧ R 1 = bu with hQc
    have hQcs : Stable Qc WC := by
      intro N R O d y hd ⟨hg, ⟨h0, h3, h22, hr0, h6, h7⟩, h10, hr1⟩
      have hd' : d ∈ WS := by simp [WS]; exact Or.inl hd
      simp only [WC, List.mem_cons, List.not_mem_nil, or_false] at hd
      refine ⟨hGs _ _ _ _ _ hd' hg, ⟨?_, ?_, ?_, hr0, h6, h7⟩, ?_, hr1⟩ <;>
        rw [Function.update_of_ne (by omega)] <;> assumption
    have c1 := HT_clean (P := P) (inp := inp1 f p) (n := n) hQcs (fun N R O h => hGwf _ _ _ h.1)
      x.1 x.2 K hK hnK
    set pm := posMask v
    set nm := negMask v
    set QE : Assn := fun N R O => Gc N R O ∧ N 10 = best ∧ R 1 = bu ∧ R 7 = A with hQE
    have hQEs : Stable QE WE := by
      intro N R O d y hd ⟨hg, h10, hr1, h7⟩
      have hd' : d ∈ WS := by simp [WS]; exact Or.inr (Or.inl hd)
      simp only [WE, List.mem_cons, List.not_mem_nil, or_false] at hd
      exact ⟨hGs _ _ _ _ _ hd' hg, by rw [Function.update_of_ne (by omega)]; exact h10, hr1, h7⟩
    have hQEr : StableR QE WER := by
      intro N R O d y hd ⟨hg, h10, hr1, h7⟩
      have hd' := hd
      simp only [WER, List.mem_cons, List.not_mem_nil, or_false] at hd'
      exact ⟨hGr _ _ _ _ _ (by simp [WSR]; exact Or.inl hd) hg, h10,
        by rw [Function.update_of_ne (by omega)]; exact hr1,
        by rw [Function.update_of_ne (by omega)]; exact h7⟩
    have c2 := HT_evalA (P := P) (inp := inp1 f p) hQEs hQEr (fun N R O h => hGwf _ _ _ h.1)
      A (fun N R O h => h.2.2.2) s pm nm n (i + 1) Mv hs (posMask_lt _) (negMask_lt _)
    set Q0 : Assn := fun N R O => Gc N R O ∧ N 0 = s ∧ N 3 = n ∧ N 22 = i + 1 ∧ R 0 = Mv ∧
      R 6 = 0 ∧ R 7 = A with hQ0
    have hQ0s : Stable Q0 [10] := by
      intro N R O d y hd ⟨hg, h0, h3, h22, hr0, h6⟩
      simp only [List.mem_singleton] at hd; subst hd
      exact ⟨hGs _ _ _ _ _ (by simp [WS]) hg, by simp [h0], by simp [h3], by simp [h22], hr0, h6⟩
    have hQ0r : StableR Q0 [1] := by
      intro N R O d y hd ⟨hg, h0, h3, h22, hr0, h6, h7⟩
      simp only [List.mem_singleton] at hd; subst hd
      exact ⟨hGr _ _ _ _ _ (by simp [WSR]) hg, h0, h3, h22, by simp [hr0], by simp [h6],
        by simp [h7]⟩
    have c3 := HT_supd (P := P) (inp := inp1 f p) V (gA f A) p L hV hQ0s hQ0r
      (fun N R O h => hGwf _ _ _ h.1) Mv s (i + 1) cnt best bu hs hm hv
    have c2' := c2.conseq (Pre' := fun N R O => Qc N R O ∧ N 3 = n ∧ N 8 = pm ∧ N 9 = nm)
      (by
        rintro N R O ⟨⟨hg, ⟨h0, h3, h22, hr0, h6, h7⟩, h10, hr1⟩, _, h8, h9⟩
        exact ⟨⟨hg, h10, hr1, h7⟩, h0, h8, h9, h3, h22, hr0, h6⟩)
      (Post' := fun N R O => Q0 N R O ∧ N 10 = best ∧ R 1 = bu ∧ R 6 = 0 ∧
        N 17 = Tm s L[cnt]! ∧ N 18 = rsum (bd s (posMask L[cnt]!) (negMask L[cnt]!)) n ∧
        R 5 = buyerUtility (gA f A) (stagedPrice p Mv (i + 1)) (bundleOfMask n (Tm s L[cnt]!)))
      (by
        rintro N R O ⟨⟨⟨hg, h10, hr1, h7⟩, h0, h8, h9, h3, h22, hr0, h6⟩, h17, h18, h4, h5⟩
        refine ⟨⟨hg, h0, h3, h22, hr0, h6, h7⟩, h10, hr1, h6, ?_, ?_, ?_⟩
        · rw [hLc]; exact h17
        · rw [hLc]; exact h18
        · rw [hLc]; exact util_evalA f p A Mv (i + 1) s pm nm _ _ h4 h5) le_rfl
    have c3' := c3.conseq (fun _ _ _ h => h)
      (Post' := fun N R O => Gc N R O ∧ ISA V f p A Mv s i (ℓ ++ [x]) N R O)
      (by
        rintro N R O ⟨⟨hg, h0, h3, h22, hr0, h6, h7⟩, hm'⟩
        refine ⟨hg, ⟨h0, h3, h22, hr0, h6, h7⟩, N 10, R 1, rfl, rfl, ?_⟩
        simpa [cnt, hL] using hm') le_rfl
    exact HT_seq c1 (HT_seq c2' c3')
  · rintro N R O ⟨hg, ⟨hb, best, bu, h10, hr1, hm⟩, h8, h9⟩
    exact ⟨⟨best, bu⟩, hm, ⟨hg, hb, h10, hr1⟩, hb.2.1, h8, h9⟩

end
end S52
end DemandTypeContracts


/-! # Corollary 5.2: the agent's best response as a subroutine

`dq PV` computes, for the contract `A > 0` held in `R 7`, a best response of the agent (a demanded
bundle of `A f` at the costs `c`), leaving every register outside its working set unchanged. -/

open scoped BigOperators

namespace DemandTypeContracts
namespace S52
open RAM Alg Bits S51

def BcbMA (n K : ℕ) : ℕ := Bclean K + (BevalA n + 11)
def BcbSA (n K : ℕ) : ℕ := Bclean K + (BevalA n + 6)

/-- natural registers written by the subroutine (besides the simulator's `28, 29, 30, ≥ 40`) -/
def WD : List ℕ := [0, 5, 10, 22, 24] ++ WC ++ WE
/-- real registers written by the subroutine (besides the simulator's `≥ 40`) -/
def WDR : List ℕ := [0, 1] ++ WER

section
variable {n : ℕ} (V : Cover n) (f : Valuation n) (p : Price n) (A : ℝ)
variable {P : Program}

/-- an outer frame preserved by the subroutine -/
structure OkFrame (Gx : Assn) : Prop where
  sim : Sim.SimStable Gx
  nat : Stable Gx WD
  real : StableR Gx WDR

theorem OkFrame.wm {Gx : Assn} (h : OkFrame Gx) : Stable Gx WM :=
  h.nat.mono (by intro d hd; simp only [WM, WD, WC, WE, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢; omega)

theorem OkFrame.ws {Gx : Assn} (h : OkFrame Gx) : Stable Gx WS :=
  h.nat.mono (by intro d hd; simp only [WS, WD, WC, WE, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢; omega)

theorem OkFrame.wmr {Gx : Assn} (h : OkFrame Gx) : StableR Gx WMR :=
  h.real.mono (by intro d hd; simp only [WMR, WDR, WER, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢; omega)

theorem OkFrame.wsr {Gx : Assn} (h : OkFrame Gx) : StableR Gx WSR :=
  h.real.mono (by intro d hd; simp only [WSR, WDR, WER, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd ⊢; omega)

theorem HT_passMA (hV : ∀ v ∈ V, IsTernary v) (PV : Program) (T0 : ℕ)
    (hT0 : PV.IsHalted (Sim.stt PV n T0))
    (hOV : ∀ y ∈ (Sim.stt PV n T0).output, vectorOfMasks n y.1 y.2 ∈ V)
    (Gx : Assn) (hGx : OkFrame Gx) :
    HT P (inp1 f p) (Sim.simPass PV cbMA)
      (fun N R O => (WF N ∧ Gx N R O) ∧ IMA V f A [] N R O)
      (fun N R O => (WF N ∧ Gx N R O) ∧ IMA V f A (Sim.stt PV n T0).output N R O)
      (Sim.Bsim PV T0 (BcbMA n (Kb PV n T0))) := by
  apply Sim.HT_sim PV T0 cbMA WM WMR (IMA V f A) (BcbMA n (Kb PV n T0))
    (fun N R O => WF N ∧ Gx N R O) hT0
  · intro d hd; simp [WM, WC, WE] at hd; omega
  · intro d hd; simp [WMR, WER] at hd; omega
  · intro ℓ x Gc hx1 hx2 hpre hGs hGr hGwf
    exact HT_cbMA V f p A hV (Kb PV n T0) (by unfold Kb; omega) ℓ x Gc
      (Kb_bound PV n T0 x hx1 hx2) (hOV x (hpre.subset (by simp))) hGs hGr hGwf
  · constructor
    · intro N R O d x hd ⟨hw, hg⟩
      exact ⟨simStable_WF.1 N R O d x hd hw, hGx.sim.1 N R O d x hd hg⟩
    · intro N R O d x hd ⟨hw, hg⟩
      exact ⟨hw, hGx.sim.2 N R O d x hd hg⟩
  · exact Stable.and (stable_WF _ (by simp))
      (hGx.wm.mono (by intro d hd; simp [WM, WC] at hd ⊢; omega))
  · exact Stable.and (stable_WF _ (by intro d hd; simp [WM, WC, WE] at hd; omega)) hGx.wm
  · exact StableR.and (fun _ _ _ _ _ _ h => h) hGx.wmr
  · intro ℓ
    constructor
    · intro N R O d x hd ⟨⟨h0, h3, h22, h6, h7⟩, fl, M, h24, hr0, hm⟩
      refine ⟨⟨?_, ?_, ?_, h6, h7⟩, fl, M, ?_, hr0, hm⟩ <;>
        rw [Function.update_of_ne (by omega)] <;> assumption
    · intro N R O d x hd ⟨⟨h0, h3, h22, h6, h7⟩, fl, M, h24, hr0, hm⟩
      refine ⟨⟨h0, h3, h22, ?_, ?_⟩, fl, M, h24, ?_, hm⟩ <;>
        rw [Function.update_of_ne (by omega)] <;> assumption
  · intro ℓ N R O d x hd ⟨⟨h0, h3, h22, h6, h7⟩, fl, M, h24, hr0, hm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    refine ⟨⟨?_, ?_, ?_, h6, h7⟩, fl, M, ?_, hr0, hm⟩ <;>
      rw [Function.update_of_ne (by omega)] <;> assumption
  · intro N R O h; exact h.1

theorem HT_passSA (hV : ∀ v ∈ V, IsTernary v) (PV : Program) (T0 : ℕ)
    (hT0 : PV.IsHalted (Sim.stt PV n T0))
    (hOV : ∀ y ∈ (Sim.stt PV n T0).output, vectorOfMasks n y.1 y.2 ∈ V)
    (Gx : Assn) (hGx : OkFrame Gx) (Mv : ℝ) (s i : ℕ) (hs : s < 2 ^ n) :
    HT P (inp1 f p) (Sim.simPass PV cbSA)
      (fun N R O => (WF N ∧ N 5 = i ∧ Gx N R O) ∧ ISA V f p A Mv s i [] N R O)
      (fun N R O => (WF N ∧ N 5 = i ∧ Gx N R O) ∧
        ISA V f p A Mv s i (Sim.stt PV n T0).output N R O)
      (Sim.Bsim PV T0 (BcbSA n (Kb PV n T0))) := by
  apply Sim.HT_sim PV T0 cbSA WS WSR (ISA V f p A Mv s i) (BcbSA n (Kb PV n T0))
    (fun N R O => WF N ∧ N 5 = i ∧ Gx N R O) hT0
  · intro d hd; simp [WS, WC, WE] at hd; omega
  · intro d hd; simp [WSR, WER] at hd; omega
  · intro ℓ x Gc hx1 hx2 hpre hGs hGr hGwf
    exact HT_cbSA V f p A hV Mv s i hs (Kb PV n T0) (by unfold Kb; omega) ℓ x Gc
      (Kb_bound PV n T0 x hx1 hx2) (hOV x (hpre.subset (by simp))) hGs hGr hGwf
  · constructor
    · intro N R O d x hd ⟨hw, h5, hg⟩
      exact ⟨simStable_WF.1 N R O d x hd hw,
        by rw [Function.update_of_ne (by omega)]; exact h5, hGx.sim.1 N R O d x hd hg⟩
    · intro N R O d x hd ⟨hw, h5, hg⟩
      exact ⟨hw, h5, hGx.sim.2 N R O d x hd hg⟩
  · intro N R O d x hd ⟨hw, h5, hg⟩
    have hd' := hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
    exact ⟨stable_WF [d] (by simp; omega) N R O d x (by simp) hw,
      by rw [Function.update_of_ne (by omega)]; exact h5,
      hGx.ws N R O d x (by simp [WS, WC]; omega) hg⟩
  · intro N R O d x hd ⟨hw, h5, hg⟩
    have hd' := hd
    simp [WS, WC, WE] at hd'
    exact ⟨stable_WF [d] (by simp; omega) N R O d x (by simp) hw,
      by rw [Function.update_of_ne (by omega)]; exact h5, hGx.ws N R O d x hd hg⟩
  · intro N R O d x hd ⟨hw, h5, hg⟩
    exact ⟨hw, h5, hGx.wsr N R O d x hd hg⟩
  · intro ℓ
    constructor
    · intro N R O d x hd ⟨⟨h0, h3, h22, hr0, h6, h7⟩, best, bu, h10, hr1, hm⟩
      refine ⟨⟨?_, ?_, ?_, hr0, h6, h7⟩, best, bu, ?_, hr1, hm⟩ <;>
        rw [Function.update_of_ne (by omega)] <;> assumption
    · intro N R O d x hd ⟨⟨h0, h3, h22, hr0, h6, h7⟩, best, bu, h10, hr1, hm⟩
      refine ⟨⟨h0, h3, h22, ?_, ?_, ?_⟩, best, bu, h10, ?_, hm⟩ <;>
        rw [Function.update_of_ne (by omega)] <;> assumption
  · intro ℓ N R O d x hd ⟨⟨h0, h3, h22, hr0, h6, h7⟩, best, bu, h10, hr1, hm⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    refine ⟨⟨?_, ?_, ?_, hr0, h6, h7⟩, best, bu, ?_, hr1, hm⟩ <;>
      rw [Function.update_of_ne (by omega)] <;> assumption
  · intro N R O h; exact h.1

end

section
variable {n : ℕ} (V : Cover n) (f : Valuation n) (p : Price n) (A : ℝ) (PV : Program)
variable {P : Program}

def stageA : Cmd :=
  .seq (line [.natAdd 22 5 2, .natAdd 8 1 1, .natAdd 9 1 1]) (.seq evalCmdA
    (.seq (line [.natAdd 10 17 1, .realAdd 1 5 6])
      (.seq (Sim.simPass PV cbSA) (line [.natAdd 0 10 1, .natAdd 5 5 2]))))

def JTA (Gx : Assn) (Mv : ℝ) (m : ℕ) : Assn := fun N R O =>
  (WF N ∧ N 3 = n ∧ R 0 = Mv ∧ R 6 = 0 ∧ R 7 = A ∧ Gx N R O) ∧ N 5 + m = n ∧ N 0 < 2 ^ n ∧
    TrInv V (gA f A) p Mv (N 5) (N 0)

def BstageA (n T0 : ℕ) : ℕ :=
  3 + (BevalA n + (2 + (Sim.Bsim PV T0 (BcbSA n (Kb PV n T0)) + 2)))

theorem HT_stageA (hV : ∀ v ∈ V, IsTernary v) (T0 : ℕ) (hT0 : PV.IsHalted (Sim.stt PV n T0))
    (hOV : ∀ y ∈ (Sim.stt PV n T0).output, vectorOfMasks n y.1 y.2 ∈ V)
    (hLV : {v | v ∈ vecs n (Sim.stt PV n T0).output} = V) (Gx : Assn) (hGx : OkFrame Gx)
    (Mv : ℝ) (m : ℕ) :
    HT P (inp1 f p) (stageA PV) (fun N R O => JTA V f p A Gx Mv m N R O ∧ N 5 < N 3)
      (fun N R O => ∃ m' < m, JTA V f p A Gx Mv m' N R O) (BstageA PV n T0) := by
  apply (HT.exists_pre (α := ℕ × ℕ) (Pre := fun x N R O =>
      (x.1 < n ∧ x.1 + m = n ∧ x.2 < 2 ^ n ∧ TrInv V (gA f A) p Mv x.1 x.2) ∧
      ((WF N ∧ N 3 = n ∧ R 0 = Mv ∧ R 6 = 0 ∧ R 7 = A ∧ Gx N R O) ∧ N 5 = x.1 ∧ N 0 = x.2))
      ?_).conseq ?_ (fun _ _ _ h => h) le_rfl
  · rintro ⟨i, s⟩
    apply Alg.HT_pure
    rintro ⟨hi, him, hs, htr⟩
    set QE : Assn := fun N R O => WF N ∧ N 5 = i ∧ R 7 = A ∧ Gx N R O with hQE
    have hQEs : Stable QE WE := by
      intro N R O d x hd ⟨hw, h5, h7, hg⟩
      have hd' := hd
      simp only [WE, List.mem_cons, List.not_mem_nil, or_false] at hd'
      exact ⟨stable_WF [d] (by simp; omega) N R O d x (by simp) hw,
        by rw [Function.update_of_ne (by omega)]; exact h5, h7,
        hGx.nat N R O d x (by simp [WD]; right; right; right; right; right; right; exact hd) hg⟩
    have hQEr : StableR QE WER := by
      intro N R O d x hd ⟨hw, h5, h7, hg⟩
      have hd' := hd
      simp only [WER, List.mem_cons, List.not_mem_nil, or_false] at hd'
      exact ⟨hw, h5, by rw [Function.update_of_ne (by omega)]; exact h7,
        hGx.real N R O d x (by simp [WDR]; right; right; exact hd) hg⟩
    have sa : HT P (inp1 f p) (line [.natAdd 22 5 2, .natAdd 8 1 1, .natAdd 9 1 1])
        (fun N R O => (WF N ∧ N 3 = n ∧ R 0 = Mv ∧ R 6 = 0 ∧ R 7 = A ∧ Gx N R O) ∧ N 5 = i ∧
          N 0 = s)
        (EFrame QE s 0 0 n (i + 1) Mv) 3 := by
      apply HT_line' _ (by simp [IsBasic]) _ le_rfl
      rintro N R O ⟨⟨hw, h3, hr0, hr6, hr7, hg⟩, h5, h0⟩
      simp only [wpL, wp, sat, Instr.exec]
      refine ⟨⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h5], hr7, ?_⟩, by simp [h0],
        by simp [hw.1], by simp [hw.1], by simp [h3], by simp [h5, hw.2], hr0, hr6⟩
      exact hGx.nat _ _ _ 9 _ (by simp [WD, WC]) (hGx.nat _ _ _ 8 _ (by simp [WD, WC])
        (hGx.nat _ _ _ 22 _ (by simp [WD]) hg))
    have sb := HT_evalA (P := P) (inp := inp1 f p) hQEs hQEr (fun N R O h => h.1) A
      (fun N R O h => h.2.2.1) s 0 0 n (i + 1) Mv hs (by positivity) (by positivity)
    have sc : HT P (inp1 f p) (line [.natAdd 10 17 1, .realAdd 1 5 6])
        (fun N R O => EFrame QE s 0 0 n (i + 1) Mv N R O ∧ N 17 = rsum (tf s 0 0) n ∧
          N 18 = rsum (bd s 0 0) n ∧
          R 4 = A * (inp1 f p).oracle (bundleOfMask n (rsum (tf s 0 0) n)) ∧
          R 5 = R 4 - csum (tf s 0 0) (pr (inp1 f p).reals Mv (i + 1)) 0 n)
        (fun N R O => (WF N ∧ N 5 = i ∧ Gx N R O) ∧ ISA V f p A Mv s i [] N R O) 2 := by
      apply HT_line' _ (by simp [IsBasic]) _ le_rfl
      rintro N R O ⟨⟨⟨hw, h5, hr7, hg⟩, h0, h8, h9, h3, h22, hr0, hr6⟩, h17, h18, h4', h5'⟩
      have hu := util_evalA f p A Mv (i + 1) s 0 0 _ _ h4' h5'
      rw [bundle_tf_zero] at hu
      simp only [wpL, wp, sat, Instr.exec]
      refine ⟨⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h5], ?_⟩, ⟨by simp [h0], by simp [h3],
        by simp [h22], by simp [hr0], by simp [hr6], by simp [hr7]⟩, _, _, rfl, rfl, ?_⟩
      · exact hGx.real _ _ _ 1 _ (by simp [WDR]) (hGx.nat _ _ _ 10 _ (by simp [WD]) hg)
      refine ⟨by simp [h17, hw.1, rsum_lt], ?_, ?_, ?_, ?_⟩
      · simp [h17, hw.1, bundle_tf_zero]; exact Or.inl rfl
      · simp [h17, hw.1, bundle_tf_zero, hu, hr6]
      · simp [hu, hr6]
      · simp
    have sd := HT_passSA (P := P) V f p A hV PV T0 hT0 hOV Gx hGx Mv s i hs
    have se : HT P (inp1 f p) (line [.natAdd 0 10 1, .natAdd 5 5 2])
        (fun N R O => (WF N ∧ N 5 = i ∧ Gx N R O) ∧
          ISA V f p A Mv s i (Sim.stt PV n T0).output N R O)
        (fun N R O => ∃ m' < m, JTA V f p A Gx Mv m' N R O) 2 := by
      apply HT_line' _ (by simp [IsBasic]) _ le_rfl
      rintro N R O ⟨⟨hw, h5, hg⟩, ⟨h0, h3, h22, hr0, hr6, hr7⟩, best, bu, h10, hr1, hS⟩
      rw [← length_vecs n] at hS
      have htr' := ext_trace V (gA f A) p _ hLV Mv i s best bu htr hS
      simp only [wpL, wp, sat, Instr.exec]
      refine ⟨m - 1, by omega, ⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h3], hr0, hr6, hr7,
        ?_⟩, by simp [h5, hw.2]; omega, by simp [hw.1, h10]; exact hS.1, ?_⟩
      · exact hGx.nat _ _ _ 5 _ (by simp [WD]) (hGx.nat _ _ _ 0 _ (by simp [WD]) hg)
      simp [h5, hw.1, hw.2, h10]
      exact htr'
    exact HT_seq sa (HT_seq sb (HT_seq sc (HT_seq sd se)))
  · rintro N R O ⟨⟨hb, h5m, h0, htr⟩, hlt⟩
    exact ⟨⟨N 5, N 0⟩, ⟨by rw [← hb.2.1]; exact hlt, h5m, h0, htr⟩, hb, rfl, rfl⟩

def dq : Cmd :=
  .seq (line [.natConst 0 0, .natConst 24 0, .natConst 22 0]) (.seq (Sim.simPass PV cbMA)
    (.seq (line [.natConst 5 0]) (.whileN 5 3 (stageA PV))))

def Bdq (n T0 : ℕ) : ℕ :=
  3 + (Sim.Bsim PV T0 (BcbMA n (Kb PV n T0)) + (1 + (n * (BstageA PV n T0 + 2) + 2)))

/-- the frame of a call: the machine is well formed, `N 3 = n`, `R 6 = 0`, `R 7 = A` -/
def DBase (A : ℝ) (N : ℕ → ℕ) (R : ℕ → ℝ) : Prop := WF N ∧ N 3 = n ∧ R 6 = 0 ∧ R 7 = A

theorem HT_dq (hn : 0 < n) (hdc : IsDemandCover V) (hf : f ∈ demandType V) (hA : 0 < A)
    (T0 : ℕ) (hT0 : PV.IsHalted (Sim.stt PV n T0))
    (hOV : ∀ y ∈ (Sim.stt PV n T0).output, vectorOfMasks n y.1 y.2 ∈ V)
    (hLV : {v | v ∈ vecs n (Sim.stt PV n T0).output} = V) (Gx : Assn) (hGx : OkFrame Gx) :
    HT P (inp1 f p) (dq PV) (fun N R O => DBase (n := n) A N R ∧ Gx N R O)
      (fun N R O => (DBase (n := n) A N R ∧ Gx N R O) ∧ N 0 < 2 ^ n ∧
        IsAgentBestResponse f p A (bundleOfMask n (N 0))) (Bdq PV n T0) := by
  have hg : gA f A ∈ demandType V := Env.demandType_scale V f hf A hA
  have s0 : HT P (inp1 f p) (line [.natConst 0 0, .natConst 24 0, .natConst 22 0])
      (fun N R O => DBase (n := n) A N R ∧ Gx N R O)
      (fun N R O => (WF N ∧ Gx N R O) ∧ IMA V f A [] N R O) 3 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨⟨hw, h3, hr6, hr7⟩, hgx⟩
    simp only [wpL, wp, sat, Instr.exec]
    refine ⟨⟨⟨by simp [hw.1], by simp [hw.2]⟩, ?_⟩, ⟨by simp, by simp [h3], by simp, hr6, hr7⟩,
      0, R 0, by simp, rfl, Or.inl ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩⟩
    exact hGx.nat _ _ _ 22 _ (by simp [WD]) (hGx.nat _ _ _ 24 _ (by simp [WD])
      (hGx.nat _ _ _ 0 _ (by simp [WD]) hgx))
  have s1 := HT_passMA (P := P) V f p A hdc.1 PV T0 hT0 hOV Gx hGx
  have s2 : HT P (inp1 f p) (.seq (line [.natConst 5 0]) (.whileN 5 3 (stageA PV)))
      (fun N R O => (WF N ∧ Gx N R O) ∧ IMA V f A (Sim.stt PV n T0).output N R O)
      (fun N R O => (DBase (n := n) A N R ∧ Gx N R O) ∧ N 0 < 2 ^ n ∧
        IsAgentBestResponse f p A (bundleOfMask n (N 0)))
      (1 + (n * (BstageA PV n T0 + 2) + 2)) := by
    apply (HT.exists_pre (α := ℝ) (Pre := fun Mv N R O =>
      IsMaximumOn (gA f A) ({S | S ∈ adjacentBundles V ∅ ∧ S ≠ ∅}) Mv ∧
      ((WF N ∧ N 3 = n ∧ R 0 = Mv ∧ R 6 = 0 ∧ R 7 = A ∧ Gx N R O) ∧ N 0 = 0)) ?_).conseq ?_
      (fun _ _ _ h => h) le_rfl
    · intro Mv
      apply Alg.HT_pure
      intro hmax
      have l0 : HT P (inp1 f p) (line [.natConst 5 0])
          (fun N R O => (WF N ∧ N 3 = n ∧ R 0 = Mv ∧ R 6 = 0 ∧ R 7 = A ∧ Gx N R O) ∧ N 0 = 0)
          (JTA V f p A Gx Mv n) 1 := by
        apply HT_line' _ (by simp [IsBasic]) _ le_rfl
        rintro N R O ⟨⟨hw, h3, hr0, hr6, hr7, hgx⟩, h0⟩
        simp only [wpL, wp, sat, Instr.exec]
        refine ⟨⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h3], hr0, hr6, hr7,
          hGx.nat _ _ _ 5 _ (by simp [WD]) hgx⟩, by simp, by simp [h0], ?_⟩
        refine ⟨fun _ => ∅, rfl, fun j hj => absurd hj (by simp), ?_⟩
        simp [h0, bundleOfMask_zero]
      have lw := HT_while (P := P) (inp := inp1 f p) (a := 5) (b := 3) (J := JTA V f p A Gx Mv)
        (HT_stageA V f p A PV hdc.1 T0 hT0 hOV hLV Gx hGx Mv) (fun m N R O h => h.1.1) n
      refine HT_seq l0 (lw.conseq (fun _ _ _ h => h) ?_ le_rfl)
      rintro N R O ⟨m', ⟨⟨hw, h3, hr0, hr6, hr7, hgx⟩, h5m, h0, htr⟩, hlt⟩
      have h5 : N 5 = n := by rw [h3] at hlt; omega
      rw [h5] at htr
      obtain ⟨tr, htr0, hstep, hs⟩ := htr
      have hdem := theorem_5_3_correctness hn V hdc (gA f A) hg p
        ⟨Mv, tr, htr0, hmax, fun i hi => hstep i hi⟩
      simp only [AlgorithmOneRun.output] at hdem
      rw [← hs] at hdem
      exact ⟨⟨⟨hw, h3, hr6, hr7⟩, hgx⟩, h0, Env.agent_of_demanded f p A _ hdem⟩
    · rintro N R O ⟨⟨hw, hgx⟩, ⟨h0, h3, h22, hr6, hr7⟩, fl, M, h24, hr0, hm⟩
      rw [← length_vecs n] at hm
      exact ⟨R 0, by rw [hr0]; exact mpass_max V (gA f A) _ hn hg.2 hLV fl M hm,
        ⟨hw, h3, rfl, hr6, hr7, hgx⟩, h0⟩
  exact (HT_seq s0 (HT_seq s1 s2)).conseq (fun _ _ _ h => h) (fun _ _ _ h => h)
    (by simp [Bdq])

end
end S52
end DemandTypeContracts


/-! # Corollary 5.2: the walk along the agent's upper envelope

State of the walk: the current breakpoint `α` with a line `L` optimal there, the line `R1`
optimal at `α = 1`, the best principal value `best` found so far at the contract `αs`.
Inner state: a candidate line `R` optimal at some `y ≥ α` with a larger slope than `L`.
The variants count critical values, whose number is bounded by Theorem 4.1. -/

open scoped BigOperators

namespace DemandTypeContracts
namespace Walk
open Env

variable {n : ℕ} (f : Valuation n) (c : Price n)

local notation "u" => agentUtility f c
local notation "BR" => IsAgentBestResponse f c

/-- the outer invariant -/
structure OI (α : ℝ) (L R1 : Bundle n) (best αs : ℝ) (fst : Bool) : Prop where
  α0 : 0 ≤ α
  α1 : α ≤ 1
  hL : BR α L
  hLy : fst = false → α < 1 → ∃ y, α < y ∧ y ≤ 1 ∧ BR y L
  hfst : fst = true → α = 0
  hR1 : BR 1 R1
  cov : ∀ β, 0 ≤ β → β < α → ∀ T, BR β T → (1 - β) * f T ≤ best
  hbest : (1 - α) * f L ≤ best
  s0 : 0 ≤ αs
  s1 : αs ≤ 1
  hS : ∃ S, BR αs S ∧ (1 - αs) * f S = best

/-- the inner invariant -/
structure II (α : ℝ) (L R1 R : Bundle n) (y : ℝ) : Prop where
  y0 : α ≤ y
  y1 : y ≤ 1
  hR : BR y R
  sl : f L < f R
  sl1 : f R ≤ f R1
  hy1 : y = 1 → f R = f R1 ∧ bundleCost c R = bundleCost c R1
  hyl : y < 1 → u y L < u y R

/-- the intersection of the lines of `L` and `R` -/
noncomputable def xi (L R : Bundle n) : ℝ := (bundleCost c R - bundleCost c L) / (f R - f L)

theorem u_xi (L R : Bundle n) (h : f L < f R) : u (xi f c L R) L = u (xi f c L R) R := by
  simp only [agentUtility, xi]
  have : f R - f L ≠ 0 := by linarith
  field_simp
  ring

theorem xi_facts {α y : ℝ} {L R1 R : Bundle n} {best αs : ℝ} {fst : Bool}
    (ho : OI f c α L R1 best αs fst) (hi : II f c α L R1 R y) :
    α ≤ xi f c L R ∧ xi f c L R ≤ y ∧ (y < 1 → xi f c L R < y) := by
  have hpos : 0 < f R - f L := by linarith [hi.sl]
  have h1 := ho.hL R
  have h2 := hi.hR L
  simp only [agentUtility] at h1 h2
  refine ⟨?_, ?_, fun hy => ?_⟩
  · simp only [xi]; rw [le_div_iff₀ hpos]; linarith
  · simp only [xi]; rw [div_le_iff₀ hpos]; linarith
  · have h3 := hi.hyl hy
    simp only [agentUtility] at h3
    simp only [xi]; rw [div_lt_iff₀ hpos]; linarith

/-! ### Variants -/

/-- inner variant -/
noncomputable def W (α y : ℝ) : ℕ :=
  (criticalValues f c ∩ Set.Ioc α y).ncard + (if y = 1 then 1 else 0)

/-- outer variant -/
noncomputable def Vo (α : ℝ) (aL aR1 : ℝ) (fst : Bool) : ℕ :=
  (criticalValues f c ∩ Set.Ioo α 1).ncard + (if fst then 1 else 0) +
    (if α < 1 then 1 else 0) + (if aL < aR1 then 1 else 0)

theorem W_le (hfin : (criticalValues f c).Finite) (α y : ℝ) :
    W f c α y ≤ (criticalValues f c).ncard + 1 := by
  unfold W
  have := Set.ncard_le_ncard (Set.inter_subset_left (s := criticalValues f c) (t := Set.Ioc α y))
    hfin
  split_ifs <;> omega

theorem Vo_le (hfin : (criticalValues f c).Finite) (α aL aR1 : ℝ) (fst : Bool) :
    Vo f c α aL aR1 fst ≤ (criticalValues f c).ncard + 3 := by
  unfold Vo
  have := Set.ncard_le_ncard (Set.inter_subset_left (s := criticalValues f c) (t := Set.Ioo α 1))
    hfin
  split_ifs <;> omega

/-! ### Inner steps -/

/-- replacing the candidate by a line `M` beating `L` at the intersection `x` -/
theorem inner_replace (hfin : (criticalValues f c).Finite) {α y : ℝ} {L R1 R M : Bundle n}
    {best αs : ℝ} {fst : Bool} (ho : OI f c α L R1 best αs fst) (hi : II f c α L R1 R y)
    (hαx : α < xi f c L R) (hM : BR (xi f c L R) M)
    (hlt : u (xi f c L R) L < u (xi f c L R) M) :
    II f c α L R1 M (xi f c L R) ∧ W f c α (xi f c L R) < W f c α y := by
  set x := xi f c L R with hx
  obtain ⟨hαx', hxy, hxy'⟩ := xi_facts f c ho hi
  have hux := u_xi f c L R hi.sl
  rw [← hx] at hux
  -- `x < y`
  have hxy2 : x < y := by
    rcases lt_or_eq_of_le hi.y1 with hy | hy
    · exact hxy' hy
    · rcases lt_or_eq_of_le hxy with h | h
      · exact h
      · exfalso
        have := hi.hR M
        rw [← h] at this
        linarith
  -- slopes
  have hML : f L < f M := by
    have e1 := ho.hL M
    have := agentUtility_affine f c α x L M
    nlinarith
  have hMR : f M < f R := by
    have e1 := hi.hR M
    have := agentUtility_affine f c x y R M
    nlinarith
  refine ⟨⟨hαx.le, by linarith [hi.y1], hM, hML, by linarith [hi.sl1],
    fun h => absurd h (by linarith [hi.y1]), fun _ => hlt⟩, ?_⟩
  -- the variant: a kink lies in `(x, y]`
  have hRx : u x R < u x M := by linarith
  obtain ⟨γ, hγ0, hγ1, T, hRγ, hTγ, hne⟩ := kink f c hxy2 R hi.hR M hRx
  have hsub : criticalValues f c ∩ Set.Ioc α x ⊆ criticalValues f c ∩ Set.Ioc α y :=
    Set.inter_subset_inter_right _ (Set.Ioc_subset_Ioc_right hxy)
  have hfin' : (criticalValues f c ∩ Set.Ioc α y).Finite := hfin.subset Set.inter_subset_left
  unfold W
  rcases lt_or_eq_of_le hi.y1 with hy | hy
  · -- `y < 1`: the kink is a critical value
    have hγc : γ ∈ criticalValues f c :=
      mem_critical f c (by linarith [ho.α0]) (by linarith) T R hTγ hRγ hne
    have hss : criticalValues f c ∩ Set.Ioc α x ⊂ criticalValues f c ∩ Set.Ioc α y := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => ?_⟩
      have : γ ∈ criticalValues f c ∩ Set.Ioc α y := ⟨hγc, by linarith, hγ1⟩
      rw [← he] at this
      linarith [this.2.2]
    have := Set.ncard_lt_ncard hss hfin'
    rw [if_neg (by linarith), if_neg (by linarith)]
    omega
  · have := Set.ncard_le_ncard hsub hfin'
    rw [if_neg (by linarith), if_pos hy]
    omega

/-- accepting after a query: `M` does not beat `L` at `x` -/
theorem inner_accept_query {α y : ℝ} {L R1 R M : Bundle n} {best αs : ℝ} {fst : Bool}
    (ho : OI f c α L R1 best αs fst) (hi : II f c α L R1 R y)
    (hM : BR (xi f c L R) M) (hle : ¬ u (xi f c L R) L < u (xi f c L R) M) :
    BR (xi f c L R) L ∧ BR (xi f c L R) R := by
  have hux := u_xi f c L R hi.sl
  push_neg at hle
  refine ⟨fun T => le_trans (hM T) hle, fun T => ?_⟩
  rw [← hux]; exact le_trans (hM T) hle

/-- accepting without a query: the intersection is `α` itself -/
theorem inner_accept_direct {α y : ℝ} {L R1 R : Bundle n} {best αs : ℝ} {fst : Bool}
    (ho : OI f c α L R1 best αs fst) (hi : II f c α L R1 R y) (hle : ¬ α < xi f c L R) :
    BR (xi f c L R) L ∧ BR (xi f c L R) R := by
  have hx : xi f c L R = α := le_antisymm (not_lt.mp hle) (xi_facts f c ho hi).1
  have hux := u_xi f c L R hi.sl
  refine ⟨by rw [hx]; exact ho.hL, fun T => ?_⟩
  rw [← hux, hx]; exact ho.hL T

/-! ### Outer steps -/

/-- the outer step after accepting `R` at `x` -/
theorem outer_accept (hfin : (criticalValues f c).Finite) (hf0 : ∀ S, 0 ≤ f S)
    {α y : ℝ} {L R1 R : Bundle n} {best αs : ℝ} {fst : Bool}
    (ho : OI f c α L R1 best αs fst) (hi : II f c α L R1 R y)
    (hxL : BR (xi f c L R) L) (hxR : BR (xi f c L R) R) (best' αs' : ℝ)
    (hb : (best < (1 - xi f c L R) * f R ∧ best' = (1 - xi f c L R) * f R ∧ αs' = xi f c L R) ∨
      (¬ best < (1 - xi f c L R) * f R ∧ best' = best ∧ αs' = αs)) :
    OI f c (xi f c L R) R R1 best' αs' false ∧
      Vo f c (xi f c L R) (f R) (f R1) false < Vo f c α (f L) (f R1) fst := by
  set x := xi f c L R with hx
  obtain ⟨hαx, hxy, hxy'⟩ := xi_facts f c ho hi
  have hbb : best ≤ best' := by
    rcases hb with ⟨h1, rfl, _⟩ | ⟨_, rfl, _⟩ <;> linarith
  have hx1 : x ≤ 1 := le_trans hxy hi.y1
  refine ⟨⟨by linarith [ho.α0], hx1, hxR, fun _ hx1' => ?_, fun h => absurd h (by simp),
    ho.hR1, fun β hβ0 hβx T hT => ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · -- the new line is optimal beyond `x`
    refine ⟨y, ?_, hi.y1, hi.hR⟩
    rcases lt_or_eq_of_le hi.y1 with hy | hy
    · exact hxy' hy
    · linarith
  · -- coverage of `[0, x)`
    rcases lt_or_ge β α with hβα | hαβ
    · exact le_trans (ho.cov β hβ0 hβα T hT) hbb
    · have := principal_bound f c hf0 L T ho.hL hxL hαβ hβx hx1 hT
      linarith [ho.hbest]
  · rcases hb with ⟨h1, rfl, _⟩ | ⟨h1, rfl, _⟩
    · exact le_rfl
    · linarith
  · rcases hb with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · linarith [ho.α0]
    · exact ho.s0
  · rcases hb with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact hx1
    · exact ho.s1
  · rcases hb with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact ⟨R, hxR, rfl⟩
    · exact ho.hS
  · -- the variant decreases
    have hsub : criticalValues f c ∩ Set.Ioo x 1 ⊆ criticalValues f c ∩ Set.Ioo α 1 :=
      Set.inter_subset_inter_right _ (Set.Ioo_subset_Ioo_left hαx)
    have hfin' : (criticalValues f c ∩ Set.Ioo α 1).Finite := hfin.subset Set.inter_subset_left
    have hle := Set.ncard_le_ncard hsub hfin'
    have hsR1 : f R ≤ f R1 := hi.sl1
    have hsL : f L < f R := hi.sl
    unfold Vo
    cases fst with
    | true =>
      simp only [if_true, Bool.false_eq_true, if_false]
      have h1 : (if x < 1 then 1 else 0) ≤ (if α < 1 then 1 else 0) := by
        split_ifs <;> first | omega | (exfalso; linarith)
      have h2 : (if f R < f R1 then 1 else 0) ≤ (if f L < f R1 then 1 else 0) := by
        split_ifs <;> first | omega | (exfalso; linarith)
      omega
    | false =>
      simp only [Bool.false_eq_true, if_false]
      rcases lt_or_eq_of_le ho.α1 with hα1 | hα1
      · obtain ⟨yL, hyL, _, hLyL⟩ := ho.hLy rfl hα1
        -- the breakpoint moves strictly
        have hαx2 : α < x := by
          rcases lt_or_eq_of_le hαx with h | h
          · exact h
          · exfalso
            have e1 := hLyL R
            have e2 := hxR L
            have e3 := hxL R
            rw [show x = α from h.symm] at e2 e3
            have := agentUtility_affine f c α yL L R
            nlinarith
        have h2 : (if f R < f R1 then 1 else 0) ≤ (if f L < f R1 then 1 else 0) := by
          split_ifs <;> first | omega | (exfalso; linarith)
        rcases lt_or_eq_of_le hx1 with hx1' | hx1'
        · have hxc : x ∈ criticalValues f c :=
            mem_critical f c (by linarith [ho.α0]) hx1' L R hxL hxR (ne_of_lt hsL)
          have hss : criticalValues f c ∩ Set.Ioo x 1 ⊂ criticalValues f c ∩ Set.Ioo α 1 := by
            refine Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun he => ?_⟩
            have : x ∈ criticalValues f c ∩ Set.Ioo α 1 := ⟨hxc, hαx2, hx1'⟩
            rw [← he] at this
            exact lt_irrefl _ this.2.1
          have := Set.ncard_lt_ncard hss hfin'
          rw [if_pos hx1', if_pos hα1]
          omega
        · rw [if_neg (by linarith), if_pos hα1]
          omega
      · -- `α = 1`: the accepted line is `R1` itself
        have hx1' : x = 1 := le_antisymm hx1 (by linarith)
        have hy1 : y = 1 := le_antisymm hi.y1 (by linarith)
        have hRR1 := (hi.hy1 hy1).1
        rw [if_neg (by linarith), if_neg (by linarith), if_neg (by linarith),
          if_pos (by linarith)]
        have : (criticalValues f c ∩ Set.Ioo x 1) = ∅ := by
          ext z; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_empty_iff_false,
            iff_false]; intro ⟨_, h1, h2⟩; linarith
        rw [this, Set.ncard_empty]
        omega

/-- the walk ends: `L` is optimal up to `1` -/
theorem outer_done (hf0 : ∀ S, 0 ≤ f S) {α : ℝ} {L R1 : Bundle n} {best αs : ℝ} {fst : Bool}
    (ho : OI f c α L R1 best αs fst) (hs : f R1 ≤ f L) :
    ∀ β, 0 ≤ β → β ≤ 1 → ∀ T, BR β T → (1 - β) * f T ≤ best := by
  have hL1 : BR 1 L := by
    intro T
    have e1 := ho.hR1 T
    have e2 := ho.hL R1
    have := agentUtility_affine f c α 1 R1 L
    nlinarith [ho.α1]
  intro β hβ0 hβ1 T hT
  rcases lt_or_ge β α with hβα | hαβ
  · exact ho.cov β hβ0 hβα T hT
  rcases lt_or_eq_of_le hβ1 with hβ1' | hβ1'
  · have := principal_bound f c hf0 L T ho.hL hL1 hαβ hβ1' le_rfl hT
    linarith [ho.hbest]
  · subst hβ1'
    have := ho.hbest
    have : 0 ≤ (1 - α) * f L := mul_nonneg (by linarith [ho.α1]) (hf0 L)
    simp; linarith

/-- the output is an optimal contract -/
theorem optimal_of_walk {best αs : ℝ} (hs0 : 0 ≤ αs) (hs1 : αs ≤ 1)
    (hS : ∃ S, BR αs S ∧ (1 - αs) * f S = best)
    (hall : ∀ β, 0 ≤ β → β ≤ 1 → ∀ T, BR β T → (1 - β) * f T ≤ best) :
    IsOptimalContract f c αs := by
  obtain ⟨S, hSb, hSv⟩ := hS
  obtain ⟨S', hS', hle⟩ := exists_tieBroken f c αs S hSb
  refine ⟨⟨hs0, hs1⟩, S', hS', fun β hβ T hT => ?_⟩
  simp only [principalUtility]
  have h1 := hall β hβ.1 hβ.2 T hT.1
  have h2 : (1 - αs) * f S ≤ (1 - αs) * f S' := mul_le_mul_of_nonneg_left hle (by linarith)
  linarith

/-- the initial state -/
theorem OI_init (hc : priceNonnegative c) (R1 : Bundle n) (hR1 : BR 1 R1) :
    OI f c 0 ∅ R1 ((1 - 0) * f ∅) 0 true := by
  have h0 : BR 0 ∅ := by
    intro T
    simp only [agentUtility, bundleCost, zero_mul, Finset.sum_empty, zero_sub, sub_zero,
      neg_nonpos]
    exact Finset.sum_nonneg (fun i _ => hc i)
  refine ⟨le_rfl, zero_le_one, h0, fun h => absurd h (by simp), fun _ => rfl, hR1,
    fun β hβ0 hβ T _ => absurd hβ (not_lt.mpr hβ0), le_rfl, le_rfl, zero_le_one,
    ⟨∅, h0, rfl⟩⟩

/-- the inner invariant at the start of an outer step -/
theorem II_init {α : ℝ} {L R1 : Bundle n} {best αs : ℝ} {fst : Bool}
    (ho : OI f c α L R1 best αs fst) (hs : f L < f R1) : II f c α L R1 R1 1 :=
  ⟨ho.α1, le_rfl, ho.hR1, hs, le_rfl, fun _ => ⟨rfl, rfl⟩, fun h => absurd h (lt_irrefl _)⟩

end Walk
end DemandTypeContracts


/-! # Corollary 5.2: subroutines of the walk

`leC` evaluates the line `α ↦ α f(S) - c(S)` of the bundle `S` with mask `N 0`: afterwards
`R 4 = f(S)` and `R 4 - R 5 = c(S)`. `dqle` asks for the agent's best response at the contract
held in `R 7` and evaluates its line. -/

open scoped BigOperators

namespace DemandTypeContracts
namespace S52
open RAM Alg Bits S51

/-- an assertion on the walk's real registers `8, …, 23` -/
def Dep (Φ : (ℕ → ℝ) → Prop) : Prop :=
  ∀ R R', (∀ i, 8 ≤ i → i < 24 → R i = R' i) → Φ R → Φ R'

theorem okFrame_of {Φ : (ℕ → ℝ) → Prop} (hΦ : Dep Φ) (ψ : ℕ → ℕ → Prop) :
    OkFrame (fun N R (_ : List (ℕ × ℕ)) => Φ R ∧ ψ (N 31) (N 32)) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro N R O d x hd ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rwa [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · intro N R O d x hd ⟨h1, h2⟩
    exact ⟨hΦ R _ (fun i hi1 hi2 => by rw [Function.update_of_ne (by omega)]) h1, h2⟩
  · intro N R O d x hd ⟨h1, h2⟩
    simp only [WD, WC, WE, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    refine ⟨h1, ?_⟩
    rwa [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  · intro N R O d x hd ⟨h1, h2⟩
    simp only [WDR, WER, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    exact ⟨hΦ R _ (fun i hi1 hi2 => by rw [Function.update_of_ne (by omega)]) h1, h2⟩

theorem stagedPrice_n {n : ℕ} (p : Price n) (M : ℝ) : stagedPrice p M n = p := by
  funext j; simp [stagedPrice, j.isLt]

def leC : Cmd := .seq (line [.natConst 8 0, .natConst 9 0, .natAdd 22 3 1]) evalCmd

def Ble (n : ℕ) : ℕ := 3 + Beval n

section
variable {n : ℕ} (V : Cover n) (f : Valuation n) (p : Price n) (A : ℝ) (PV : Program)
variable {P : Program}

/-- the line of the bundle with mask `s` -/
theorem HT_le {Q : Assn} (hQ : Stable Q WD) (hQR : StableR Q WDR)
    (hwf : ∀ N R O, Q N R O → WF N ∧ N 3 = n ∧ R 6 = 0) (s : ℕ) (hs : s < 2 ^ n) :
    HT P (inp1 f p) leC (fun N R O => Q N R O ∧ N 0 = s)
      (fun N R O => Q N R O ∧ R 4 = f (bundleOfMask n s) ∧
        R 4 - R 5 = bundleCost p (bundleOfMask n s)) (Ble n) := by
  have hQE : Stable Q WE := hQ.mono (by
    intro d hd; simp only [WD, WC, WE, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hd ⊢; omega)
  have hQER : StableR Q WER := hQR.mono (by
    intro d hd; simp only [WDR, WER, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hd ⊢; omega)
  apply (HT.exists_pre (α := ℝ) (Pre := fun Mv N R O => Q N R O ∧ N 0 = s ∧ R 0 = Mv) ?_).conseq
    (fun N R O h => ⟨R 0, h.1, h.2, rfl⟩) (fun _ _ _ h => h) le_rfl
  intro Mv
  have sa : HT P (inp1 f p) (line [.natConst 8 0, .natConst 9 0, .natAdd 22 3 1])
      (fun N R O => Q N R O ∧ N 0 = s ∧ R 0 = Mv) (EFrame Q s 0 0 n n Mv) 3 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨hq, h0, hr0⟩
    obtain ⟨hw, h3, hr6⟩ := hwf _ _ _ hq
    simp only [wpL, wp, sat, Instr.exec]
    refine ⟨hQ _ _ _ 22 _ (by simp [WD]) (hQ _ _ _ 9 _ (by simp [WD, WC])
      (hQ _ _ _ 8 _ (by simp [WD, WC]) hq)), by simp [h0], by simp, by simp, by simp [h3],
      by simp [h3, hw.1], hr0, hr6⟩
  have sb := HT_eval (P := P) (inp := inp1 f p) hQE hQER (fun N R O h => (hwf N R O h).1) s 0 0
    n n Mv hs (by positivity) (by positivity)
  refine (HT_seq sa sb).conseq (fun _ _ _ h => h) ?_ (by simp [Ble])
  rintro N R O ⟨⟨hq, _⟩, _, _, h4, h5⟩
  refine ⟨hq, ?_, ?_⟩
  · rw [h4]; simp [inp1, bundle_tf_zero]
  · rw [h5]
    have := csum_eq_cost p Mv n (tf s 0 0)
    simp only [inp1] at this ⊢
    rw [this, stagedPrice_n, bundle_tf_zero]
    ring

def dqle : Cmd := .seq (dq PV) leC

def Bdqle (n T0 : ℕ) : ℕ := Bdq PV n T0 + Ble n

/-- a best response at the contract `R 7 = A`, with its line -/
theorem HT_dqle (hn : 0 < n) (hdc : IsDemandCover V) (hf : f ∈ demandType V) (hA : 0 < A)
    (T0 : ℕ) (hT0 : PV.IsHalted (Sim.stt PV n T0))
    (hOV : ∀ y ∈ (Sim.stt PV n T0).output, vectorOfMasks n y.1 y.2 ∈ V)
    (hLV : {v | v ∈ vecs n (Sim.stt PV n T0).output} = V) (Gx : Assn) (hGx : OkFrame Gx) :
    HT P (inp1 f p) (dqle PV) (fun N R O => DBase (n := n) A N R ∧ Gx N R O)
      (fun N R O => (DBase (n := n) A N R ∧ Gx N R O) ∧ ∃ M, IsAgentBestResponse f p A M ∧
        R 4 = f M ∧ R 4 - R 5 = bundleCost p M) (Bdqle PV n T0) := by
  have s1 := HT_dq V f p A PV hn hdc hf hA T0 hT0 hOV hLV Gx hGx (P := P)
  have hQ : Stable (fun N R O => DBase (n := n) A N R ∧ Gx N R O) WD := by
    intro N R O d x hd ⟨⟨hw, h3, h6, h7⟩, hg⟩
    have hd' := hd
    simp only [WD, WC, WE, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    refine ⟨⟨⟨?_, ?_⟩, ?_, h6, h7⟩, hGx.nat _ _ _ _ _ hd' hg⟩
    · rw [Function.update_of_ne (by omega)]; exact hw.1
    · rw [Function.update_of_ne (by omega)]; exact hw.2
    · rw [Function.update_of_ne (by omega)]; exact h3
  have hQR : StableR (fun N R O => DBase (n := n) A N R ∧ Gx N R O) WDR := by
    intro N R O d x hd ⟨⟨hw, h3, h6, h7⟩, hg⟩
    have hd' := hd
    simp only [WDR, WER, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    refine ⟨⟨hw, h3, ?_, ?_⟩, hGx.real _ _ _ _ _ hd' hg⟩
    · rw [Function.update_of_ne (by omega)]; exact h6
    · rw [Function.update_of_ne (by omega)]; exact h7
  have s2 : HT P (inp1 f p) leC
      (fun N R O => (DBase (n := n) A N R ∧ Gx N R O) ∧ N 0 < 2 ^ n ∧
        IsAgentBestResponse f p A (bundleOfMask n (N 0)))
      (fun N R O => (DBase (n := n) A N R ∧ Gx N R O) ∧ ∃ M, IsAgentBestResponse f p A M ∧
        R 4 = f M ∧ R 4 - R 5 = bundleCost p M) (Ble n) := by
    apply (HT.exists_pre (α := ℕ) (Pre := fun s N R O =>
      (s < 2 ^ n ∧ IsAgentBestResponse f p A (bundleOfMask n s)) ∧
        ((DBase (n := n) A N R ∧ Gx N R O) ∧ N 0 = s)) ?_).conseq
      (fun N R O h => ⟨N 0, ⟨h.2.1, h.2.2⟩, h.1, rfl⟩) (fun _ _ _ h => h) le_rfl
    intro s
    apply Alg.HT_pure
    rintro ⟨hs, hbr⟩
    refine (HT_le f p hQ hQR (fun N R O h => ⟨h.1.1, h.1.2.1, h.1.2.2.1⟩) s hs).conseq
      (fun _ _ _ h => h) ?_ le_rfl
    rintro N R O ⟨hq, h4, h5⟩
    exact ⟨hq, _, hbr, h4, h5⟩
  exact (HT_seq s1 s2).conseq (fun _ _ _ h => h) (fun _ _ _ h => h) (by simp [Bdqle])

end
end S52
end DemandTypeContracts


/-! # Corollary 5.2: the inner loop of the walk

Real registers: `8` the breakpoint `α`, `9, 10` the line `(f L, c L)` of the current bundle,
`11, 12` the line of the best response at `1`, `13, 14` the line of the candidate `R`, `15` the
intersection `x`, `16` the best principal utility, `17` its contract, `18, 19` the line of the
queried bundle, `20` the constant `1`, `21, 22` scratch. Flags: `N 31` outer, `N 32` inner. -/

open scoped BigOperators

namespace DemandTypeContracts
namespace S52
open RAM Alg Bits S51 Walk

structure St where
  α : ℝ
  aL : ℝ
  bL : ℝ
  aR1 : ℝ
  bR1 : ℝ
  best : ℝ
  αs : ℝ

def St.reg (w : St) (R : ℕ → ℝ) : Prop :=
  R 8 = w.α ∧ R 9 = w.aL ∧ R 10 = w.bL ∧ R 11 = w.aR1 ∧ R 12 = w.bR1 ∧ R 16 = w.best ∧
    R 17 = w.αs ∧ R 20 = 1

theorem St.reg_upd {w : St} {R : ℕ → ℝ} (h : w.reg R) (d : ℕ) (x : ℝ)
    (hd : d ≠ 8 ∧ d ≠ 9 ∧ d ≠ 10 ∧ d ≠ 11 ∧ d ≠ 12 ∧ d ≠ 16 ∧ d ≠ 17 ∧ d ≠ 20) :
    w.reg (Function.update R d x) := by
  obtain ⟨h8, h9, h10, h11, h12, h16, h17, h20⟩ := h
  obtain ⟨d8, d9, d10, d11, d12, d16, d17, d20⟩ := hd
  exact ⟨by rw [Function.update_of_ne (Ne.symm d8)]; exact h8,
    by rw [Function.update_of_ne (Ne.symm d9)]; exact h9,
    by rw [Function.update_of_ne (Ne.symm d10)]; exact h10,
    by rw [Function.update_of_ne (Ne.symm d11)]; exact h11,
    by rw [Function.update_of_ne (Ne.symm d12)]; exact h12,
    by rw [Function.update_of_ne (Ne.symm d16)]; exact h16,
    by rw [Function.update_of_ne (Ne.symm d17)]; exact h17,
    by rw [Function.update_of_ne (Ne.symm d20)]; exact h20⟩

theorem St.reg_dep (w : St) (a b x : ℝ) :
    Dep (fun R => w.reg R ∧ R 13 = a ∧ R 14 = b ∧ R 15 = x) := by
  intro R R' h ⟨⟨h8, h9, h10, h11, h12, h16, h17, h20⟩, h13, h14, h15⟩
  have e : ∀ i, 8 ≤ i → i < 24 → R' i = R i := fun i h1 h2 => (h i h1 h2).symm
  exact ⟨⟨by rw [e 8 (by norm_num) (by norm_num)]; exact h8,
    by rw [e 9 (by norm_num) (by norm_num)]; exact h9,
    by rw [e 10 (by norm_num) (by norm_num)]; exact h10,
    by rw [e 11 (by norm_num) (by norm_num)]; exact h11,
    by rw [e 12 (by norm_num) (by norm_num)]; exact h12,
    by rw [e 16 (by norm_num) (by norm_num)]; exact h16,
    by rw [e 17 (by norm_num) (by norm_num)]; exact h17,
    by rw [e 20 (by norm_num) (by norm_num)]; exact h20⟩,
    by rw [e 13 (by norm_num) (by norm_num)]; exact h13,
    by rw [e 14 (by norm_num) (by norm_num)]; exact h14,
    by rw [e 15 (by norm_num) (by norm_num)]; exact h15⟩

def qry (PV : Program) : Cmd :=
  .seq (line [.realAdd 7 15 6]) (.seq (dqle PV)
    (.seq (line [.realAdd 18 4 6, .realSub 19 4 5, .realMul 21 15 9, .realSub 21 21 10,
      .realMul 22 15 18, .realSub 22 22 19])
      (.ifR 21 22 (line [.realAdd 13 18 6, .realAdd 14 19 6]) (line [.natConst 32 0]))))

def innerBody (PV : Program) : Cmd :=
  .seq (line [.realSub 21 14 10, .realSub 22 13 9, .realDiv 15 21 22])
    (.ifR 8 15 (qry PV) (line [.natConst 32 0]))

def Bqry (PV : Program) (n T0 : ℕ) : ℕ := 1 + (Bdqle PV n T0 + (6 + (2 + 1 + 2)))

def Binner (PV : Program) (n T0 : ℕ) : ℕ := 3 + (Bqry PV n T0 + 1 + 2)

section
variable {n : ℕ} (V : Cover n) (f : Valuation n) (c : Price n) (PV : Program)
variable {P : Program}

local notation "BR" => IsAgentBestResponse f c

/-- the inner invariant in the registers -/
def JI (w : St) (L R1 : Bundle n) (m : ℕ) : Assn := fun N R _ =>
  (WF N ∧ N 3 = n ∧ R 6 = 0) ∧ w.reg R ∧ N 31 = 1 ∧ ∃ Rb y, II f c w.α L R1 Rb y ∧
    R 13 = f Rb ∧ R 14 = bundleCost c Rb ∧
    ((N 32 = 1 ∧ W f c w.α y < m) ∨
      (N 32 = 0 ∧ R 15 = xi f c L Rb ∧ BR (xi f c L Rb) L ∧ BR (xi f c L Rb) Rb))

theorem HT_innerBody (hn : 0 < n) (hdc : IsDemandCover V) (hf : f ∈ demandType V)
    (hfin : (criticalValues f c).Finite)
    (T0 : ℕ) (hT0 : PV.IsHalted (Sim.stt PV n T0))
    (hOV : ∀ y ∈ (Sim.stt PV n T0).output, vectorOfMasks n y.1 y.2 ∈ V)
    (hLV : {v | v ∈ vecs n (Sim.stt PV n T0).output} = V)
    (w : St) (L R1 : Bundle n) (fst : Bool) (ho : OI f c w.α L R1 w.best w.αs fst)
    (hLa : f L = w.aL) (hLb : bundleCost c L = w.bL) (m : ℕ) :
    HT P (inp1 f c) (innerBody PV) (fun N R O => JI f c w L R1 m N R O ∧ N 1 < N 32)
      (fun N R O => ∃ m' < m, JI f c w L R1 m' N R O) (Binner PV n T0) := by
  apply (HT.exists_pre (α := Bundle n × ℝ) (Pre := fun z N R O =>
      (II f c w.α L R1 z.1 z.2 ∧ W f c w.α z.2 < m) ∧
      ((WF N ∧ N 3 = n ∧ R 6 = 0) ∧ w.reg R ∧ N 31 = 1 ∧ N 32 = 1 ∧
        R 13 = f z.1 ∧ R 14 = bundleCost c z.1)) ?_).conseq ?_ (fun _ _ _ h => h) le_rfl
  rotate_left
  · rintro N R O ⟨⟨hb, hreg, h31, Rb, y, hi, h13, h14, hc⟩, hlt⟩
    rcases hc with ⟨h32, hW⟩ | ⟨h32, _⟩
    · exact ⟨⟨Rb, y⟩, ⟨hi, hW⟩, hb, hreg, h31, h32, h13, h14⟩
    · rw [h32, hb.1.1] at hlt; exact absurd hlt (lt_irrefl _)
  rintro ⟨Rb, y⟩
  dsimp only
  apply Alg.HT_pure
  rintro ⟨hi, hW⟩
  set x := xi f c L Rb with hx
  have hm : 0 < m := by omega
  have l1 : HT P (inp1 f c) (line [.realSub 21 14 10, .realSub 22 13 9, .realDiv 15 21 22])
      (fun N R O => (WF N ∧ N 3 = n ∧ R 6 = 0) ∧ w.reg R ∧ N 31 = 1 ∧ N 32 = 1 ∧
        R 13 = f Rb ∧ R 14 = bundleCost c Rb)
      (fun N R O => (WF N ∧ N 3 = n ∧ R 6 = 0) ∧ w.reg R ∧ N 31 = 1 ∧ N 32 = 1 ∧
        R 13 = f Rb ∧ R 14 = bundleCost c Rb ∧ R 15 = x) 3 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨⟨hw, h3, h6⟩, hreg, h31, h32, h13, h14⟩
    simp only [wpL, wp, sat, Instr.exec]
    refine ⟨⟨hw, h3, by simp [h6]⟩,
      St.reg_upd (St.reg_upd (St.reg_upd hreg 21 _ (by norm_num)) 22 _ (by norm_num)) 15 _
        (by norm_num), h31, h32, by simp [h13], by simp [h14], ?_⟩
    simp [h13, h14, hreg.2.1, hreg.2.2.1, hx, xi, hLa, hLb]
  -- the accepting branch
  have hacc : ∀ (hd : BR x L ∧ BR x Rb), HT P (inp1 f c) (line [.natConst 32 0])
      (fun N R O => (WF N ∧ N 3 = n ∧ R 6 = 0) ∧ w.reg R ∧ N 31 = 1 ∧ N 32 = 1 ∧
        R 13 = f Rb ∧ R 14 = bundleCost c Rb ∧ R 15 = x)
      (fun N R O => ∃ m' < m, JI f c w L R1 m' N R O) 1 := by
    intro hd
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨⟨hw, h3, h6⟩, hreg, h31, h32, h13, h14, h15⟩
    simp only [wpL, wp, sat, Instr.exec]
    exact ⟨0, hm, ⟨⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h3], h6⟩, hreg, by simp [h31],
      Rb, y, hi, h13, h14, Or.inr ⟨by simp, h15, hd⟩⟩⟩
  -- the querying branch
  have hq : HT P (inp1 f c) (qry PV)
      (fun N R O => ((WF N ∧ N 3 = n ∧ R 6 = 0) ∧ w.reg R ∧ N 31 = 1 ∧ N 32 = 1 ∧
        R 13 = f Rb ∧ R 14 = bundleCost c Rb ∧ R 15 = x) ∧ R 8 < R 15)
      (fun N R O => ∃ m' < m, JI f c w L R1 m' N R O) (Bqry PV n T0) := by
    apply (HT.exists_pre (α := Unit) (Pre := fun _ N R O => w.α < x ∧
      ((WF N ∧ N 3 = n ∧ R 6 = 0) ∧ w.reg R ∧ N 31 = 1 ∧ N 32 = 1 ∧
        R 13 = f Rb ∧ R 14 = bundleCost c Rb ∧ R 15 = x)) ?_).conseq ?_ (fun _ _ _ h => h) le_rfl
    rotate_left
    · rintro N R O ⟨h, hlt⟩
      refine ⟨(), ?_, h⟩
      rw [← h.2.1.1, ← h.2.2.2.2.2.2]; exact hlt
    intro _
    apply Alg.HT_pure
    intro hαx
    have hx0 : 0 < x := lt_of_le_of_lt ho.α0 hαx
    set Gx : Assn := fun N R (_ : List (ℕ × ℕ)) =>
      (w.reg R ∧ R 13 = f Rb ∧ R 14 = bundleCost c Rb ∧ R 15 = x) ∧
        (fun a b => a = 1 ∧ b = 1) (N 31) (N 32) with hGx
    have hok : OkFrame Gx := okFrame_of (St.reg_dep w (f Rb) (bundleCost c Rb) x) (fun a b => a = 1 ∧ b = 1)
    have q0 : HT P (inp1 f c) (line [.realAdd 7 15 6])
        (fun N R O => (WF N ∧ N 3 = n ∧ R 6 = 0) ∧ w.reg R ∧ N 31 = 1 ∧ N 32 = 1 ∧
          R 13 = f Rb ∧ R 14 = bundleCost c Rb ∧ R 15 = x)
        (fun N R O => DBase (n := n) x N R ∧ Gx N R O) 1 := by
      apply HT_line' _ (by simp [IsBasic]) _ le_rfl
      rintro N R O ⟨⟨hw, h3, h6⟩, hreg, h31, h32, h13, h14, h15⟩
      simp only [wpL, wp, sat, Instr.exec, hGx]
      exact ⟨⟨hw, h3, by simp [h6], by simp [h15, h6]⟩,
        ⟨St.reg_upd hreg 7 _ (by norm_num), by simp [h13], by simp [h14], by simp [h15]⟩,
        h31, h32⟩
    have q1 := HT_dqle V f c x PV hn hdc hf hx0 T0 hT0 hOV hLV Gx hok (P := P)
    have q2 : HT P (inp1 f c) (.seq (line [.realAdd 18 4 6, .realSub 19 4 5, .realMul 21 15 9,
        .realSub 21 21 10, .realMul 22 15 18, .realSub 22 22 19])
        (.ifR 21 22 (line [.realAdd 13 18 6, .realAdd 14 19 6]) (line [.natConst 32 0])))
        (fun N R O => (DBase (n := n) x N R ∧ Gx N R O) ∧ ∃ M, BR x M ∧
          R 4 = f M ∧ R 4 - R 5 = bundleCost c M)
        (fun N R O => ∃ m' < m, JI f c w L R1 m' N R O) (6 + (2 + 1 + 2)) := by
      apply (HT.exists_pre (α := Bundle n) (Pre := fun M N R O => BR x M ∧
        ((DBase (n := n) x N R ∧ Gx N R O) ∧ R 4 = f M ∧ R 4 - R 5 = bundleCost c M)) ?_).conseq
        ?_ (fun _ _ _ h => h) le_rfl
      rotate_left
      · rintro N R O ⟨h, M, hM, h4, h5⟩; exact ⟨M, hM, h, h4, h5⟩
      intro M
      apply Alg.HT_pure
      intro hM
      set Mid : Assn := fun N R O => ((WF N ∧ N 3 = n ∧ R 6 = 0) ∧ w.reg R ∧ N 31 = 1 ∧
        N 32 = 1 ∧ R 13 = f Rb ∧ R 14 = bundleCost c Rb ∧ R 15 = x) ∧
        R 18 = f M ∧ R 19 = bundleCost c M ∧ R 21 = agentUtility f c x L ∧
        R 22 = agentUtility f c x M with hMid
      have r0 : HT P (inp1 f c) (line [.realAdd 18 4 6, .realSub 19 4 5, .realMul 21 15 9,
          .realSub 21 21 10, .realMul 22 15 18, .realSub 22 22 19])
          (fun N R O => (DBase (n := n) x N R ∧ Gx N R O) ∧ R 4 = f M ∧
            R 4 - R 5 = bundleCost c M) Mid 6 := by
        apply HT_line' _ (by simp [IsBasic]) _ le_rfl
        rintro N R O ⟨⟨⟨hw, h3, h6, h7⟩, ⟨hreg, h13, h14, h15⟩, h31, h32⟩, h4, h5⟩
        simp only [wpL, wp, sat, Instr.exec, hMid]
        have hreg' := hreg
        obtain ⟨h8, h9, h10, _⟩ := hreg'
        refine ⟨⟨⟨hw, h3, by simp [h6]⟩, ?_, h31, h32, by simp [h13], by simp [h14],
          by simp [h15]⟩, by simp [h4, h6], by simp [← h5], ?_, ?_⟩
        · exact St.reg_upd (St.reg_upd (St.reg_upd (St.reg_upd (St.reg_upd (St.reg_upd hreg
            18 _ (by norm_num)) 19 _ (by norm_num)) 21 _ (by norm_num)) 21 _ (by norm_num))
            22 _ (by norm_num)) 22 _ (by norm_num)
        · simp [h15, h9, h10, agentUtility, hLa, hLb]
        · simp [h15, h4, ← h5, h6, agentUtility]
      have r1 : HT P (inp1 f c) (line [.realAdd 13 18 6, .realAdd 14 19 6])
          (fun N R O => Mid N R O ∧ R 21 < R 22)
          (fun N R O => ∃ m' < m, JI f c w L R1 m' N R O) 2 := by
        apply HT_line' _ (by simp [IsBasic]) _ le_rfl
        rintro N R O ⟨⟨⟨⟨hw, h3, h6⟩, hreg, h31, h32, h13, h14, h15⟩, h18, h19, h21, h22⟩, hlt⟩
        rw [h21, h22] at hlt
        obtain ⟨hi', hW'⟩ := inner_replace f c hfin ho hi hαx hM hlt
        simp only [wpL, wp, sat, Instr.exec]
        refine ⟨W f c w.α x + 1, by rw [← hx] at hW'; omega, ⟨hw, h3, by simp [h6]⟩,
          St.reg_upd (St.reg_upd hreg 13 _ (by norm_num)) 14 _ (by norm_num), h31, M, x, hi',
          by simp [h18, h6], by simp [h19, h6], Or.inl ⟨h32, Nat.lt_succ_self _⟩⟩
      have r2 : HT P (inp1 f c) (line [.natConst 32 0])
          (fun N R O => Mid N R O ∧ ¬ R 21 < R 22)
          (fun N R O => ∃ m' < m, JI f c w L R1 m' N R O) 1 := by
        apply (Alg.HT_pure (Pu := ¬ agentUtility f c x L < agentUtility f c x M) (S := Mid)
          (fun hle => (hacc (inner_accept_query f c ho hi hM hle)).conseq
            (fun N R O h => h.1) (fun _ _ _ h => h) le_rfl)).conseq ?_ (fun _ _ _ h => h) le_rfl
        rintro N R O ⟨hm, hlt⟩
        refine ⟨?_, hm⟩
        rw [← hm.2.2.2.1, ← hm.2.2.2.2]; exact hlt
      exact HT_seq r0 (HT_ifR r1 r2 (fun N R O ⟨_, _, h⟩ => h.1.1))
    exact HT_seq q0 (HT_seq q1 q2)
  have he : HT P (inp1 f c) (line [.natConst 32 0])
      (fun N R O => ((WF N ∧ N 3 = n ∧ R 6 = 0) ∧ w.reg R ∧ N 31 = 1 ∧ N 32 = 1 ∧
        R 13 = f Rb ∧ R 14 = bundleCost c Rb ∧ R 15 = x) ∧ ¬ R 8 < R 15)
      (fun N R O => ∃ m' < m, JI f c w L R1 m' N R O) 1 := by
    apply (Alg.HT_pure (Pu := ¬ w.α < x) (S := fun N R O => (WF N ∧ N 3 = n ∧ R 6 = 0) ∧
        w.reg R ∧ N 31 = 1 ∧ N 32 = 1 ∧ R 13 = f Rb ∧ R 14 = bundleCost c Rb ∧ R 15 = x)
      (fun hle => hacc (inner_accept_direct f c ho hi hle))).conseq ?_ (fun _ _ _ h => h) le_rfl
    rintro N R O ⟨h, hlt⟩
    refine ⟨?_, h⟩
    rw [← h.2.1.1, ← h.2.2.2.2.2.2]; exact hlt
  exact HT_seq l1 (HT_ifR hq he (fun N R O ⟨_, _, h⟩ => h.1.1))

end
end S52
end DemandTypeContracts


/-! # Corollary 5.2: the outer loop of the walk and the whole program -/

open scoped BigOperators

namespace DemandTypeContracts
namespace S52
open RAM Alg Bits S51 Walk

theorem St.dep (w : St) : Dep w.reg := by
  intro R R' h ⟨h8, h9, h10, h11, h12, h16, h17, h20⟩
  have e : ∀ i, 8 ≤ i → i < 24 → R' i = R i := fun i h1 h2 => (h i h1 h2).symm
  exact ⟨by rw [e 8 (by norm_num) (by norm_num)]; exact h8,
    by rw [e 9 (by norm_num) (by norm_num)]; exact h9,
    by rw [e 10 (by norm_num) (by norm_num)]; exact h10,
    by rw [e 11 (by norm_num) (by norm_num)]; exact h11,
    by rw [e 12 (by norm_num) (by norm_num)]; exact h12,
    by rw [e 16 (by norm_num) (by norm_num)]; exact h16,
    by rw [e 17 (by norm_num) (by norm_num)]; exact h17,
    by rw [e 20 (by norm_num) (by norm_num)]; exact h20⟩

def acc : Cmd :=
  .seq (line [.realAdd 8 15 6, .realAdd 9 13 6, .realAdd 10 14 6, .realSub 21 20 8,
    .realMul 21 21 9]) (.ifR 16 21 (line [.realAdd 16 21 6, .realAdd 17 8 6]) .skip)

def innerPhase (PV : Program) : Cmd :=
  .seq (line [.natConst 32 1]) (.seq (.whileN 1 32 (innerBody PV)) acc)

def outerBody (PV : Program) : Cmd :=
  .seq (line [.realAdd 13 11 6, .realAdd 14 12 6])
    (.ifR 9 13 (innerPhase PV) (line [.natConst 31 0]))

def Bacc : ℕ := 5 + (2 + 0 + 2)

/-- the bound on the number of critical values from Theorem 4.1 -/
def KC (n : ℕ) : ℕ := n * (n + 1) / 2

def BinPh (PV : Program) (n T0 : ℕ) : ℕ :=
  1 + (((KC n + 2) * (Binner PV n T0 + 2) + 2) + Bacc)

def Bouter (PV : Program) (n T0 : ℕ) : ℕ := 2 + (BinPh PV n T0 + 1 + 2)

section
variable {n : ℕ} (V : Cover n) (f : Valuation n) (c : Price n) (PV : Program)
variable {P : Program}

local notation "BR" => IsAgentBestResponse f c

/-- the outer invariant in the registers -/
def JO (m : ℕ) : Assn := fun N R _ =>
  (WF N ∧ N 3 = n ∧ R 6 = 0) ∧ ∃ w : St, w.reg R ∧ ∃ L R1 fst, f L = w.aL ∧
    bundleCost c L = w.bL ∧ f R1 = w.aR1 ∧ bundleCost c R1 = w.bR1 ∧
    OI f c w.α L R1 w.best w.αs fst ∧
    ((N 31 = 1 ∧ Vo f c w.α w.aL w.aR1 fst < m) ∨ (N 31 = 0 ∧ w.aR1 ≤ w.aL))

theorem HT_acc (hfin : (criticalValues f c).Finite) (hf0 : ∀ S, 0 ≤ f S) (w : St)
    (L R1 : Bundle n) (fst : Bool) (ho : OI f c w.α L R1 w.best w.αs fst)
    (hLa : f L = w.aL) (hLb : bundleCost c L = w.bL) (hR1a : f R1 = w.aR1)
    (hR1b : bundleCost c R1 = w.bR1) (m : ℕ) (hm : Vo f c w.α w.aL w.aR1 fst < m) (Rb : Bundle n)
    (y : ℝ) (hi : II f c w.α L R1 Rb y) (hxL : BR (xi f c L Rb) L)
    (hxR : BR (xi f c L Rb) Rb) :
    HT P (inp1 f c) acc
      (fun N R O => ((WF N ∧ N 3 = n ∧ R 6 = 0) ∧ w.reg R ∧ N 31 = 1) ∧
        R 13 = f Rb ∧ R 14 = bundleCost c Rb ∧ R 15 = xi f c L Rb)
      (fun N R O => ∃ m' < m, JO f c m' N R O) Bacc := by
  set x := xi f c L Rb with hx
  have l0 : HT P (inp1 f c) (line [.realAdd 8 15 6, .realAdd 9 13 6, .realAdd 10 14 6,
      .realSub 21 20 8, .realMul 21 21 9])
      (fun N R O => ((WF N ∧ N 3 = n ∧ R 6 = 0) ∧ w.reg R ∧ N 31 = 1) ∧
        R 13 = f Rb ∧ R 14 = bundleCost c Rb ∧ R 15 = x)
      (fun N R O => ((WF N ∧ N 3 = n ∧ R 6 = 0) ∧ (⟨x, f Rb, bundleCost c Rb, w.aR1, w.bR1, w.best, w.αs⟩ : St).reg R ∧ N 31 = 1) ∧
        R 21 = (1 - x) * f Rb) 5 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨⟨⟨hw, h3, h6⟩, ⟨h8, h9, h10, h11, h12, h16, h17, h20⟩, h31⟩, h13, h14, h15⟩
    simp only [wpL, wp, sat, Instr.exec]
    refine ⟨⟨⟨hw, h3, by simp [h6]⟩, ⟨by simp [h15, h6], by simp [h13, h6], by simp [h14, h6],
      by simp [h11], by simp [h12], by simp [h16], by simp [h17], by simp [h20]⟩, h31⟩, ?_⟩
    simp [h13, h15, h20, h6]
  -- the two outcomes of the comparison
  have key : ∀ best' αs', ((w.best < (1 - x) * f Rb ∧ best' = (1 - x) * f Rb ∧ αs' = x) ∨
      (¬ w.best < (1 - x) * f Rb ∧ best' = w.best ∧ αs' = w.αs)) →
      ∀ N R O, ((WF N ∧ N 3 = n ∧ R 6 = 0) ∧
        (⟨x, f Rb, bundleCost c Rb, w.aR1, w.bR1, best', αs'⟩ : St).reg R ∧ N 31 = 1) →
        ∃ m' < m, JO f c m' N R O := by
    intro best' αs' hb N R O ⟨hb0, hreg, h31⟩
    obtain ⟨ho', hV⟩ := outer_accept f c hfin hf0 ho hi hxL hxR best' αs' hb
    rw [hLa, hR1a, ← hx] at hV
    refine ⟨Vo f c x (f Rb) w.aR1 false + 1, by omega, hb0, _, hreg, Rb, R1, false, rfl, rfl,
      hR1a, hR1b, ho', Or.inl ⟨h31, Nat.lt_succ_self _⟩⟩
  have l1 : HT P (inp1 f c) (line [.realAdd 16 21 6, .realAdd 17 8 6])
      (fun N R O => (((WF N ∧ N 3 = n ∧ R 6 = 0) ∧ (⟨x, f Rb, bundleCost c Rb, w.aR1, w.bR1, w.best, w.αs⟩ : St).reg R ∧ N 31 = 1) ∧
        R 21 = (1 - x) * f Rb) ∧ R 16 < R 21)
      (fun N R O => ∃ m' < m, JO f c m' N R O) 2 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨⟨⟨⟨hw, h3, h6⟩, ⟨h8, h9, h10, h11, h12, h16, h17, h20⟩, h31⟩, h21⟩, hlt⟩
    simp only [wpL, wp, sat, Instr.exec]
    rw [h16, h21] at hlt
    apply key _ _ (Or.inl ⟨hlt, rfl, rfl⟩)
    exact ⟨⟨hw, h3, by simp [h6]⟩, ⟨by simp [h8], by simp [h9], by simp [h10],
      by simp [h11], by simp [h12], by simp [h21, h6], by simp [h8, h6], by simp [h20]⟩, h31⟩
  have l2 : HT P (inp1 f c) .skip
      (fun N R O => (((WF N ∧ N 3 = n ∧ R 6 = 0) ∧ (⟨x, f Rb, bundleCost c Rb, w.aR1, w.bR1, w.best, w.αs⟩ : St).reg R ∧ N 31 = 1) ∧
        R 21 = (1 - x) * f Rb) ∧ ¬ R 16 < R 21)
      (fun N R O => ∃ m' < m, JO f c m' N R O) 0 := by
    apply HT_skip
    rintro N R O ⟨⟨⟨hb0, hreg, h31⟩, h21⟩, hlt⟩
    rw [hreg.2.2.2.2.2.1, h21] at hlt
    exact key _ _ (Or.inr ⟨hlt, rfl, rfl⟩) N R O ⟨hb0, hreg, h31⟩
  exact HT_seq l0 (HT_ifR l1 l2 (fun N R O ⟨_, _, h⟩ => h.1.1))

theorem HT_outerBody (hn : 0 < n) (hdc : IsDemandCover V) (hf : f ∈ demandType V)
    (hfin : (criticalValues f c).Finite) (hKC : (criticalValues f c).ncard ≤ KC n)
    (hf0 : ∀ S, 0 ≤ f S)
    (T0 : ℕ) (hT0 : PV.IsHalted (Sim.stt PV n T0))
    (hOV : ∀ y ∈ (Sim.stt PV n T0).output, vectorOfMasks n y.1 y.2 ∈ V)
    (hLV : {v | v ∈ vecs n (Sim.stt PV n T0).output} = V) (m : ℕ) :
    HT P (inp1 f c) (outerBody PV) (fun N R O => JO f c m N R O ∧ N 1 < N 31)
      (fun N R O => ∃ m' < m, JO f c m' N R O) (Bouter PV n T0) := by
  apply (HT.exists_pre (α := St × Bundle n × Bundle n × Bool) (Pre := fun z N R O =>
      (f z.2.1 = z.1.aL ∧ bundleCost c z.2.1 = z.1.bL ∧ f z.2.2.1 = z.1.aR1 ∧
        bundleCost c z.2.2.1 = z.1.bR1 ∧ OI f c z.1.α z.2.1 z.2.2.1 z.1.best z.1.αs z.2.2.2 ∧
        Vo f c z.1.α z.1.aL z.1.aR1 z.2.2.2 < m) ∧
      ((WF N ∧ N 3 = n ∧ R 6 = 0) ∧ z.1.reg R ∧ N 31 = 1)) ?_).conseq ?_
      (fun _ _ _ h => h) le_rfl
  rotate_left
  · rintro N R O ⟨⟨hb, w, hreg, L, R1, fst, h1, h2, h3, h4, ho, hc⟩, hlt⟩
    rcases hc with ⟨h31, hV⟩ | ⟨h31, _⟩
    · exact ⟨⟨w, L, R1, fst⟩, ⟨h1, h2, h3, h4, ho, hV⟩, hb, hreg, h31⟩
    · rw [h31, hb.1.1] at hlt; exact absurd hlt (lt_irrefl _)
  rintro ⟨w, L, R1, fst⟩
  dsimp only
  apply Alg.HT_pure
  rintro ⟨hLa, hLb, hR1a, hR1b, ho, hV⟩
  have hm : 0 < m := by omega
  have l0 : HT P (inp1 f c) (line [.realAdd 13 11 6, .realAdd 14 12 6])
      (fun N R O => (WF N ∧ N 3 = n ∧ R 6 = 0) ∧ w.reg R ∧ N 31 = 1)
      (fun N R O => ((WF N ∧ N 3 = n ∧ R 6 = 0) ∧ w.reg R ∧ N 31 = 1) ∧
        R 13 = f R1 ∧ R 14 = bundleCost c R1) 2 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨⟨hw, h3, h6⟩, hreg, h31⟩
    simp only [wpL, wp, sat, Instr.exec]
    exact ⟨⟨⟨hw, h3, by simp [h6]⟩, St.reg_upd (St.reg_upd hreg 13 _ (by norm_num)) 14 _
      (by norm_num), h31⟩, by simp [h6, hreg.2.2.2.1, hR1a], by simp [h6, hreg.2.2.2.2.1, hR1b]⟩
  -- done
  have le : HT P (inp1 f c) (line [.natConst 31 0])
      (fun N R O => (((WF N ∧ N 3 = n ∧ R 6 = 0) ∧ w.reg R ∧ N 31 = 1) ∧
        R 13 = f R1 ∧ R 14 = bundleCost c R1) ∧ ¬ R 9 < R 13)
      (fun N R O => ∃ m' < m, JO f c m' N R O) 1 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨⟨⟨⟨hw, h3, h6⟩, hreg, h31⟩, h13, h14⟩, hlt⟩
    rw [hreg.2.1, h13, hR1a] at hlt
    simp only [wpL, wp, sat, Instr.exec]
    exact ⟨0, hm, ⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h3], h6⟩, w, hreg, L, R1, fst,
      hLa, hLb, hR1a, hR1b, ho, Or.inr ⟨by simp, not_lt.mp hlt⟩⟩
  -- the inner phase
  have lt : HT P (inp1 f c) (innerPhase PV)
      (fun N R O => (((WF N ∧ N 3 = n ∧ R 6 = 0) ∧ w.reg R ∧ N 31 = 1) ∧
        R 13 = f R1 ∧ R 14 = bundleCost c R1) ∧ R 9 < R 13)
      (fun N R O => ∃ m' < m, JO f c m' N R O) (BinPh PV n T0) := by
    apply (Alg.HT_pure (Pu := f L < f R1) (S := fun N R O =>
      ((WF N ∧ N 3 = n ∧ R 6 = 0) ∧ w.reg R ∧ N 31 = 1) ∧
        R 13 = f R1 ∧ R 14 = bundleCost c R1) ?_).conseq ?_ (fun _ _ _ h => h) le_rfl
    rotate_left
    · rintro N R O ⟨h, hlt⟩
      refine ⟨?_, h⟩
      rw [h.1.2.1.2.1, h.2.1] at hlt; rw [hLa]; exact hlt
    intro hs
    have hii := II_init f c ho hs
    have i0 : HT P (inp1 f c) (line [.natConst 32 1])
        (fun N R O => ((WF N ∧ N 3 = n ∧ R 6 = 0) ∧ w.reg R ∧ N 31 = 1) ∧
          R 13 = f R1 ∧ R 14 = bundleCost c R1) (JI f c w L R1 (KC n + 2)) 1 := by
      apply HT_line' _ (by simp [IsBasic]) _ le_rfl
      rintro N R O ⟨⟨⟨hw, h3, h6⟩, hreg, h31⟩, h13, h14⟩
      simp only [wpL, wp, sat, Instr.exec]
      have hW := W_le f c hfin w.α 1
      exact ⟨⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h3], h6⟩, hreg, by simp [h31], R1, 1,
        hii, h13, h14, Or.inl ⟨by simp, by omega⟩⟩
    have iw := HT_while (P := P) (inp := inp1 f c) (a := 1) (b := 32) (J := JI f c w L R1)
      (HT_innerBody V f c PV hn hdc hf hfin T0 hT0 hOV hLV w L R1 fst ho hLa hLb)
      (fun m N R O h => h.1.1) (KC n + 2)
    have ia : HT P (inp1 f c) acc (fun N R O => ∃ m', JI f c w L R1 m' N R O ∧ ¬ N 1 < N 32)
        (fun N R O => ∃ m' < m, JO f c m' N R O) Bacc := by
      apply (HT.exists_pre (α := Bundle n × ℝ) (Pre := fun z N R O =>
        (II f c w.α L R1 z.1 z.2 ∧ BR (xi f c L z.1) L ∧ BR (xi f c L z.1) z.1) ∧
        (((WF N ∧ N 3 = n ∧ R 6 = 0) ∧ w.reg R ∧ N 31 = 1) ∧
          R 13 = f z.1 ∧ R 14 = bundleCost c z.1 ∧ R 15 = xi f c L z.1)) ?_).conseq ?_
        (fun _ _ _ h => h) le_rfl
      rotate_left
      · rintro N R O ⟨m', ⟨hb, hreg, h31, Rb, y, hi, h13, h14, hc⟩, hlt⟩
        rcases hc with ⟨h32, _⟩ | ⟨h32, h15, hxL, hxR⟩
        · rw [h32, hb.1.1] at hlt; exact absurd Nat.zero_lt_one hlt
        · exact ⟨⟨Rb, y⟩, ⟨hi, hxL, hxR⟩, ⟨hb, hreg, h31⟩, h13, h14, h15⟩
      rintro ⟨Rb, y⟩
      dsimp only
      apply Alg.HT_pure
      rintro ⟨hi, hxL, hxR⟩
      exact HT_acc f c hfin hf0 w L R1 fst ho hLa hLb hR1a hR1b m hV Rb y hi hxL hxR
    exact (HT_seq i0 (HT_seq iw ia)).conseq (fun _ _ _ h => h) (fun _ _ _ h => h)
      (by simp [BinPh])
  exact (HT_seq l0 (HT_ifR lt le (fun N R O ⟨_, _, h⟩ => h.1.1))).conseq (fun _ _ _ h => h)
    (fun _ _ _ h => h) (by simp [Bouter])

end
end S52
end DemandTypeContracts


/-! # Theorem 5.1: polynomial step bound and the final statement -/

open scoped BigOperators

namespace DemandTypeContracts
namespace S51
open RAM Alg Bits

theorem Bsim_le (PV : Program) (T0 Bcb X : ℕ) (hX : 1 ≤ X) (hT : T0 ≤ X)
    (hP : PV.length ≤ X) (hRN : (Sim.RNs PV).length ≤ X) (hRR : (Sim.RRs PV).length ≤ X)
    (hB : Bcb ≤ 288 * X ^ 2) : Sim.Bsim PV T0 Bcb ≤ 903 * X ^ 4 := by
  unfold Sim.Bsim
  have h1 : 2 * T0 + 1 ≤ 3 * X := by omega
  have h2 : PV.length * (Bcb + 8) ≤ X * (288 * X ^ 2 + 8) := Nat.mul_le_mul hP (by omega)
  have h3 : PV.length * (Bcb + 8) + 1 + 2 ≤ 299 * X ^ 3 := by nlinarith
  have h4 : (2 * T0 + 1) * (PV.length * (Bcb + 8) + 1 + 2) ≤ 3 * X * (299 * X ^ 3) :=
    Nat.mul_le_mul h1 h3
  have h5 : X ≤ X ^ 4 := Nat.le_self_pow (by norm_num) X
  nlinarith

theorem Btot51_le (PV : Program) (n T0 X : ℕ) (hX : 1 ≤ X) (hn : n + 1 ≤ X) (hT : T0 ≤ X)
    (hL : Sim.maxLit PV ≤ X) (hP : PV.length ≤ X) (hRN : (Sim.RNs PV).length ≤ X)
    (hRR : (Sim.RRs PV).length ≤ X) : Btot51 PV n T0 ≤ 2000 * X ^ 5 := by
  have hK : Kb PV n T0 ≤ 4 * X := by unfold Kb; omega
  have hBc : Bclean (Kb PV n T0) ≤ 219 * X ^ 2 := by
    unfold Bclean
    have := Nat.mul_le_mul hK (show 4 * Kb PV n T0 + 35 ≤ 4 * (4 * X) + 35 by omega)
    nlinarith
  have hBe : Beval n ≤ 58 * X ^ 2 := by
    unfold Beval
    have := Nat.mul_le_mul (show n ≤ X by omega) (show 4 * n + 41 + 2 ≤ 4 * X + 43 by omega)
    nlinarith
  have hM : BcbM n (Kb PV n T0) ≤ 288 * X ^ 2 := by unfold BcbM; nlinarith
  have hS : BcbS n (Kb PV n T0) ≤ 288 * X ^ 2 := by unfold BcbS; nlinarith
  have hsM := Bsim_le PV T0 _ X hX hT hP hRN hRR hM
  have hsS := Bsim_le PV T0 _ X hX hT hP hRN hRR hS
  have hX2 : X ^ 2 ≤ X ^ 4 := Nat.pow_le_pow_right hX (by norm_num)
  have hst : Bstage51 PV n T0 + 2 ≤ 970 * X ^ 4 := by unfold Bstage51; nlinarith
  have hnst : n * (Bstage51 PV n T0 + 2) ≤ X * (970 * X ^ 4) := Nat.mul_le_mul (by omega) hst
  have hX4 : X ^ 4 ≤ X ^ 5 := Nat.pow_le_pow_right hX (by norm_num)
  have h1 : 1 ≤ X ^ 5 := Nat.one_le_pow _ _ hX
  unfold Btot51
  nlinarith

theorem main :
    ∀ (C : ClassFamily) (V : CoverFamily), IsSuccinct C V →
      ∃ P : Program, IsPolyTimeDemandAlgorithm C P := by
  rintro C V ⟨hex, PV, a, d, hPV⟩
  set c := Sim.maxLit PV + PV.length + (Sim.RNs PV).length + (Sim.RRs PV).length + a + 1 with hc
  refine ⟨mkProgram (prog51 PV), 2000 * c ^ 5, 5 * (d + 1), ?_⟩
  intro n hn f hfC p
  -- the cover program, its run and its output
  set T0 := a * (n + 1) ^ d with hT0def
  obtain ⟨hhalt, hout⟩ := hPV n hn
  have hstt : PV.after (⟨fun _ => 0, [], []⟩ : OracleInput n) T0 = Sim.stt PV n T0 := rfl
  rw [hstt] at hhalt hout
  -- exactness: `V n` is a demand cover and `f` is of its demand type
  have hcov : IsMinimalCover (C n) (V n) ∧ f ∈ demandType (V n) := by
    rcases hex with h | h
    · obtain ⟨hm, hC⟩ := h n hn
      exact ⟨hm, by rw [← hC]; exact hfC⟩
    · obtain ⟨hm, hC⟩ := h n hn
      rw [hC] at hfC
      exact ⟨hm, hfC.1⟩
  obtain ⟨⟨hdc, _⟩, hdt⟩ := hcov
  have hOV : ∀ y ∈ (Sim.stt PV n T0).output, vectorOfMasks n y.1 y.2 ∈ V n := by
    intro y hy; rw [← hout]; exact ⟨y, hy, rfl⟩
  have hLV : {v | v ∈ vecs n (Sim.stt PV n T0).output} = V n := by
    rw [← hout]; ext v; simp [vecs]
  have h := HT_prog51 (P := mkProgram (prog51 PV)) (V n) f p PV hn hdc.1 hdt.2 T0 hhalt hOV hLV
  -- the step bound
  set X := c * (n + 1) ^ (d + 1) with hX
  have hpow1 : 1 ≤ (n + 1) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
  have hc1 : 1 ≤ c := by omega
  have hXc : c ≤ X := Nat.le_mul_of_pos_right c hpow1
  have hBt : Btot51 PV n T0 ≤ 2000 * c ^ 5 * (n + 1) ^ (5 * (d + 1)) := by
    have hn1 : n + 1 ≤ X := by
      have : n + 1 ≤ (n + 1) ^ (d + 1) := Nat.le_self_pow (by omega) _
      calc n + 1 ≤ (n + 1) ^ (d + 1) := this
        _ ≤ X := Nat.le_mul_of_pos_left _ (by omega)
    have hT : T0 ≤ X := by
      have : (n + 1) ^ d ≤ (n + 1) ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      calc T0 = a * (n + 1) ^ d := rfl
        _ ≤ c * (n + 1) ^ (d + 1) := Nat.mul_le_mul (by omega) this
    have := Btot51_le PV n T0 X (by omega) hn1 hT (by omega) (by omega) (by omega) (by omega)
    calc Btot51 PV n T0 ≤ 2000 * X ^ 5 := this
      _ = 2000 * c ^ 5 * (n + 1) ^ (5 * (d + 1)) := by rw [hX, mul_pow, ← pow_mul]; ring_nf
  obtain ⟨hhalt', hpost⟩ := mkProgram_after h (by simp [sat, MachineState.init]) _ hBt
  refine ⟨hhalt', ?_⟩
  obtain ⟨Mv, hmax, m', ⟨⟨hw, h3, _, _⟩, h5m, _, htr⟩, hlt⟩ := hpost
  set s := (mkProgram (prog51 PV)).after (inp1 f p) (2000 * c ^ 5 * (n + 1) ^ (5 * (d + 1)))
  have h5 : s.natReg 5 = n := by rw [h3] at hlt; omega
  rw [h5] at htr
  obtain ⟨tr, h0, hstep, hs⟩ := htr
  have R : AlgorithmOneRun (V n) f p := ⟨Mv, tr, h0, hmax, fun i hi => hstep i hi⟩
  have hdem := theorem_5_3_correctness hn (V n) hdc f hdt p ⟨Mv, tr, h0, hmax, fun i hi => hstep i hi⟩
  simp only [AlgorithmOneRun.output] at hdem
  rw [← hs] at hdem
  exact hdem

end S51
end DemandTypeContracts


/-! # Corollary 5.2: the whole program, its step bound, and the final statement -/

open scoped BigOperators

namespace DemandTypeContracts
namespace S52
open RAM Alg Bits S51 Walk

def init52 (PV : Program) : Cmd :=
  .seq (line [.natConst 2 1, .readDim 3, .realConst 6 0, .realConst 20 1, .natConst 0 0])
    (.seq leC (.seq (line [.realAdd 9 4 6, .realSub 10 4 5, .realConst 8 0, .realConst 17 0,
      .realAdd 16 4 6, .realConst 7 1])
      (.seq (dqle PV) (line [.realAdd 11 4 6, .realSub 12 4 5, .natConst 31 1]))))

def prog52 (PV : Program) : Cmd :=
  .seq (init52 PV) (.seq (.whileN 1 31 (outerBody PV)) (line [.realAdd 0 17 6]))

def Btot52 (PV : Program) (n T0 : ℕ) : ℕ :=
  (5 + (Ble n + (6 + (Bdqle PV n T0 + 3)))) +
    (((KC n + 4) * (Bouter PV n T0 + 2) + 2) + 1)

section
variable {n : ℕ} (V : Cover n) (f : Valuation n) (c : Price n) (PV : Program)
variable {P : Program}

local notation "BR" => IsAgentBestResponse f c

theorem HT_prog52 (hn : 0 < n) (hdc : IsDemandCover V) (hf : f ∈ demandType V)
    (hfin : (criticalValues f c).Finite) (hKC : (criticalValues f c).ncard ≤ KC n)
    (hf0 : ∀ S, 0 ≤ f S) (hc : priceNonnegative c)
    (T0 : ℕ) (hT0 : PV.IsHalted (Sim.stt PV n T0))
    (hOV : ∀ y ∈ (Sim.stt PV n T0).output, vectorOfMasks n y.1 y.2 ∈ V)
    (hLV : {v | v ∈ vecs n (Sim.stt PV n T0).output} = V) :
    HT P (inp1 f c) (prog52 PV) (fun N R O => N = (fun _ => 0) ∧ R = (fun _ => 0))
      (fun N R O => IsOptimalContract f c (R 0)) (Btot52 PV n T0) := by
  set Q0 : Assn := fun N R O => (WF N ∧ N 3 = n ∧ R 6 = 0) ∧ R 20 = 1 ∧ R 11 = 0 ∧ R 12 = 0
    with hQ0
  have hQ0s : Stable Q0 WD := by
    intro N R O d x hd ⟨⟨hw, h3, h6⟩, h⟩
    simp only [WD, WC, WE, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    refine ⟨⟨⟨?_, ?_⟩, ?_, h6⟩, h⟩
    · rw [Function.update_of_ne (by omega)]; exact hw.1
    · rw [Function.update_of_ne (by omega)]; exact hw.2
    · rw [Function.update_of_ne (by omega)]; exact h3
  have hQ0r : StableR Q0 WDR := by
    intro N R O d x hd ⟨⟨hw, h3, h6⟩, h20, h11, h12⟩
    simp only [WDR, WER, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hd
    refine ⟨⟨hw, h3, ?_⟩, ?_, ?_, ?_⟩ <;> rw [Function.update_of_ne (by omega)] <;> assumption
  have s0 : HT P (inp1 f c) (line [.natConst 2 1, .readDim 3, .realConst 6 0, .realConst 20 1,
      .natConst 0 0]) (fun N R O => N = (fun _ => 0) ∧ R = (fun _ => 0))
      (fun N R O => Q0 N R O ∧ N 0 = 0) 5 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨rfl, rfl⟩
    simp only [wpL, wp, sat, Instr.exec, hQ0]
    refine ⟨⟨⟨⟨by simp, by simp⟩, by simp, by simp⟩, by simp, by simp, by simp⟩, by simp⟩
  have s1 := HT_le (P := P) f c hQ0s hQ0r (fun N R O h => h.1) 0 (by positivity)
  rw [bundleOfMask_zero] at s1
  set Gx : Assn := fun N R (_ : List (ℕ × ℕ)) => (⟨0, f ∅, bundleCost c ∅, 0, 0, (1 - 0) * f ∅, 0⟩ : St).reg R ∧ (fun _ _ => True) (N 31) (N 32)
    with hGx
  have hok : OkFrame Gx := okFrame_of (St.dep _) (fun _ _ => True)
  have s2 : HT P (inp1 f c) (line [.realAdd 9 4 6, .realSub 10 4 5, .realConst 8 0,
      .realConst 17 0, .realAdd 16 4 6, .realConst 7 1])
      (fun N R O => Q0 N R O ∧ R 4 = f ∅ ∧ R 4 - R 5 = bundleCost c ∅)
      (fun N R O => DBase (n := n) 1 N R ∧ Gx N R O) 6 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨⟨⟨hw, h3, h6⟩, h20, h11, h12⟩, h4, h5⟩
    simp only [wpL, wp, sat, Instr.exec, hGx]
    refine ⟨⟨hw, h3, by simp [h6], by simp⟩, ⟨by simp, by simp [h4, h6], by simp [← h5],
      by simp [h11], by simp [h12], by simp [h4, h6], by simp, by simp [h20]⟩, trivial⟩
  have s3 := HT_dqle V f c 1 PV hn hdc hf one_pos T0 hT0 hOV hLV Gx hok (P := P)
  have s4 : HT P (inp1 f c) (line [.realAdd 11 4 6, .realSub 12 4 5, .natConst 31 1])
      (fun N R O => (DBase (n := n) 1 N R ∧ Gx N R O) ∧ ∃ M, BR 1 M ∧
        R 4 = f M ∧ R 4 - R 5 = bundleCost c M) (JO f c (KC n + 4)) 3 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨⟨⟨hw, h3, h6, h7⟩, ⟨h8, h9, h10, h11, h12, h16, h17, h20⟩, _⟩, M, hM, h4, h5⟩
    simp only [wpL, wp, sat, Instr.exec]
    have hV := Vo_le f c hfin 0 (f ∅) (f M) true
    refine ⟨⟨⟨by simp [hw.1], by simp [hw.2]⟩, by simp [h3], h6⟩,
      ⟨0, f ∅, bundleCost c ∅, f M, bundleCost c M, (1 - 0) * f ∅, 0⟩,
      ⟨by simp [h8], by simp [h9], by simp [h10], by simp [h4, h6], by simp [← h5],
        by simp [h16], by simp [h17], by simp [h20]⟩,
      ∅, M, true, rfl, rfl, rfl, rfl, OI_init f c hc M hM, Or.inl ⟨by simp, by dsimp only; omega⟩⟩
  have s5 := HT_while (P := P) (inp := inp1 f c) (a := 1) (b := 31) (J := JO f c)
    (HT_outerBody V f c PV hn hdc hf hfin hKC hf0 T0 hT0 hOV hLV) (fun m N R O h => h.1.1)
    (KC n + 4)
  have s6 : HT P (inp1 f c) (line [.realAdd 0 17 6])
      (fun N R O => ∃ m', JO f c m' N R O ∧ ¬ N 1 < N 31)
      (fun N R O => IsOptimalContract f c (R 0)) 1 := by
    apply HT_line' _ (by simp [IsBasic]) _ le_rfl
    rintro N R O ⟨m', ⟨⟨hw, h3, h6⟩, w, hreg, L, R1, fst, hLa, hLb, hR1a, hR1b, ho, hcs⟩, hlt⟩
    rcases hcs with ⟨h31, _⟩ | ⟨h31, hs⟩
    · rw [h31, hw.1] at hlt; exact absurd Nat.zero_lt_one hlt
    rw [← hLa, ← hR1a] at hs
    have hall := outer_done f c hf0 ho hs
    have hopt := optimal_of_walk f c ho.s0 ho.s1 ho.hS hall
    simp only [wpL, wp, sat, Instr.exec]
    simpa [hreg.2.2.2.2.2.2.1, h6] using hopt
  exact (HT_seq (HT_seq s0 (HT_seq s1 (HT_seq s2 (HT_seq s3 s4)))) (HT_seq s5 s6)).conseq
    (fun _ _ _ h => h) (fun _ _ _ h => h) (by simp [Btot52])

end
end S52
end DemandTypeContracts


/-! # Corollary 5.2: the step bound and the final statement -/

open scoped BigOperators

namespace DemandTypeContracts
namespace S52
open RAM Alg Bits S51 Walk

theorem Bsim_le' (PV : Program) (T0 Bcb X : ℕ) (hX : 1 ≤ X) (hT : T0 ≤ X)
    (hP : PV.length ≤ X) (hRN : (Sim.RNs PV).length ≤ X) (hRR : (Sim.RRs PV).length ≤ X)
    (hB : Bcb ≤ 300 * X ^ 2) : Sim.Bsim PV T0 Bcb ≤ 940 * X ^ 4 := by
  unfold Sim.Bsim
  have h1 : 2 * T0 + 1 ≤ 3 * X := by omega
  have h2 : PV.length * (Bcb + 8) ≤ X * (300 * X ^ 2 + 8) := Nat.mul_le_mul hP (by omega)
  have h3 : PV.length * (Bcb + 8) + 1 + 2 ≤ 311 * X ^ 3 := by nlinarith
  have h4 : (2 * T0 + 1) * (PV.length * (Bcb + 8) + 1 + 2) ≤ 3 * X * (311 * X ^ 3) :=
    Nat.mul_le_mul h1 h3
  have h5 : X ≤ X ^ 4 := Nat.le_self_pow (by norm_num) X
  nlinarith

theorem Btot52_le (PV : Program) (n T0 X : ℕ) (hX : 1 ≤ X) (hn : n + 1 ≤ X) (hT : T0 ≤ X)
    (hL : Sim.maxLit PV ≤ X) (hP : PV.length ≤ X) (hRN : (Sim.RNs PV).length ≤ X)
    (hRR : (Sim.RRs PV).length ≤ X) : Btot52 PV n T0 ≤ 40000 * X ^ 9 := by
  have hK : Kb PV n T0 ≤ 4 * X := by unfold Kb; omega
  have hBc : Bclean (Kb PV n T0) ≤ 219 * X ^ 2 := by
    unfold Bclean
    have := Nat.mul_le_mul hK (show 4 * Kb PV n T0 + 35 ≤ 4 * (4 * X) + 35 by omega)
    nlinarith
  have hBe : Beval n ≤ 58 * X ^ 2 := by
    unfold Beval
    have := Nat.mul_le_mul (show n ≤ X by omega) (show 4 * n + 41 + 2 ≤ 4 * X + 43 by omega)
    nlinarith
  have hX2 : 1 ≤ X ^ 2 := Nat.one_le_pow _ _ hX
  have hBeA : BevalA n ≤ 61 * X ^ 2 := by unfold BevalA; omega
  have hM : BcbMA n (Kb PV n T0) ≤ 300 * X ^ 2 := by unfold BcbMA; omega
  have hS : BcbSA n (Kb PV n T0) ≤ 300 * X ^ 2 := by unfold BcbSA; omega
  have hsM := Bsim_le' PV T0 _ X hX hT hP hRN hRR hM
  have hsS := Bsim_le' PV T0 _ X hX hT hP hRN hRR hS
  have hX24 : X ^ 2 ≤ X ^ 4 := Nat.pow_le_pow_right hX (by norm_num)
  have hX45 : X ^ 4 ≤ X ^ 5 := Nat.pow_le_pow_right hX (by norm_num)
  have hX57 : X ^ 5 ≤ X ^ 7 := Nat.pow_le_pow_right hX (by norm_num)
  have hX79 : X ^ 7 ≤ X ^ 9 := Nat.pow_le_pow_right hX (by norm_num)
  have hst : BstageA PV n T0 + 2 ≤ 1010 * X ^ 4 := by unfold BstageA; omega
  have hnst : n * (BstageA PV n T0 + 2) ≤ X * (1010 * X ^ 4) := Nat.mul_le_mul (by omega) hst
  have e5 : X * (1010 * X ^ 4) = 1010 * X ^ 5 := by ring
  have hdq : Bdq PV n T0 ≤ 1960 * X ^ 5 := by unfold Bdq; omega
  have hle : Ble n ≤ 61 * X ^ 2 := by unfold Ble; omega
  have hdqle : Bdqle PV n T0 ≤ 2030 * X ^ 5 := by unfold Bdqle; omega
  have hin : Binner PV n T0 + 2 ≤ 2050 * X ^ 5 := by unfold Binner Bqry; omega
  have hKC : KC n ≤ X ^ 2 := by
    unfold KC
    have : n * (n + 1) ≤ X * X := Nat.mul_le_mul (by omega) hn
    have : n * (n + 1) / 2 ≤ n * (n + 1) := Nat.div_le_self _ _
    nlinarith
  have hi2 : (KC n + 2) * (Binner PV n T0 + 2) ≤ (3 * X ^ 2) * (2050 * X ^ 5) :=
    Nat.mul_le_mul (by omega) hin
  have e7 : (3 * X ^ 2) * (2050 * X ^ 5) = 6150 * X ^ 7 := by ring
  have hph : BinPh PV n T0 ≤ 6200 * X ^ 7 := by unfold BinPh Bacc; omega
  have hou : Bouter PV n T0 + 2 ≤ 6300 * X ^ 7 := by unfold Bouter; omega
  have ho2 : (KC n + 4) * (Bouter PV n T0 + 2) ≤ (5 * X ^ 2) * (6300 * X ^ 7) :=
    Nat.mul_le_mul (by omega) hou
  have e9 : (5 * X ^ 2) * (6300 * X ^ 7) = 31500 * X ^ 9 := by ring
  unfold Btot52
  omega

theorem main52 :
    ∀ (C : ClassFamily) (V : CoverFamily), IsSuccinct C V →
      (∀ n, 0 < n → ∀ (f : Valuation n), f ∈ C n → IsASC f) →
      ∃ (P : Program) (a d : ℕ), ∀ n, 0 < n → ∀ (f : Valuation n), f ∈ C n →
        IsSuccessProbability f → ∀ c : Price n, priceNonnegative c →
          let s := P.after (⟨f, List.ofFn c, []⟩ : OracleInput n) (a * (n + 1) ^ d)
          P.IsHalted s ∧ IsOptimalContract f c (s.realReg 0) := by
  rintro C V ⟨hex, PV, a, d, hPV⟩ hasc
  set cc := Sim.maxLit PV + PV.length + (Sim.RNs PV).length + (Sim.RRs PV).length + a + 1
    with hcc
  refine ⟨mkProgram (prog52 PV), 40000 * cc ^ 9, 9 * (d + 1), ?_⟩
  intro n hn f hfC hsp c hc
  set T0 := a * (n + 1) ^ d with hT0def
  obtain ⟨hhalt, hout⟩ := hPV n hn
  have hstt : PV.after (⟨fun _ => 0, [], []⟩ : OracleInput n) T0 = Sim.stt PV n T0 := rfl
  rw [hstt] at hhalt hout
  have hcov : IsMinimalCover (C n) (V n) ∧ f ∈ demandType (V n) := by
    rcases hex with h | h
    · obtain ⟨hm, hC⟩ := h n hn
      exact ⟨hm, by rw [← hC]; exact hfC⟩
    · obtain ⟨hm, hC⟩ := h n hn
      rw [hC] at hfC
      exact ⟨hm, hfC.1⟩
  obtain ⟨⟨hdc, _⟩, hdt⟩ := hcov
  have hOV : ∀ y ∈ (Sim.stt PV n T0).output, vectorOfMasks n y.1 y.2 ∈ V n := by
    intro y hy; rw [← hout]; exact ⟨y, hy, rfl⟩
  have hLV : {v | v ∈ vecs n (Sim.stt PV n T0).output} = V n := by
    rw [← hout]; ext v; simp [vecs]
  obtain ⟨hfin, hcard⟩ := theorem_4_1 hn f c hsp (hasc n hn f hfC) hc
  have hf0 : ∀ S, 0 ≤ f S := fun S => (hsp.2 S).1
  have h := HT_prog52 (P := mkProgram (prog52 PV)) (V n) f c PV hn hdc hdt hfin hcard hf0 hc
    T0 hhalt hOV hLV
  set X := cc * (n + 1) ^ (d + 1) with hX
  have hpow1 : 1 ≤ (n + 1) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
  have hc1 : 1 ≤ cc := by omega
  have hXc : cc ≤ X := Nat.le_mul_of_pos_right cc hpow1
  have hBt : Btot52 PV n T0 ≤ 40000 * cc ^ 9 * (n + 1) ^ (9 * (d + 1)) := by
    have hn1 : n + 1 ≤ X := by
      have : n + 1 ≤ (n + 1) ^ (d + 1) := Nat.le_self_pow (by omega) _
      calc n + 1 ≤ (n + 1) ^ (d + 1) := this
        _ ≤ X := Nat.le_mul_of_pos_left _ (by omega)
    have hT : T0 ≤ X := by
      have : (n + 1) ^ d ≤ (n + 1) ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      calc T0 = a * (n + 1) ^ d := rfl
        _ ≤ cc * (n + 1) ^ (d + 1) := Nat.mul_le_mul (by omega) this
    have := Btot52_le PV n T0 X (by omega) hn1 hT (by omega) (by omega) (by omega) (by omega)
    calc Btot52 PV n T0 ≤ 40000 * X ^ 9 := this
      _ = 40000 * cc ^ 9 * (n + 1) ^ (9 * (d + 1)) := by
        rw [hX, mul_pow, ← pow_mul]; ring_nf
  obtain ⟨hhalt', hpost⟩ := mkProgram_after h (by simp [sat, MachineState.init]) _ hBt
  exact ⟨hhalt', hpost⟩

end S52
end DemandTypeContracts


open DemandTypeContracts in
theorem solution :
    ∀ (C : ClassFamily) (V : CoverFamily), IsSuccinct C V →
      (∀ n, 0 < n → ∀ (f : Valuation n), f ∈ C n → IsASC f) →
      ∃ (P : Program) (a d : ℕ), ∀ n, 0 < n → ∀ (f : Valuation n), f ∈ C n →
        IsSuccessProbability f → ∀ c : Price n, priceNonnegative c →
          let s := P.after (⟨f, List.ofFn c, []⟩ : OracleInput n) (a * (n + 1) ^ d)
          P.IsHalted s ∧ IsOptimalContract f c (s.realReg 0) := S52.main52
