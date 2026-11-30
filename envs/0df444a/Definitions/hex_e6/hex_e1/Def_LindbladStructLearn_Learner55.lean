-- Prove2me | Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55
-- name    : LindbladStructLearn_Learner55
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T13:58:03.92521+00:00
-- url     : https://prove2.me/theorems/e6e1a5df-176d-4f49-9d6d-bef540aa3b92
-- title:
--   Learner program of Theorem 5.5 and its verification vocabulary
-- statement:
--   This file defines the learner program of Theorem 5.5 (Supplement) and the vocabulary used to verify it.
--
--   **The program.** `prog55 k` is a single admissible program of the learner's machine, fixed once $k$ is fixed. It has four parts.
--
--   1. *Preprocessing* (`PRE k`): from the inputs $n, T$ and $g, t, \eta, \delta$ it computes the number of Phase-I samples
--   $$M=\Big\lceil \frac{4096\cdot 16^k\, J_1}{(t\eta)^2}\Big\rceil,\qquad 2^{J_1}\ge \frac{8(k+1)n^k16^k}{\delta},$$
--   and sets the experiment time to $t$.
--   2. *Phase I*: the Algorithm 1 learner `prog k` (already published as `LindbladStructLearn_Alg1Learner`) estimates the local Fourier coefficients of $e^{tL}$. A copy block then stores these estimates next to every record.
--   3. *Rounds* (`roundCode k`): each session round reads the query point $x$ from the records. It builds per-site sampling tables, draws fair coins, and estimates the truncated series $\sum_{\ell=1}^{\Gamma}\frac{t^\ell}{\ell!}E_\ell(x)$ by importance-sampled paths. It writes $(\widehat E(x)-\widehat E(\lambda))/t$ into the output records.
--   4. *Halting*: control returns to the `halt` at address `aH`.
--
--   **Verification vocabulary.**
--   - A structured statement language `Stmt2` with a compiler (`comp`) and big-step semantics.
--   - The `Runs` predicate (termination within a step bound with a postcondition).
--   - The round parameters `RParams`: truncation level $\Gamma$, the doubling count $J$, and the sample sizes $m_\ell=\lceil m(3/4)^\ell\rceil$.
--   - Sampling tables `U.Tables` and the path estimator, layouts of the machine memory (`Lay`, `SInv`), and the cost functions (`roundCost`, `phase1Cost`).
--
--   **Formalization Note** Each item is a plain Lean definition. The few helper facts included (`gam_exists`, `j_exists`, `letterPhase_eq`, `ss_nonneg`, `Wst_succ`) are needed only to state definitions that use `Nat.find` or type casts.
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, arXiv:2606.30358, Supplement Theorem 5.5 (p.40), Algorithms 3–4

import Mathlib
import Definitions.hex_29.hex_b2.Def_LindbladStructLearn_adjTermCoeff
import Definitions.hex_55.hex_39.Def_LindbladStructLearn_adjTermPauli
import Definitions.hex_f9.hex_c1.Def_LindbladStructLearn_Admissible
import Definitions.hex_5e.hex_0a.Def_LindbladStructLearn_alg1Input
import Definitions.hex_3a.hex_46.Def_LindbladStructLearn_Alg1Learner
import Definitions.hex_3b.hex_85.Def_LindbladStructLearn_alg1Sample
import Definitions.hex_e7.hex_6e.Def_LindbladStructLearn_alg2Law
import Definitions.hex_1f.hex_70.Def_LindbladStructLearn_alg2Rounds
import Definitions.hex_50.hex_ab.Def_LindbladStructLearn_alg2Step
import Definitions.hex_a9.hex_2e.Def_LindbladStructLearn_alg2Weight
import Definitions.hex_f8.hex_31.Def_LindbladStructLearn_alg3Law
import Definitions.hex_0b.hex_f5.Def_LindbladStructLearn_alg4Iter
import Definitions.hex_ae.hex_1d.Def_LindbladStructLearn_Amat
import Definitions.hex_83.hex_eb.Def_LindbladStructLearn_ApproxDegLe
import Definitions.hex_d9.hex_a9.Def_LindbladStructLearn_b1Norm
import Definitions.hex_e7.hex_81.Def_LindbladStructLearn_boolChar
import Definitions.hex_ef.hex_de.Def_LindbladStructLearn_bornAmp
import Definitions.hex_28.hex_df.Def_LindbladStructLearn_branches
import Definitions.hex_1d.hex_a7.Def_LindbladStructLearn_chi
import Definitions.hex_77.hex_23.Def_LindbladStructLearn_confuses
import Definitions.hex_b4.hex_01.Def_LindbladStructLearn_coreProgram
import Definitions.hex_22.hex_fb.Def_LindbladStructLearn_decode
import Definitions.hex_dc.hex_46.Def_LindbladStructLearn_decodeLindblad
import Definitions.hex_da.hex_27.Def_LindbladStructLearn_deg
import Definitions.hex_5e.hex_73.Def_LindbladStructLearn_Eell
import Definitions.hex_a4.hex_e8.Def_LindbladStructLearn_eigenProj
import Definitions.hex_1b.hex_53.Def_LindbladStructLearn_Etrunc
import Definitions.hex_89.hex_c1.Def_LindbladStructLearn_expVec
import Definitions.hex_36.hex_da.Def_LindbladStructLearn_ext
import Definitions.hex_a0.hex_67.Def_LindbladStructLearn_FinDist_bind
import Definitions.hex_91.hex_40.Def_LindbladStructLearn_FinDist_expect
import Definitions.hex_40.hex_3c.Def_LindbladStructLearn_FinDist
import Definitions.hex_77.hex_5c.Def_LindbladStructLearn_FinDist_uniform
import Definitions.hex_f9.hex_d0.Def_LindbladStructLearn_Fvec
import Definitions.hex_c2.hex_c9.Def_LindbladStructLearn_goalInput
import Definitions.hex_ef.hex_86.Def_LindbladStructLearn_Halted
import Definitions.hex_45.hex_10.Def_LindbladStructLearn_Idx
import Definitions.hex_7b.hex_00.Def_LindbladStructLearn_initState
import Definitions.hex_7e.hex_6c.Def_LindbladStructLearn_Instr
import Definitions.hex_d5.hex_51.Def_LindbladStructLearn_IsChannel
import Definitions.hex_7e.hex_ca.Def_LindbladStructLearn_IsKLocal
import Definitions.hex_68.hex_1d.Def_LindbladStructLearn_IsLindbladParams
import Definitions.hex_2a.hex_67.Def_LindbladStructLearn_letterMul
import Definitions.hex_1a.hex_35.Def_LindbladStructLearn_letterPhase
import Definitions.hex_a5.hex_7b.Def_LindbladStructLearn_lindbladAdj
import Definitions.hex_de.hex_0e.Def_LindbladStructLearn_lindbladSuper
import Definitions.hex_32.hex_65.Def_LindbladStructLearn_locFourier
import Definitions.hex_54.hex_e8.Def_LindbladStructLearn_mass
import Definitions.hex_3c.hex_7d.Def_LindbladStructLearn_MState
import Definitions.hex_17.hex_f1.Def_LindbladStructLearn_ntr
import Definitions.hex_54.hex_11.Def_LindbladStructLearn_oneEigenProj
import Definitions.hex_7c.hex_c8.Def_LindbladStructLearn_pairSupport
import Definitions.hex_ac.hex_97.Def_LindbladStructLearn_pauliAvg
import Definitions.hex_0c.hex_e0.Def_LindbladStructLearn_pauliPhase
import Definitions.hex_b8.hex_b3.Def_LindbladStructLearn_pauliProd
import Definitions.hex_59.hex_91.Def_LindbladStructLearn_paulisOn
import Definitions.hex_6f.hex_b4.Def_LindbladStructLearn_Program
import Definitions.hex_05.hex_2b.Def_LindbladStructLearn_Reach
import Definitions.hex_53.hex_79.Def_LindbladStructLearn_recordPair
import Definitions.hex_6a.hex_c6.Def_LindbladStructLearn_restrict
import Definitions.hex_52.hex_3c.Def_LindbladStructLearn_roundVec
import Definitions.hex_2d.hex_da.Def_LindbladStructLearn_Supplement_HamiltonianF
import Definitions.hex_a0.hex_9c.Def_LindbladStructLearn_Supplement_HamiltonianModel
import Definitions.hex_e2.hex_13.Def_LindbladStructLearn_Supplement_Learner
import Definitions.hex_ec.hex_cc.Def_LindbladStructLearn_Supplement_Session
import Definitions.hex_66.hex_9e.Def_LindbladStructLearn_toIdx
import Definitions.hex_0b.hex_93.Def_LindbladStructLearn_Vmat
import Definitions.hex_1e.hex_69.Def_LindbladTolerant_Testing_lindblad_model
import Definitions.hex_3e.hex_e8.Def_LindbladTolerant_Testing_matrix_model
import Definitions.hex_49.hex_66.Def_LindbladTolerant_Testing_protocols
import Definitions.hex_fd.hex_07.Def_LindbladTolerant_Testing_quantum_instruments

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section


namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma letterPhase_eq (a b : Fin 4) : letterPhase a b = Complex.I ^ phexp a b := by
  fin_cases a <;> fin_cases b <;> simp [letterPhase, phexp, pow_three]
end LindbladStructLearn.Mach.A1

namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- instructions that advance the program counter by one -/
def NoJump : Instr → Prop
  | .core (.pjle _ _ _) => False
  | .core (.jle _ _) => False
  | .core .accept => False
  | .core .reject => False
  | _ => True
end LindbladStructLearn.Mach

namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
/-- structured deterministic statements -/
inductive Stmt2
  | ins : Instr → Stmt2
  | seq : Stmt2 → Stmt2 → Stmt2
  | loop : ℕ → ℕ → Stmt2 → Stmt2
  | ite : ℕ → ℕ → Stmt2 → Stmt2 → Stmt2
  | iteR : ℕ → Stmt2 → Stmt2 → Stmt2
end LindbladStructLearn.Mach

namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
def Stmt2.len : Stmt2 → ℕ
  | .ins _ => 1
  | .seq a b => a.len + b.len
  | .loop _ _ b => b.len + 2
  | .ite _ _ a b => a.len + b.len + 2
  | .iteR _ a b => a.len + b.len + 2
end LindbladStructLearn.Mach

namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
/-- compilation at a base address -/
def Stmt2.comp : Stmt2 → ℕ → List Instr
  | .ins i, _ => [i]
  | .seq a b, base => a.comp base ++ b.comp (base + a.len)
  | .loop x y b, base => [.core (.pjle x y (base + b.len + 2))] ++ b.comp (base + 1) ++
      [.core (.pjle 0 0 base)]
  | .ite x y a b, base => [.core (.pjle x y (base + b.len + 2))] ++ b.comp (base + 1) ++
      [.core (.pjle 0 0 (base + a.len + b.len + 2))] ++ a.comp (base + b.len + 2)
  | .iteR r a b, base => [.core (.jle r (base + b.len + 2))] ++ b.comp (base + 1) ++
      [.core (.pjle 0 0 (base + a.len + b.len + 2))] ++ a.comp (base + b.len + 2)
end LindbladStructLearn.Mach

namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
/-- well-formed: only plain instructions -/
def Stmt2.WF : Stmt2 → Prop
  | .ins i => Plain i
  | .seq a b => a.WF ∧ b.WF
  | .loop _ _ b => b.WF
  | .ite _ _ a b => a.WF ∧ b.WF
  | .iteR _ a b => a.WF ∧ b.WF
end LindbladStructLearn.Mach

namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {P : Program}
/-- big-step semantics with step counts -/
inductive Exec2 : Stmt2 → MState → MState → ℕ → Prop
  | ins (i : Instr) (s : MState) (hp : Plain i) : Exec2 (.ins i) s (ains i s) 1
  | seq {a b : Stmt2} {s s1 s2 : MState} {m1 m2 : ℕ} :
      Exec2 a s s1 m1 → Exec2 b s1 s2 m2 → Exec2 (.seq a b) s s2 (m1 + m2)
  | loopDone {x y : ℕ} {b : Stmt2} {s : MState} (h : s.core.ptrs x ≤ s.core.ptrs y) :
      Exec2 (.loop x y b) s (tick s) 1
  | loopStep {x y : ℕ} {b : Stmt2} {s s1 s2 : MState} {m1 m2 : ℕ}
      (h : ¬ s.core.ptrs x ≤ s.core.ptrs y) :
      Exec2 b (tick s) s1 m1 → Exec2 (.loop x y b) (tick s1) s2 m2 →
      Exec2 (.loop x y b) s s2 (m1 + m2 + 2)
  | iteT {x y : ℕ} {a b : Stmt2} {s s1 : MState} {m : ℕ} (h : s.core.ptrs x ≤ s.core.ptrs y) :
      Exec2 a (tick s) s1 m → Exec2 (.ite x y a b) s s1 (m + 1)
  | iteF {x y : ℕ} {a b : Stmt2} {s s1 : MState} {m : ℕ} (h : ¬ s.core.ptrs x ≤ s.core.ptrs y) :
      Exec2 b (tick s) s1 m → Exec2 (.ite x y a b) s (tick s1) (m + 2)
  | iteRT {r : ℕ} {a b : Stmt2} {s s1 : MState} {m : ℕ} (h : s.core.regs r ≤ 0) :
      Exec2 a (tick s) s1 m → Exec2 (.iteR r a b) s s1 (m + 1)
  | iteRF {r : ℕ} {a b : Stmt2} {s s1 : MState} {m : ℕ} (h : ¬ s.core.regs r ≤ 0) :
      Exec2 b (tick s) s1 m → Exec2 (.iteR r a b) s (tick s1) (m + 2)
end LindbladStructLearn.Mach

namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- loop-free statements -/
def Stmt2.NoLoop : Stmt2 → Prop
  | .ins i => Plain i
  | .seq a b => a.NoLoop ∧ b.NoLoop
  | .loop _ _ _ => False
  | .ite _ _ a b => a.NoLoop ∧ b.NoLoop
  | .iteR _ a b => a.NoLoop ∧ b.NoLoop
end LindbladStructLearn.Mach

namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- final state of loop-free statements -/
def Stmt2.fin : Stmt2 → MState → MState
  | .ins i, s => ains i s
  | .seq a b, s => b.fin (a.fin s)
  | .ite x y a b, s => if s.core.ptrs x ≤ s.core.ptrs y then a.fin (tick s) else tick (b.fin (tick s))
  | .iteR r a b, s => if s.core.regs r ≤ 0 then a.fin (tick s) else tick (b.fin (tick s))
  | .loop _ _ _, s => s
end LindbladStructLearn.Mach

namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- step count of loop-free statements -/
def Stmt2.steps : Stmt2 → MState → ℕ
  | .ins _, _ => 1
  | .seq a b, s => a.steps s + b.steps (a.fin s)
  | .ite x y a b, s => if s.core.ptrs x ≤ s.core.ptrs y then a.steps (tick s) + 1
      else b.steps (tick s) + 2
  | .iteR r a b, s => if s.core.regs r ≤ 0 then a.steps (tick s) + 1
      else b.steps (tick s) + 2
  | .loop _ _ _, _ => 0
end LindbladStructLearn.Mach

namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- `st` run from `s` terminates within `c` steps in a state satisfying `Q` -/
def Runs (st : Stmt2) (s : MState) (Q : MState → Prop) (c : ℕ) : Prop :=
  ∃ s' m, Exec2 st s s' m ∧ m ≤ c ∧ Q s'
end LindbladStructLearn.Mach

namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- `t` agrees with `s` except on the pointer registers in `S` (memories, real registers, output equal) -/
structure FrP (s t : MState) (S : Set ℕ) : Prop where
  intMem : t.intMem = s.intMem
  mem : t.core.mem = s.core.mem
  regs : t.core.regs = s.core.regs
  ptrs : ∀ q, q ∉ S → t.core.ptrs q = s.core.ptrs q
  output : t.output = s.output
  durations : t.durations = s.durations
end LindbladStructLearn.Mach

namespace LindbladStructLearn.Mach
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- static step bound of loop-free statements -/
def Stmt2.msteps : Stmt2 → ℕ
  | .ins _ => 1
  | .seq a b => a.msteps + b.msteps
  | .ite _ _ a b => max (a.msteps + 1) (b.msteps + 2)
  | .iteR _ a b => max (a.msteps + 1) (b.msteps + 2)
  | .loop _ _ _ => 0
end LindbladStructLearn.Mach

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- `Stmt2` shorthands -/
def ps (q : ℕ) (c : ℤ) : Stmt2 := .ins (.core (.pset q c))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def pcp (q q' : ℕ) : Stmt2 := .ins (.core (.pcopy q q'))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def pin (q : ℕ) : Stmt2 := .ins (.core (.pinc q))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def pde (q : ℕ) : Stmt2 := .ins (.core (.pdec q))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def pad (d a b : ℕ) : Stmt2 := .ins (.pointerAdd d a b)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def psb (d a b : ℕ) : Stmt2 := .ins (.pointerSub d a b)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def ild (d a : ℕ) : Stmt2 := .ins (.integerLoad d a)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def ist (a b : ℕ) : Stmt2 := .ins (.integerStore a b)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def rld (d q : ℕ) : Stmt2 := .ins (.core (.load d q))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def rst (q i : ℕ) : Stmt2 := .ins (.core (.store q i))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def rcn (d : ℕ) (c : ℝ) : Stmt2 := .ins (.core (.const d c))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def rad (d a b : ℕ) : Stmt2 := .ins (.core (.add d a b))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def rsu (d a b : ℕ) : Stmt2 := .ins (.core (.sub d a b))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def rmu (d a b : ℕ) : Stmt2 := .ins (.core (.mul d a b))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def rdi (d a b : ℕ) : Stmt2 := .ins (.core (.div d a b))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def skp : Stmt2 := pcp 0 0
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def sq : List Stmt2 → Stmt2
  | [] => skp
  | [a] => a
  | a :: l => .seq a (sq l)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- `r_d := |r_a|` (uses `r_z = 0`) -/
def rabs (d a z : ℕ) : Stmt2 := .iteR a (rsu d z a) (rad d a z)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- RA body: record pointer `p60`, record index `p61`, XR pointer `p62` -/
def bodyRA (k : ℕ) : Stmt2 := sq [ild 63 60,
  .ite 63 46
    (sq [pad 65 60 18, pde 65, pde 65, rld 20 65, pin 65, rld 21 65,
      rst 62 20, pin 62, rst 62 21, pin 62, rabs 22 20 25, rabs 23 21 25, rad 24 22 23, rst 62 24,
      pde 62, pde 62])
    (sq [rst 62 25, pin 62, rst 62 25, pin 62, rst 62 25, pde 62, pde 62]),
  pad 60 60 18, pin 61, pad 62 62 43]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- RA: copy the query and its weights into the XR region (base `p55`) -/
def RA (k : ℕ) : Stmt2 := sq [pcp 60 12, pin 60, ps 61 0, pcp 62 55, rcn 25 0, .loop 14 61 (bodyRA k)]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def p2r (d a : ℕ) : Stmt2 := .ins (.pointerReal d a)

/-! ### RB: regions, per-site lists -/
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- `p50 := E0 = p + 1 + K(3k+3)` -/
def RB0 : Stmt2 := sq [pcp 50 12, pin 50, ps 51 0, .loop 14 51 (sq [pad 50 50 18, pin 51])]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- region bases -/
def RB1 : Stmt2 := sq [pad 52 50 14, pad 53 52 0, pad 70 53 0, pad 71 70 0, pad 72 71 0, pad 73 72 0,
  pad 54 73 0]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- per-site init: `NC[j]=0, LB[j]=LST+jK, QA[j]=0, INL[j]=0`; then `CCA = LST+nK`, `nK`, `CEL = CCA+nK` -/
def RB2body : Stmt2 := sq [ist 57 10, ist 58 56, ist 59 10, ist 74 10, pad 56 56 14, pin 57, pin 58, pin 59,
  pin 74, pin 55]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def RB2 : Stmt2 := sq [ps 55 0, pcp 56 54, pcp 57 52, pcp 58 53, pcp 59 72, pcp 74 73, .loop 0 55 RB2body,
  pcp 75 56, psb 77 56 54, pad 76 75 77]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- add record (address `p60`, size `p63`) to the lists of its sites -/
def addRBbody : Stmt2 := sq [ild 67 66, pad 68 52 67, ild 69 68, pad 80 53 67, ild 81 80, pad 81 81 69,
  ist 81 60, pad 82 81 77, ist 82 10, pin 69, ist 68 69, pin 66, pin 65]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def addRB : Stmt2 := sq [ps 65 0, pcp 66 60, pin 66, .loop 63 65 addRBbody]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- P1-nonzero test over the `s` sites: flag `p64` -/
def p1body (k : ℕ) : Stmt2 := sq [ild 67 66, .ite 67 10 skp (ps 64 1), pin 66, pin 65]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def validRB (k : ℕ) : Stmt2 := sq [ps 64 0, ps 65 0, pad 66 60 46, pin 66, .loop 63 65 (p1body k),
  ist 61 64, .ite 64 10 skp addRB]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def bodyRB (k : ℕ) : Stmt2 := sq [ild 63 60, .ite 63 46 (validRB k) (ist 61 10), pad 60 60 18, pin 61, pin 62]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def RB3 (k : ℕ) : Stmt2 := sq [pcp 60 12, pin 60, pcp 61 50, ps 62 0, .loop 14 62 (bodyRB k)]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def RB (k : ℕ) : Stmt2 := sq [RB0, RB1, RB2, RB3 k]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
/-- `r34 := |re| + |im|` of the record whose address is at `intMem[p91]` (uses `r25 = 0`) -/
def wget : Stmt2 := sq [ild 92 91, pad 93 92 18, pde 93, pde 93, rld 20 93, pin 93, rld 21 93,
  rabs 22 20 25, rabs 23 21 25, rad 34 22 23]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
/-- total weight loop body: `r30 += w(LST[L+u])` -/
def Wbody : Stmt2 := sq [pad 91 84 88, wget, rad 30 30 34, pin 88]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
/-- doubling loop body: `pw += pw, bp++` -/
def Bbody : Stmt2 := sq [pad 85 85 85, pin 86]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
/-- advance-flag: `p90 := [u < N ∧ cum + w_u ≤ tgt]` -/
def advFlag : Stmt2 := .ite 83 88 (ps 90 0)
  (sq [pad 91 84 88, wget, rad 35 32 34, rsu 35 35 33, .iteR 35 (ps 90 1) (ps 90 0)])
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
/-- advance body -/
def advBody : Stmt2 := sq [rad 32 32 34, pin 88, advFlag]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
/-- one cell: advance, record the cell, count, step the target -/
def cellBody : Stmt2 := sq [advFlag, .loop 90 10 advBody, pad 94 76 89,
  .ite 83 88 (ps 95 (-1)) (sq [pcp 95 88, pad 96 84 88, pad 96 96 77, ild 97 96, pin 97, ist 96 97]),
  ist 94 95, rad 33 33 31, pin 89]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
/-- pTerm loop body: `PT[L+u] := 7/8·CC[L+u]/nc + (1/8)/pw` -/
def ptBody : Stmt2 := sq [pad 96 84 88, pad 98 96 77, ild 97 98, p2r 36 97, p2r 37 87, rdi 38 36 37,
  rmu 38 38 39, p2r 40 85, rdi 41 42 40, rad 38 38 41, rst 96 38, pin 88]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
/-- one site -/
def siteRC : Stmt2 := sq [
  ild 83 57, ild 84 58,
  rcn 30 0, ps 88 0, .loop 83 88 Wbody,
  ps 85 1, ps 86 0, .loop 83 85 Bbody,
  ist 59 86, .ite 86 78 skp (pcp 78 86),
  pad 87 85 85, pad 87 87 87, pad 87 87 87, ist 74 76,
  p2r 37 87, rdi 31 30 37,
  ps 88 0, rcn 32 0, rcn 33 0, ps 89 0, .loop 87 89 cellBody,
  pad 76 76 87,
  ps 88 0, .loop 83 88 ptBody,
  pin 57, pin 58, pin 59, pin 74, pin 55]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
/-- RC: tables for all sites (`p57,p58,p59,p74` walk NC, LB, BPJ, CB) -/
def RC : Stmt2 := sq [rcn 25 0, rcn 39 (7 / 8), rcn 42 (1 / 8), ps 78 0,
  ps 55 0, pcp 57 52, pcp 58 53, pcp 59 70, pcp 74 71, .loop 0 55 siteRC, pad 79 78 43]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

/-! ### RD1: round parameters -/
/-- real-condition flag: `p_f := [r_a - r_b > 0]` (uses `r_d` as scratch) -/
def gtFlag (f a b d : ℕ) : Stmt2 := sq [rsu d a b, .iteR d (ps f 0) (ps f 1)]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

/-! ### RD1: round parameters -/
/-- Γ loop body: `v *= 3/4; Γ++` and flag `[v > thr]` -/
def gamBody : Stmt2 := sq [rmu 54 54 55, pin 101, gtFlag 102 54 56 58]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

/-! ### RD1: round parameters -/
/-- doubling loop body: `q *= 2; j0++` and flag `[X > q]` -/
def jBody : Stmt2 := sq [rad 62 62 62, pin 105, gtFlag 108 61 62 58]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

/-! ### RD1: round parameters -/
/-- ceiling loop body: `c++` and flag `[rl > c]` -/
def ceilBody : Stmt2 := sq [pin 107, p2r 70 107, gtFlag 109 67 70 58]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

/-! ### RD1: round parameters -/
/-- one level: `rl *= 3/4; m_ℓ := ⌈rl⌉; tp *= t/ℓ; LT[ℓ] := (m_ℓ, tp/m_ℓ)` -/
def levBody : Stmt2 := sq [pin 106, rmu 67 67 55,
  ps 107 0, rcn 70 0, gtFlag 109 67 70 58, .loop 109 10 ceilBody,
  p2r 69 106, rmu 68 68 50, rdi 68 68 69, p2r 70 107, rdi 71 68 70,
  pad 110 76 106, ist 110 107, rst 110 71]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

/-! ### RD1: round parameters -/
/-- RD1: `Γ` (p101), `j0` (p105), real `m` (r63), level table at `p76 + ℓ` -/
def RD1 : Stmt2 := sq [
  ps 100 1, rld 50 100, pin 100, rld 51 100, pin 100, rld 52 100,
  rmu 53 50 51, rcn 57 8, rdi 56 53 57, rcn 54 3, rcn 55 (3 / 4),
  ps 101 0, gtFlag 102 54 56 58, .loop 102 10 gamBody,
  ps 100 1, ild 103 100, .ite 103 11 (pcp 103 11) skp,
  p2r 59 14, p2r 60 103, rmu 61 59 60, rmu 61 61 57, rdi 61 61 52,
  rcn 62 1, ps 105 0, gtFlag 108 61 62 58, .loop 108 10 jBody,
  p2r 64 105, rcn 65 768, rmu 63 64 65, rmu 66 53 53, rdi 63 63 66,
  rad 67 63 25, rcn 68 1, ps 106 0, .loop 101 106 levBody]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

/-! ### RD2: step table and total bit count -/
/-- doubling loop: `pw (p117) := 2^b`, `b (p118)`, until `target (p116) ≤ pw` -/
def dblBody : Stmt2 := sq [pad 117 117 117, pin 118]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

/-! ### RD2: step table and total bit count -/
/-- multiply-add loop body: `G += sz; i++` -/
def gBody : Stmt2 := sq [pad 113 113 112, pin 119]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

/-! ### RD2: step table and total bit count -/
/-- one level of RD2 (`ℓ := p115 + 1`): step `ℓ - 1` gets `b, 2^b` with `2^b ≥ 8kℓ`; `sz += b + BG + BG' + 3`;
`G += m_ℓ · sz` -/
def rd2Body : Stmt2 := sq [pin 115, pad 116 116 48,
  ps 117 1, ps 118 0, .loop 116 117 dblBody,
  pad 111 111 45, ist 111 118, pin 111, ist 111 117, pde 111,
  pad 112 112 118, pad 112 112 114,
  pad 120 76 115, ild 121 120, ps 119 0, .loop 121 119 gBody]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

/-! ### RD2: step table and total bit count -/
/-- RD2: step table at `ST = F + Γ + 1` (pairs), `G` in `p113`; `p48 := 8k` -/
def RD2 (k : ℕ) : Stmt2 := sq [ps 48 (8 * k), pad 112 0 0, ps 113 0, pad 114 79 78, pad 114 114 43,
  pad 111 76 101, pin 111, pde 111, pde 111, ps 115 0, ps 116 0, .loop 101 115 rd2Body]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- region bases after RD2: `LLb = F + 3Γ + 2` (p133), `BB = LLb + k(Γ+1) + 1` (p132), counter `p130 := 0` -/
def kBody : Stmt2 := sq [pad 135 135 134, pin 136]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def RD2tail : Stmt2 := sq [pad 133 76 101, pad 133 133 101, pad 133 133 101, pin 133, pin 133,
  pcp 134 101, pin 134, pcp 135 133, ps 136 0, .loop 46 136 kBody, pcp 132 135, pin 132, pcp 137 132, ps 130 0]

/-! ### RD3: decode the bits into blocks -/
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- number loop body: read bit, `v += bit·pw`, `pw *= 2`, store prefix -/
def numBody : Stmt2 := sq [ild 145 132, .ite 145 10 skp (pad 142 142 143), pad 143 143 143, pin 132, ist 141 142,
  pin 141, pin 144]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- store the prefix values of a `len`-bit number (`len = p140`) at `w = p141` (`len + 1` cells) -/
def numLoop : Stmt2 := sq [ps 142 0, ps 143 1, ist 141 142, pin 141, ps 144 0, .loop 140 144 numBody]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- one step of a block: `r` prefixes, `2^b`, `m3` prefixes, `lowc`, `lowu` -/
def stepD : Stmt2 := sq [ild 140 146, numLoop, pin 146, ild 147 146, ist 141 147, pin 141, pin 146,
  ps 140 3, numLoop, pcp 140 79, numLoop, pcp 140 78, numLoop, pin 151]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- one letter of `ρ` from two bits -/
def rhoBody : Stmt2 := sq [ild 152 132, pin 132, ild 153 132, pin 132, pad 154 152 152, pad 154 154 153, ist 141 154,
  pin 141, pin 155]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- one block of level `ℓ = p122` with factor `r72` -/
def blockD : Stmt2 := sq [ist 121 122, rst 121 72, pcp 141 121, pin 141,
  ps 155 0, .loop 0 155 rhoBody,
  pcp 146 156, ps 151 0, .loop 122 151 stepD,
  pcp 121 141, pin 123]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- one level of RD3 -/
def levelD : Stmt2 := sq [pin 122, pad 157 76 122, ild 158 157, rld 72 157, ps 123 0, .loop 158 123 blockD]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- RD3: blocks from `BKb = BB + G` (p121 walks), ST base in `p156`; end of blocks in `p121` -/
def RD3 : Stmt2 := sq [pcp 132 137, pad 121 137 113, pcp 159 121, pad 156 76 101, pin 156,
  ps 122 0, .loop 101 122 levelD]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

/-! ### RE: the estimate for every index record -/
/-- `p_d := intMem[base + 4 p_x + p_y]` (scratch `p175`) -/
def tbl (d x y base : ℕ) : Stmt2 := sq [pad 175 x x, pad 175 175 175, pad 175 175 y, pad 175 175 base, ild d 175]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

/-! ### RE: the estimate for every index record -/
/-- reduce `p_e` modulo 4 (for `0 ≤ p_e < 12`) -/
def red4 (e : ℕ) : Stmt2 := sq [.ite 47 e (psb e e 47) skp, .ite 47 e (psb e e 47) skp, .ite 47 e (psb e e 47) skp]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

/-! ### RE: the estimate for every index record -/
/-- `(r_a, r_b) := i^{p_e}` for `p_e ∈ {0,1,2,3}` -/
def ipow (e a b : ℕ) : Stmt2 :=
  .ite e 10 (sq [rcn a 1, rcn b 0])
    (.ite e 11 (sq [rcn a 0, rcn b 1]) (.ite e 45 (sq [rcn a (-1), rcn b 0]) (sq [rcn a 0, rcn b (-1)])))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

/-! ### RE: the estimate for every index record -/
/-- `p_e += p_v; reduce mod 4` -/
def addE (e v : ℕ) : Stmt2 := sq [pad e e v, red4 e]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

/-! ### RE: the estimate for every index record -/
/-- one site of the start state -/
def initBody : Stmt2 := sq [ild 176 173, pad 174 173 46, ild 177 174, pad 174 174 46, ild 178 174,
  pad 174 165 176, ild 179 174,
  tbl 180 178 179 170, tbl 181 180 177 170,
  tbl 182 178 179 171, addE 168 182, tbl 182 180 177 171, addE 168 182,
  pad 174 72 176, ist 174 181, pad 174 73 176, ist 174 11, pad 174 133 167, ist 174 176, pin 167,
  pin 173, pin 172]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

/-! ### RE: the estimate for every index record -/
/-- modulo loop body: `p192 -= len, p193 -= len` -/
def modBody : Stmt2 := sq [psb 192 192 167, psb 193 193 167]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

/-! ### RE: the estimate for every index record -/
/-- division loop body: `rem -= len, rem1 -= len, q++` -/
def divBody : Stmt2 := sq [psb 196 196 167, psb 197 197 167, pin 195]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

/-! ### RE: the estimate for every index record -/
/-- one site of the chosen term -/
def bBody : Stmt2 := sq [ild 215 214, pad 174 214 46, ild 216 174, pad 174 174 46, ild 217 174,
  pad 174 72 215, ild 218 174, pad 174 73 215, ild 219 174, pad 209 209 219,
  tbl 220 217 218 170, tbl 182 217 218 171, addE 210 182, tbl 182 220 216 171, addE 210 182,
  tbl 221 217 216 170, tbl 182 217 216 171, addE 211 182, tbl 182 221 218 171, addE 211 182,
  tbl 222 218 217 170, tbl 182 218 217 171, addE 212 182, tbl 182 222 216 171, addE 212 182,
  tbl 223 220 216 170, pad 174 72 215, ist 174 223,
  .ite 219 10 (sq [pad 174 73 215, ist 174 11, pad 174 133 167, ist 174 215, pin 167]) skp,
  pin 214, pin 213]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

/-! ### RE: the estimate for every index record -/
/-- complex update of the path coefficient with term value `x_b`, `adj`, denominator -/
def cUpd : Stmt2 := sq [
  ipow 210 89 90, ipow 211 91 92, ipow 212 93 94, rcn 97 (1 / 2),
  rad 95 91 93, rmu 95 95 97, rsu 95 89 95, rad 96 92 94, rmu 96 96 97, rsu 96 90 96,
  p2r 99 209, rmu 98 85 86, rmu 98 98 99,
  rmu 30 83 87, rmu 31 84 88, rsu 30 30 31, rmu 32 83 88, rmu 33 84 87, rad 31 32 33,
  rmu 32 30 95, rmu 33 31 96, rsu 83 32 33, rmu 32 30 96, rmu 33 31 95, rad 84 32 33,
  rdi 83 83 98, rdi 84 84 98]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

/-! ### RE: the estimate for every index record -/
/-- the term branch: valid term `u = p202` -/
def termE : Stmt2 := sq [pad 174 53 194, ild 206 174, pad 206 206 202, ild 207 206, rld 86 206,
  pad 174 207 18, pde 174, pde 174, rld 87 174, pin 174, rld 88 174,
  ild 208 207, ps 209 0, ps 210 0, ps 211 0, ps 212 0, ps 213 0, pcp 214 207, pin 214,
  .loop 208 213 bBody, cUpd]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

/-! ### RE: the estimate for every index record -/
/-- one step of the path -/
def stepE : Stmt2 := sq [ild 186 185, pad 174 166 186, ild 187 174, pin 174, ild 188 174, pad 174 174 43, pin 174,
  ild 189 174, pin 174, pcp 190 174, pad 191 190 79, pin 191,
  pcp 192 187, pcp 193 187, pin 193, .loop 193 167 modBody,
  pad 174 133 192, ild 194 174,
  ps 195 0, pcp 196 188, pcp 197 188, pin 197, .loop 197 167 divBody,
  .ite 196 192 (pcp 198 195) (sq [pcp 198 195, pin 198]),
  p2r 85 198, p2r 99 188, rdi 85 85 99,
  pad 174 52 194, ild 199 174, pad 174 70 194, ild 200 174,
  .ite 201 189
    (sq [pad 174 191 200, ild 202 174, .ite 199 202 (ps 203 0) (ps 203 1)])
    (sq [pad 174 190 200, pad 174 174 43, ild 204 174, pad 174 71 194, ild 174 174, pad 174 174 204, ild 202 174,
      .ite 202 205 (ps 203 0) (ps 203 1)]),
  .ite 203 10 (sq [rcn 83 0, rcn 84 0]) termE,
  pad 166 166 186, pad 166 166 79, pad 166 166 78, pad 166 166 224, pin 185, pin 185, pin 225]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

/-! ### RE: the estimate for every index record -/
/-- check `Q = R` at list position `p226` -/
def chkBody : Stmt2 := sq [pad 174 133 226, ild 227 174, pad 174 72 227, ild 228 174,
  .ite 169 226 (ps 229 0) (sq [pad 174 165 227, ild 229 174]),
  .ite 228 229 (.ite 229 228 skp (ps 230 0)) (ps 230 0), pin 226]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

/-! ### RE: the estimate for every index record -/
/-- cleanup at list position `p226` -/
def clrBody : Stmt2 := sq [pad 174 133 226, ild 227 174, pad 174 72 227, ist 174 10, pad 174 73 227, ist 174 10,
  pin 226]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

/-! ### RE: the estimate for every index record -/
/-- one block (sample) for the current record -/
def blockE : Stmt2 := sq [ild 164 163, rld 82 163, pcp 165 163, pin 165, pad 166 165 0,
  ps 167 0, ps 168 0, ps 172 0, pcp 173 160, pin 173, .loop 169 172 initBody, ipow 168 83 84,
  pcp 185 156, ps 225 0, .loop 164 225 stepE,
  ps 230 1, ps 226 0, .loop 167 226 chkBody,
  p2r 34 230, rmu 35 82 34, rmu 36 35 83, rad 80 80 36, rmu 36 35 84, rad 81 81 36,
  ps 226 0, .loop 167 226 clrBody,
  pcp 163 166]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

/-! ### RE: the estimate for every index record -/
/-- one record of RE -/
def recE : Stmt2 := sq [ild 231 161,
  .ite 231 10 skp (sq [rcn 80 0, rcn 81 0, ild 169 160, pcp 163 159, .loop 121 163 blockE,
    rst 160 80, pad 174 160 43, rst 174 81]),
  pad 160 160 18, pin 161, pin 162]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

/-! ### RE: the estimate for every index record -/
/-- RE -/
def RE : Stmt2 := sq [ps 170 4, ps 171 20, ps 201 7, ps 205 (-1), pad 224 43 43, pad 224 224 45,
  pcp 160 12, pin 160, pcp 161 50, ps 162 0, .loop 14 162 recE]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

/-! ### RF: output `(acc − Ê(λ)) / t` into the value cells -/
def rfBody : Stmt2 := sq [rld 30 160, pad 174 160 43, rld 31 174, pcp 174 160, pin 174, rld 32 174, pin 174,
  rld 33 174, rsu 30 30 32, rdi 30 30 50, rsu 31 31 33, rdi 31 31 50, pad 174 160 18, pde 174, pde 174,
  rst 174 30, pin 174, rst 174 31, pad 160 160 18, pin 162]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

/-! ### RF: output `(acc − Ê(λ)) / t` into the value cells -/
def RF : Stmt2 := sq [pcp 160 12, pin 160, ps 162 0, .loop 14 162 rfBody]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

/-! ### RF: output `(acc − Ê(λ)) / t` into the value cells -/
/-- the deterministic part before the coins -/
def RPre (k : ℕ) : Stmt2 := sq [RB k, RC, RD1, RD2 k, RD2tail]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth

/-! ### RF: output `(acc − Ê(λ)) / t` into the value cells -/
/-- the deterministic part after the coins -/
def RPost : Stmt2 := sq [RD3, RE, RF]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- postcondition of `RB2` -/
def RB2post (n : ℕ) (t : MState) (u : MState) : Prop :=
  let NC := t.core.ptrs 52
  let LST := t.core.ptrs 54
  let K := t.core.ptrs 14
  u.core.mem = t.core.mem ∧ u.core.regs = t.core.regs ∧ u.output = t.output ∧
      u.durations = t.durations ∧
      (∀ q, q ∉ ({55, 56, 57, 58, 59, 74, 75, 76, 77} : Set ℕ) → u.core.ptrs q = t.core.ptrs q) ∧
      u.core.ptrs 75 = LST + n * K ∧ u.core.ptrs 77 = n * K ∧ u.core.ptrs 76 = LST + n * K + n * K ∧
      (∀ i : ℕ, i < n → u.intMem (NC + i) = 0 ∧ u.intMem (NC + n + i) = LST + i * K ∧
        u.intMem (NC + 4 * n + i) = 0 ∧ u.intMem (NC + 5 * n + i) = 0) ∧
      (∀ z, ¬ (NC ≤ z ∧ z < NC + 2 * n) → ¬ (NC + 4 * n ≤ z ∧ z < NC + 6 * n) → u.intMem z = t.intMem z)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- postcondition/invariant of the append loop after `r` sites -/
def addInv (t : MState) (NC LST K nK b : ℤ) (n : ℕ) (site : ℕ → ℤ) (c : ℤ → ℤ) (r : ℕ) (u : MState) : Prop :=
  u.core.mem = t.core.mem ∧ u.core.regs = t.core.regs ∧ u.output = t.output ∧ u.durations = t.durations ∧
  (∀ q, q ∉ ({65, 66, 67, 68, 69, 80, 81, 82} : Set ℕ) → u.core.ptrs q = t.core.ptrs q) ∧
  u.core.ptrs 65 = r ∧ u.core.ptrs 66 = b + 1 + r ∧
  (∀ i : ℤ, 0 ≤ i → i < n → u.intMem (NC + i) = c i + (if ∃ r' < r, site r' = i then 1 else 0)) ∧
  (∀ r' < r, u.intMem (LST + site r' * K + c (site r')) = b ∧ u.intMem (LST + site r' * K + c (site r') + nK) = 0) ∧
  (∀ z, ¬ (NC ≤ z ∧ z < NC + n) → (∀ r' < r, z ≠ LST + site r' * K + c (site r') ∧
      z ≠ LST + site r' * K + c (site r') + nK) → u.intMem z = t.intMem z)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def recA (k : ℕ) (p : ℤ) (j : ℕ) : ℤ := p + 1 + j * (3 * k + 3)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def szR (k : ℕ) (im : ℤ → ℤ) (p : ℤ) (j : ℕ) : ℤ := im (recA k p j)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def siteR (k : ℕ) (im : ℤ → ℤ) (p : ℤ) (j r : ℕ) : ℤ := im (recA k p j + 1 + r)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def l1R (k : ℕ) (im : ℤ → ℤ) (p : ℤ) (j r : ℕ) : ℤ := im (recA k p j + 1 + k + r)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def idxR (k : ℕ) (im : ℤ → ℤ) (p : ℤ) (j : ℕ) : Prop :=
  szR k im p j ≤ k ∧ ∃ r : ℕ, (r : ℤ) < szR k im p j ∧ 0 < l1R k im p j r
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def memR (k : ℕ) (im : ℤ → ℤ) (p : ℤ) (j : ℕ) (i : ℤ) : Prop :=
  ∃ r : ℕ, (r : ℤ) < szR k im p j ∧ siteR k im p j r = i
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open Classical in
def lstR (k : ℕ) (im : ℤ → ℤ) (p : ℤ) (i : ℤ) (J : ℕ) : List ℕ :=
  (List.range J).filter (fun j => decide (idxR k im p j ∧ memR k im p j i))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- well-formed records (as written by the record phase) -/
def RecWF (n k : ℕ) (im : ℤ → ℤ) (p : ℤ) (K : ℕ) : Prop :=
  ∀ j < K, 0 ≤ szR k im p j ∧ szR k im p j ≤ k + 1 ∧ (szR k im p j ≤ k →
    (∀ r : ℕ, (r : ℤ) < szR k im p j → 0 ≤ siteR k im p j r ∧ siteR k im p j r < n ∧ 0 ≤ l1R k im p j r) ∧
    (∀ r r' : ℕ, r < r' → (r' : ℤ) < szR k im p j → siteR k im p j r < siteR k im p j r'))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def RBS : Set ℕ := {60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 80, 81, 82}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- frame part of the `RB3` invariant -/
def rb3Fr (t u : MState) : Prop :=
  u.core.mem = t.core.mem ∧ u.core.regs = t.core.regs ∧ u.output = t.output ∧ u.durations = t.durations ∧
  (∀ q, q ∉ RBS → u.core.ptrs q = t.core.ptrs q)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open Classical in
/-- memory part of the `RB3` invariant after `j` records -/
def rb3Mem (n k K : ℕ) (t : MState) (j : ℕ) (u : MState) : Prop :=
  (∀ j' < j, u.intMem (t.core.ptrs 50 + j') = if idxR k t.intMem (t.core.ptrs 12) j' then 1 else 0) ∧
  (∀ i : ℤ, 0 ≤ i → i < n → u.intMem (t.core.ptrs 52 + i) = (lstR k t.intMem (t.core.ptrs 12) i j).length) ∧
  (∀ i : ℤ, 0 ≤ i → i < n → ∀ v < (lstR k t.intMem (t.core.ptrs 12) i j).length,
     u.intMem (t.core.ptrs 54 + i * K + v) = recA k (t.core.ptrs 12) ((lstR k t.intMem (t.core.ptrs 12) i j).getD v 0) ∧
     u.intMem (t.core.ptrs 54 + i * K + v + n * K) = 0) ∧
  (∀ z, (z < t.core.ptrs 50 ∨ (t.core.ptrs 52 + n ≤ z ∧ z < t.core.ptrs 54)) → u.intMem z = t.intMem z)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- invariant of the record loop of `RB3` after `j` records (`t`: state at the start of `RB3`) -/
def rb3Inv (n k K : ℕ) (t : MState) (j : ℕ) (u : MState) : Prop :=
  rb3Fr t u ∧ u.core.ptrs 60 = recA k (t.core.ptrs 12) j ∧ u.core.ptrs 61 = t.core.ptrs 50 + j ∧
  u.core.ptrs 62 = j ∧ rb3Mem n k K t j u
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- the hypotheses at the start of `RB3` -/
structure RB3Pre (n k K : ℕ) (t : MState) : Prop where
  p18 : t.core.ptrs 18 = 3 * k + 3
  p46 : t.core.ptrs 46 = k
  p10 : t.core.ptrs 10 = 0
  p14 : t.core.ptrs 14 = K
  p0 : t.core.ptrs 0 = n
  p77 : t.core.ptrs 77 = n * K
  p50 : t.core.ptrs 50 = recA k (t.core.ptrs 12) K
  p52 : t.core.ptrs 52 = t.core.ptrs 50 + K
  p53 : t.core.ptrs 53 = t.core.ptrs 52 + n
  p54 : t.core.ptrs 54 = t.core.ptrs 52 + 6 * n
  nc0 : ∀ i : ℤ, 0 ≤ i → i < n → t.intMem (t.core.ptrs 52 + i) = 0
  lb : ∀ i : ℤ, 0 ≤ i → i < n → t.intMem (t.core.ptrs 52 + n + i) = t.core.ptrs 54 + i * K
  wf : RecWF n k t.intMem (t.core.ptrs 12) K
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- round-start hypotheses used by `RB` -/
structure RBPre (n k K : ℕ) (s : MState) : Prop where
  p0 : s.core.ptrs 0 = n
  p10 : s.core.ptrs 10 = 0
  p14 : s.core.ptrs 14 = K
  p18 : s.core.ptrs 18 = 3 * k + 3
  p46 : s.core.ptrs 46 = k
  wf : RecWF n k s.intMem (s.core.ptrs 12) K
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def RBset : Set ℕ := {50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71,
  72, 73, 74, 75, 76, 77, 80, 81, 82}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open Classical in
/-- what `RB` establishes (`s`: round-start state) -/
structure RBPost (n k K : ℕ) (s v : MState) : Prop where
  mem : v.core.mem = s.core.mem
  regs : v.core.regs = s.core.regs
  output : v.output = s.output
  durations : v.durations = s.durations
  ptrs : ∀ q, q ∉ RBset → v.core.ptrs q = s.core.ptrs q
  q50 : v.core.ptrs 50 = recA k (s.core.ptrs 12) K
  q52 : v.core.ptrs 52 = recA k (s.core.ptrs 12) K + K
  q53 : v.core.ptrs 53 = v.core.ptrs 52 + n
  q70 : v.core.ptrs 70 = v.core.ptrs 52 + 2 * n
  q71 : v.core.ptrs 71 = v.core.ptrs 52 + 3 * n
  q72 : v.core.ptrs 72 = v.core.ptrs 52 + 4 * n
  q73 : v.core.ptrs 73 = v.core.ptrs 52 + 5 * n
  q54 : v.core.ptrs 54 = v.core.ptrs 52 + 6 * n
  q75 : v.core.ptrs 75 = v.core.ptrs 54 + n * K
  q77 : v.core.ptrs 77 = n * K
  q76 : v.core.ptrs 76 = v.core.ptrs 54 + n * K + n * K
  flag : ∀ j < K, v.intMem (v.core.ptrs 50 + j) = if idxR k s.intMem (s.core.ptrs 12) j then 1 else 0
  cnt : ∀ i : ℤ, 0 ≤ i → i < n → v.intMem (v.core.ptrs 52 + i) = (lstR k s.intMem (s.core.ptrs 12) i K).length
  lst : ∀ i : ℤ, 0 ≤ i → i < n → ∀ u < (lstR k s.intMem (s.core.ptrs 12) i K).length,
     v.intMem (v.core.ptrs 54 + i * K + u) = recA k (s.core.ptrs 12) ((lstR k s.intMem (s.core.ptrs 12) i K).getD u 0) ∧
     v.intMem (v.core.ptrs 54 + i * K + u + n * K) = 0
  lb : ∀ i : ℤ, 0 ≤ i → i < n → v.intMem (v.core.ptrs 53 + i) = v.core.ptrs 54 + i * K
  qa : ∀ i : ℤ, 0 ≤ i → i < n → v.intMem (v.core.ptrs 72 + i) = 0 ∧ v.intMem (v.core.ptrs 73 + i) = 0
  low : ∀ z, z < v.core.ptrs 50 → v.intMem z = s.intMem z
  mid : ∀ z, v.core.ptrs 53 + n ≤ z → z < v.core.ptrs 72 → v.intMem z = s.intMem z
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- integer memories agreeing on the record region -/
def RecAgree (k : ℕ) (p : ℤ) (K : ℕ) (im im' : ℤ → ℤ) : Prop := ∀ z, z < recA k p K → im z = im' z
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.CW
/-- cumulative weights -/
def cum (w : ℕ → ℝ) (u : ℕ) : ℝ := ∑ i ∈ Finset.range u, w i
end LindbladStructLearn.Mach.CW

namespace LindbladStructLearn.Mach.CW
/-- number of terms whose cumulative end is at most `x` -/
def ucnt (w : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℕ := ((Finset.range N).filter (fun u => cum w (u + 1) ≤ x)).card
end LindbladStructLearn.Mach.CW

namespace LindbladStructLearn.Mach.CW
/-- cell `c` of a table with `nc` cells and total weight `W` -/
def cellU (w : ℕ → ℝ) (N nc : ℕ) (c : ℕ) : ℕ := ucnt w N (c * (cum w N / nc))
end LindbladStructLearn.Mach.CW

namespace LindbladStructLearn.Mach.CW
/-- cells assigned to `u` -/
def ccnt (w : ℕ → ℝ) (N nc : ℕ) (u : ℕ) : ℕ := ((Finset.range nc).filter (fun c => cellU w N nc c = u)).card
end LindbladStructLearn.Mach.CW

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- weight of the record at address `a` (real value cells at `a+3k+1`, `a+3k+2`) -/
def wrec (k : ℕ) (rm : ℤ → ℝ) (a : ℤ) : ℝ := |rm (a + 3 * k + 1)| + |rm (a + 3 * k + 2)|
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- number of doublings: smallest `b` with `N ≤ 2^b` -/
def nbits (N : ℕ) : ℕ := Nat.find (⟨N, Nat.lt_two_pow_self.le⟩ : ∃ b, N ≤ 2 ^ b)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
/-- weights of the terms of the current site (list base `p84`) -/
def wsite (k : ℕ) (v : MState) : ℕ → ℝ := fun u => wrec k v.core.mem (v.intMem (v.core.ptrs 84 + u))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
/-- value written into cell `c` -/
def cellval (w : ℕ → ℝ) (N nc c : ℕ) : ℤ := if cellU w N nc c < N then (cellU w N nc c : ℤ) else -1
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
/-- count of the cells `c' < c` assigned to `u` -/
def ccntP (w : ℕ → ℝ) (N nc c u : ℕ) : ℕ := ((Finset.range c).filter (fun c' => cellU w N nc c' = u)).card
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
/-- the tail of the cell body (after the advance) -/
def cellTail : Stmt2 := sq [pad 94 76 89,
  .ite 83 88 (ps 95 (-1)) (sq [pcp 95 88, pad 96 84 88, pad 96 96 77, ild 97 96, pin 97, ist 96 97]),
  ist 94 95, rad 33 33 31, pin 89]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
/-- previous advance position -/
def pu (w : ℕ → ℝ) (N nc c : ℕ) : ℕ := if c = 0 then 0 else cellU w N nc (c - 1)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
/-- invariant of the cell loop -/
def cellInv (k N nc : ℕ) (v : MState) (c : ℕ) (x : MState) : Prop :=
  let w := wsite k v
  let L := v.core.ptrs 84
  let nK := v.core.ptrs 77
  let cel := v.core.ptrs 76
  x.core.mem = v.core.mem ∧ x.output = v.output ∧ x.durations = v.durations ∧
  (∀ q, q ≠ 88 → q ≠ 89 → q ≠ 90 → q ≠ 91 → q ≠ 92 → q ≠ 93 → q ≠ 94 → q ≠ 95 → q ≠ 96 → q ≠ 97 →
    x.core.ptrs q = v.core.ptrs q) ∧
  (∀ q, q ≠ 20 → q ≠ 21 → q ≠ 22 → q ≠ 23 → q ≠ 32 → q ≠ 33 → q ≠ 34 → q ≠ 35 → x.core.regs q = v.core.regs q) ∧
  x.core.ptrs 89 = c ∧ x.core.ptrs 88 = pu w N nc c ∧ x.core.regs 32 = cum w (pu w N nc c) ∧
  x.core.regs 33 = c * v.core.regs 31 ∧
  (∀ c' < c, x.intMem (cel + c') = cellval w N nc c') ∧
  (∀ u < N, x.intMem (L + u + nK) = ccntP w N nc c u) ∧
  (∀ z, (∀ c' < c, z ≠ cel + c') → (∀ u < N, z ≠ L + u + nK) → x.intMem z = v.intMem z)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- the pTerm value computed for term `u` -/
def ptval (v : MState) (u : ℕ) : ℝ :=
  ((v.intMem (v.core.ptrs 84 + u + v.core.ptrs 77) : ℤ) : ℝ) / (v.core.ptrs 87 : ℝ) * v.core.regs 39 +
    v.core.regs 42 / (v.core.ptrs 85 : ℝ)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
/-- per-site data read from the reference state `v0` (start of the site loop of `RC`) -/
def Nj (v0 : MState) (j : ℕ) : ℕ := (v0.intMem (v0.core.ptrs 52 + j)).toNat
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
def Lj (v0 : MState) (j : ℕ) : ℤ := v0.intMem (v0.core.ptrs 53 + j)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
def wj (k : ℕ) (v0 : MState) (j : ℕ) : ℕ → ℝ := fun u => wrec k v0.core.mem (v0.intMem (Lj v0 j + u))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
def bpj (v0 : MState) (j : ℕ) : ℕ := nbits (Nj v0 j)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
def ncj (v0 : MState) (j : ℕ) : ℕ := 8 * 2 ^ bpj v0 j
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
def celj (v0 : MState) (j : ℕ) : ℤ := v0.core.ptrs 76 + ∑ i ∈ Finset.range j, (ncj v0 i : ℤ)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
def maxbp (v0 : MState) (j : ℕ) : ℕ := (Finset.range j).sup (bpj v0)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
def ptv (k : ℕ) (v0 : MState) (j u : ℕ) : ℝ :=
  (ccnt (wj k v0 j) (Nj v0 j) (ncj v0 j) u : ℝ) / (ncj v0 j : ℝ) * (7 / 8) + (1 / 8) / ((2 : ℝ) ^ bpj v0 j)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
/-- hypotheses at the start of the site loop of `RC` -/
structure RCPre (n k K : ℕ) (v0 : MState) : Prop where
  p0 : v0.core.ptrs 0 = n
  p10 : v0.core.ptrs 10 = 0
  p18 : v0.core.ptrs 18 = 3 * k + 3
  r25 : v0.core.regs 25 = 0
  r39 : v0.core.regs 39 = 7 / 8
  r42 : v0.core.regs 42 = 1 / 8
  p55 : v0.core.ptrs 55 = 0
  p57 : v0.core.ptrs 57 = v0.core.ptrs 52
  p58 : v0.core.ptrs 58 = v0.core.ptrs 53
  p59 : v0.core.ptrs 59 = v0.core.ptrs 70
  p74 : v0.core.ptrs 74 = v0.core.ptrs 71
  p78 : v0.core.ptrs 78 = 0
  q53 : v0.core.ptrs 53 = v0.core.ptrs 52 + n
  q70 : v0.core.ptrs 70 = v0.core.ptrs 52 + 2 * n
  q71 : v0.core.ptrs 71 = v0.core.ptrs 52 + 3 * n
  q54 : v0.core.ptrs 54 = v0.core.ptrs 52 + 6 * n
  q77 : v0.core.ptrs 77 = n * K
  q76 : v0.core.ptrs 76 = v0.core.ptrs 54 + n * K + n * K
  Kpos : 0 < K
  nc0 : ∀ j < n, 0 ≤ v0.intMem (v0.core.ptrs 52 + j) ∧ v0.intMem (v0.core.ptrs 52 + j) ≤ K
  lb : ∀ j < n, Lj v0 j = v0.core.ptrs 54 + j * K
  cc0 : ∀ j < n, ∀ u < Nj v0 j, v0.intMem (Lj v0 j + u + v0.core.ptrs 77) = 0
  recb : ∀ j < n, ∀ u < Nj v0 j, v0.intMem (Lj v0 j + u) + 3 * k + 2 < v0.core.ptrs 52
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
def RCSp : Set ℕ := {55, 57, 58, 59, 74, 76, 78, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
def RCSr : Set ℕ := {20, 21, 22, 23, 30, 31, 32, 33, 34, 35, 36, 37, 38, 40, 41}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
/-- invariant of the site loop of `RC` after `j` sites -/
def rcInv (k : ℕ) (v0 : MState) (j : ℕ) (x : MState) : Prop :=
  x.output = v0.output ∧ x.durations = v0.durations ∧
  (∀ q, q ∉ RCSr → x.core.regs q = v0.core.regs q) ∧
  (∀ q, q ∉ RCSp → x.core.ptrs q = v0.core.ptrs q) ∧
  x.core.ptrs 55 = j ∧ x.core.ptrs 57 = v0.core.ptrs 52 + j ∧ x.core.ptrs 58 = v0.core.ptrs 53 + j ∧
  x.core.ptrs 59 = v0.core.ptrs 70 + j ∧ x.core.ptrs 74 = v0.core.ptrs 71 + j ∧
  x.core.ptrs 76 = celj v0 j ∧ x.core.ptrs 78 = maxbp v0 j ∧
  (∀ j' < j, x.intMem (v0.core.ptrs 70 + j') = bpj v0 j' ∧ x.intMem (v0.core.ptrs 71 + j') = celj v0 j') ∧
  (∀ j' < j, ∀ c < ncj v0 j', x.intMem (celj v0 j' + c) = cellval (wj k v0 j') (Nj v0 j') (ncj v0 j') c) ∧
  (∀ j' < j, ∀ u < Nj v0 j', x.intMem (Lj v0 j' + u + v0.core.ptrs 77) =
      ccnt (wj k v0 j') (Nj v0 j') (ncj v0 j') u) ∧
  (∀ z, ¬ (v0.core.ptrs 70 ≤ z ∧ z < v0.core.ptrs 70 + j) → ¬ (v0.core.ptrs 71 ≤ z ∧ z < v0.core.ptrs 71 + j) →
    ¬ (v0.core.ptrs 76 ≤ z ∧ z < celj v0 j) →
    (∀ j' < j, ∀ u < Nj v0 j', z ≠ Lj v0 j' + u + v0.core.ptrs 77) → x.intMem z = v0.intMem z) ∧
  (∀ j' < j, ∀ u < Nj v0 j', x.core.mem (Lj v0 j' + u) = ptv k v0 j' u) ∧
  (∀ z, (∀ j' < j, ∀ u < Nj v0 j', z ≠ Lj v0 j' + u) → x.core.mem z = v0.core.mem z)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
def siteCost (N bp : ℕ) : ℕ := 27 + (N * 21 + 1) + (bp * 4 + 1) + (39 * (8 * 2 ^ bp) + 28 * N + 1) + (N * 14 + 1)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
/-- facts about memory at the start of a site, derived from the invariant -/
structure SiteRead (n k K : ℕ) (v0 x : MState) (j : ℕ) : Prop where
  nc : x.intMem (v0.core.ptrs 52 + j) = Nj v0 j
  lb : x.intMem (v0.core.ptrs 53 + j) = Lj v0 j
  lst : ∀ u < Nj v0 j, x.intMem (Lj v0 j + u) = v0.intMem (Lj v0 j + u)
  cc : ∀ u < Nj v0 j, x.intMem (Lj v0 j + u + v0.core.ptrs 77) = 0
  val : ∀ u < Nj v0 j, ∀ d : ℤ, 0 ≤ d → d ≤ 3 * k + 2 →
    x.core.mem (v0.intMem (Lj v0 j + u) + d) = v0.core.mem (v0.intMem (Lj v0 j + u) + d)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
/-- the state after the `RC` prefix -/
def rcStart (s : MState) : MState :=
  ains (.core (.pcopy 74 71)) (ains (.core (.pcopy 59 70)) (ains (.core (.pcopy 58 53))
    (ains (.core (.pcopy 57 52)) (ains (.core (.pset 55 0)) (ains (.core (.pset 78 0))
    (ains (.core (.const 42 (1 / 8))) (ains (.core (.const 39 (7 / 8))) (ains (.core (.const 25 0)) s))))))))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
def rcCost (v0 : MState) (n : ℕ) : ℕ := 9 + (∑ j ∈ Finset.range n, (siteCost (Nj v0 j) (bpj v0 j) + 2) + 1) + 1
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma gam_exists (v0 thr : ℝ) (hthr : 0 < thr) : ∃ i : ℕ, v0 * (3 / 4) ^ i ≤ thr := by
  rcases le_or_gt v0 0 with h | h
  · exact ⟨0, by simp; linarith⟩
  · obtain ⟨i, hi⟩ := exists_pow_lt_of_lt_one (show 0 < thr / v0 by positivity) (show (3 / 4 : ℝ) < 1 by norm_num)
    exact ⟨i, by rw [lt_div_iff₀ h] at hi; linarith⟩
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- number of `3/4`-contractions until `v0 (3/4)^i ≤ thr` -/
noncomputable def gamN (v0 thr : ℝ) (hthr : 0 < thr) : ℕ := Nat.find (gam_exists v0 thr hthr)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
lemma j_exists (X : ℝ) : ∃ j : ℕ, X ≤ 2 ^ j := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt X (show (1 : ℝ) < 2 by norm_num)
  exact ⟨j, hj.le⟩
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- smallest `j` with `X ≤ 2^j` -/
noncomputable def jN (X : ℝ) : ℕ := Nat.find (j_exists X)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- samples at level `ℓ` -/
noncomputable def mlev (m : ℝ) (ℓ : ℕ) : ℕ := ⌈m * (3 / 4) ^ ℓ⌉₊
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- per-sample factor at level `ℓ` -/
noncomputable def flev (t m : ℝ) (ℓ : ℕ) : ℝ := t ^ ℓ / ℓ.factorial / (mlev m ℓ : ℝ)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- invariant of the level loop -/
def levInv (t m : ℝ) (x : MState) (ℓ : ℕ) (y : MState) : Prop :=
  y.output = x.output ∧ y.durations = x.durations ∧
  (∀ q, q ≠ 106 → q ≠ 107 → q ≠ 109 → q ≠ 110 → y.core.ptrs q = x.core.ptrs q) ∧
  (∀ q, q ≠ 58 → q ≠ 67 → q ≠ 68 → q ≠ 69 → q ≠ 70 → q ≠ 71 → y.core.regs q = x.core.regs q) ∧
  y.core.ptrs 106 = ℓ ∧ y.core.regs 67 = m * (3 / 4) ^ ℓ ∧ y.core.regs 68 = t ^ ℓ / ℓ.factorial ∧
  (∀ l, 1 ≤ l → l ≤ ℓ → y.intMem (x.core.ptrs 76 + l) = mlev m l ∧ y.core.mem (x.core.ptrs 76 + l) = flev t m l) ∧
  (∀ z, (∀ l, 1 ≤ l → l ≤ ℓ → z ≠ x.core.ptrs 76 + l) → y.intMem z = x.intMem z ∧ y.core.mem z = x.core.mem z)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def levCost (m : ℝ) (ℓ : ℕ) : ℕ := 17 + 8 * mlev m (ℓ + 1)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- the round parameters computed by `RD1` -/
structure RParams where
  t : ℝ
  eta : ℝ
  delta : ℝ
  T : ℤ
  K : ℕ
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
noncomputable def RParams.teta (P : RParams) : ℝ := P.t * P.eta
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
noncomputable def RParams.X (P : RParams) : ℝ := (P.K : ℝ) * (max P.T 1 : ℤ) * 8 / P.delta
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
noncomputable def RParams.Gam (P : RParams) (h : 0 < P.teta) : ℕ := gamN 3 (P.teta / 8) (by positivity)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
noncomputable def RParams.J (P : RParams) : ℕ := jN P.X
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
noncomputable def RParams.m (P : RParams) : ℝ := P.J * 768 / (P.teta * P.teta)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- what `RD1` establishes -/
structure RD1Post (P : RParams) (h : 0 < P.teta) (s y : MState) : Prop where
  output : y.output = s.output
  durations : y.durations = s.durations
  ptrs : ∀ q, q < 100 ∨ 110 < q → y.core.ptrs q = s.core.ptrs q
  regs : ∀ q, q < 50 ∨ 71 < q → y.core.regs q = s.core.regs q
  gam : y.core.ptrs 101 = P.Gam h
  j0 : y.core.ptrs 105 = P.J
  r50 : y.core.regs 50 = P.t
  r63 : y.core.regs 63 = P.m
  lt : ∀ l, 1 ≤ l → l ≤ P.Gam h → y.intMem (s.core.ptrs 76 + l) = mlev P.m l ∧
    y.core.mem (s.core.ptrs 76 + l) = flev P.t P.m l
  frame : ∀ z, (∀ l, 1 ≤ l → l ≤ P.Gam h → z ≠ s.core.ptrs 76 + l) → y.intMem z = s.intMem z ∧
    y.core.mem z = s.core.mem z
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
noncomputable def rd1Cost (P : RParams) (h : 0 < P.teta) : ℕ :=
  40 + (P.Gam h * 8 + 1) + (P.J * 8 + 1) + (∑ ℓ ∈ Finset.range (P.Gam h), (levCost P.m ℓ + 2) + 1)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- site bits of step `s` -/
def bsv (k s : ℕ) : ℕ := nbits (8 * k * (s + 1))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- block size (in bits) at level `ℓ` -/
def szL (n k BGs : ℕ) (ℓ : ℕ) : ℕ := 2 * n + ∑ s ∈ Finset.range ℓ, (bsv k s + BGs)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- total bits of levels `1..i` -/
def GLs (n k BGs : ℕ) (ml : ℕ → ℕ) (i : ℕ) : ℕ := ∑ l ∈ Finset.range i, ml (l + 1) * szL n k BGs (l + 1)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- invariant of the RD2 level loop -/
def rd2Inv (n k BGs : ℕ) (ml : ℕ → ℕ) (x : MState) (i : ℕ) (y : MState) : Prop :=
  y.core.mem = x.core.mem ∧ y.core.regs = x.core.regs ∧ y.output = x.output ∧ y.durations = x.durations ∧
  (∀ q, q < 111 ∨ 121 < q → y.core.ptrs q = x.core.ptrs q) ∧
  y.core.ptrs 115 = i ∧ y.core.ptrs 116 = 8 * k * i ∧ y.core.ptrs 112 = szL n k BGs i ∧
  y.core.ptrs 113 = GLs n k BGs ml i ∧ y.core.ptrs 111 = x.core.ptrs 111 + 2 * i ∧
  y.core.ptrs 114 = BGs ∧
  (∀ s < i, y.intMem (x.core.ptrs 111 + 2 + 2 * s) = bsv k s ∧
    y.intMem (x.core.ptrs 111 + 3 + 2 * s) = 2 ^ bsv k s) ∧
  (∀ z, (∀ s < i, z ≠ x.core.ptrs 111 + 2 + 2 * s ∧ z ≠ x.core.ptrs 111 + 3 + 2 * s) → y.intMem z = x.intMem z)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def rd2Cost (k : ℕ) (ml : ℕ → ℕ) (i : ℕ) : ℕ := 16 + 4 * bsv k i + 4 * ml (i + 1)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- state after the RD2 prefix -/
def rd2Start (k : ℕ) (s : MState) : MState :=
  ains (.core (.pset 116 0)) (ains (.core (.pset 115 0)) (ains (.core (.pdec 111)) (ains (.core (.pdec 111))
    (ains (.core (.pinc 111)) (ains (.pointerAdd 111 76 101) (ains (.pointerAdd 114 114 43)
    (ains (.pointerAdd 114 79 78) (ains (.core (.pset 113 0)) (ains (.pointerAdd 112 0 0)
    (ains (.core (.pset 48 (8 * k))) s))))))))))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- prefix value of the bits at `bp, bp+1, …` -/
def pref (b : ℤ → ℤ) (bp : ℤ) : ℕ → ℤ
  | 0 => 0
  | i + 1 => pref b bp i + (if 0 < b (bp + i) then 2 ^ i else 0)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- the data of one step written at `w` from bits at `bp` with `b` site bits -/
def StepAt (im bits : ℤ → ℤ) (BG BG' : ℕ) (w bp : ℤ) (b : ℕ) : Prop :=
  (∀ j : ℕ, j ≤ b → im (w + j) = pref bits bp j) ∧ im (w + b + 1) = 2 ^ b ∧
  (∀ j : ℕ, j ≤ 3 → im (w + b + 2 + j) = pref bits (bp + b) j) ∧
  (∀ j : ℕ, j ≤ BG → im (w + b + 6 + j) = pref bits (bp + b + 3) j) ∧
  (∀ j : ℕ, j ≤ BG' → im (w + b + 7 + BG + j) = pref bits (bp + b + 3 + BG) j)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def bitOff (k BG BG' : ℕ) (s : ℕ) : ℕ := ∑ s' ∈ Finset.range s, (bsv k s' + 3 + BG + BG')
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def memOff (k BG BG' : ℕ) (s : ℕ) : ℕ := ∑ s' ∈ Finset.range s, (bsv k s' + BG + BG' + 8)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def stepCost (k BG BG' : ℕ) (s : ℕ) : ℕ := 12 * (bsv k s + 3 + BG + BG') + 40
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- a decoded block of level `ℓ` and factor `f` at address `blk` from bits at `bo` -/
def BlockAt (im : ℤ → ℤ) (rm : ℤ → ℝ) (bits : ℤ → ℤ) (n k BG BG' ℓ : ℕ) (f : ℝ) (blk bo : ℤ) : Prop :=
  im blk = ℓ ∧ rm blk = f ∧
  (∀ j : ℕ, j < n → im (blk + 1 + j) = 2 * bits (bo + 2 * j) + bits (bo + 2 * j + 1)) ∧
  (∀ s < ℓ, StepAt im bits BG BG' (blk + 1 + n + memOff k BG BG' s) (bo + 2 * n + bitOff k BG BG' s) (bsv k s))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def bsz (n k BG BG' ℓ : ℕ) : ℕ := 1 + n + memOff k BG BG' ℓ
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def bbits (n k BG BG' ℓ : ℕ) : ℕ := 2 * n + bitOff k BG BG' ℓ
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def blockCost (n k BG BG' ℓ : ℕ) : ℕ := 11 * n + 1 + (∑ s ∈ Finset.range ℓ, (stepCost k BG BG' s + 2) + 1) + 9
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- invariant of the block loop of one level -/
def lvInv (n k BG BG' ℓ : ℕ) (f : ℝ) (x : MState) (i : ℕ) (y : MState) : Prop :=
  y.core.regs = x.core.regs ∧ y.output = x.output ∧ y.durations = x.durations ∧
  (∀ q, q < 121 ∨ (q = 122 ∨ q = 156 ∨ q = 158) ∨ 158 < q → y.core.ptrs q = x.core.ptrs q) ∧
  y.core.ptrs 123 = i ∧ y.core.ptrs 121 = x.core.ptrs 121 + i * bsz n k BG BG' ℓ ∧
  y.core.ptrs 132 = x.core.ptrs 132 + i * bbits n k BG BG' ℓ ∧
  (∀ i' < i, BlockAt y.intMem y.core.mem x.intMem n k BG BG' ℓ f (x.core.ptrs 121 + i' * bsz n k BG BG' ℓ)
    (x.core.ptrs 132 + i' * bbits n k BG BG' ℓ)) ∧
  (∀ z, z < x.core.ptrs 121 ∨ x.core.ptrs 121 + i * bsz n k BG BG' ℓ ≤ z → y.intMem z = x.intMem z) ∧
  (∀ z, (∀ i' < i, z ≠ x.core.ptrs 121 + i' * bsz n k BG BG' ℓ) → y.core.mem z = x.core.mem z)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- address of the first block of level `L+1` -/
def blkBase (n k BG BG' : ℕ) (ml : ℕ → ℕ) (B0 : ℤ) (L : ℕ) : ℤ :=
  B0 + ∑ l ∈ Finset.range L, (ml (l + 1) * bsz n k BG BG' (l + 1) : ℕ)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- bit offset of the first block of level `L+1` -/
def bitBase (n k BG BG' : ℕ) (ml : ℕ → ℕ) (b0 : ℤ) (L : ℕ) : ℤ :=
  b0 + ∑ l ∈ Finset.range L, (ml (l + 1) * bbits n k BG BG' (l + 1) : ℕ)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def lvlCost (n k BG BG' : ℕ) (ml : ℕ → ℕ) (l : ℕ) : ℕ :=
  5 + (ml (l + 1) * (blockCost n k BG BG' (l + 1) + 2) + 1)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- invariant of the RD3 level loop (`x`: state after the RD3 prefix, `x0`: memory reference) -/
def rd3Inv (n k BG BG' : ℕ) (ml : ℕ → ℕ) (fl : ℕ → ℝ) (x : MState) (L : ℕ) (y : MState) : Prop :=
  y.output = x.output ∧ y.durations = x.durations ∧
  (∀ q, q ≠ 72 → y.core.regs q = x.core.regs q) ∧
  (∀ q, q < 121 ∨ q = 156 ∨ 158 < q → y.core.ptrs q = x.core.ptrs q) ∧ y.core.ptrs 122 = L ∧
  y.core.ptrs 121 = blkBase n k BG BG' ml (x.core.ptrs 121) L ∧
  y.core.ptrs 132 = bitBase n k BG BG' ml (x.core.ptrs 132) L ∧
  (∀ l < L, ∀ i < ml (l + 1), BlockAt y.intMem y.core.mem x.intMem n k BG BG' (l + 1) (fl (l + 1))
    (blkBase n k BG BG' ml (x.core.ptrs 121) l + i * bsz n k BG BG' (l + 1))
    (bitBase n k BG BG' ml (x.core.ptrs 132) l + i * bbits n k BG BG' (l + 1))) ∧
  (∀ z, z < x.core.ptrs 121 ∨ blkBase n k BG BG' ml (x.core.ptrs 121) L ≤ z → y.intMem z = x.intMem z) ∧
  (∀ z, z < x.core.ptrs 121 → y.core.mem z = x.core.mem z)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def rd3Start (s : MState) : MState :=
  ains (.core (.pset 122 0)) (ains (.core (.pinc 156)) (ains (.pointerAdd 156 76 101)
    (ains (.core (.pcopy 159 121)) (ains (.pointerAdd 121 137 113) (ains (.core (.pcopy 132 137)) s)))))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- real and imaginary part of `i^e` for `e ∈ {0,1,2,3}` -/
def ipv (e : ℤ) : ℝ × ℝ := if e ≤ 0 then (1, 0) else if e ≤ 1 then (0, 1) else if e ≤ 2 then (-1, 0) else (0, -1)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
/-- table facts used by RE -/
structure TabE (k : ℕ) (y : MState) : Prop where
  tab : Tab y.intMem
  p46 : y.core.ptrs 46 = k
  p170 : y.core.ptrs 170 = 4
  p171 : y.core.ptrs 171 = 20
  p47 : y.core.ptrs 47 = 4
  p11 : y.core.ptrs 11 = 1
  p10 : y.core.ptrs 10 = 0
  p45 : y.core.ptrs 45 = 2
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
def initScr : Set ℕ := {167, 168, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
/-- exponent of the start coefficient over the first `r` sites -/
def e0sum (a b R : ℕ → Fin 4) (r : ℕ) : ℕ :=
  ∑ r' ∈ Finset.range r, (phexp (b r') (R r') + phexp (letterMul (b r') (R r')) (a r'))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
/-- invariant of the init loop -/
def initInv (k : ℕ) (x : MState) (site : ℕ → ℤ) (a b R : ℕ → Fin 4) (r : ℕ) (y : MState) : Prop :=
  y.core.mem = x.core.mem ∧ y.core.regs = x.core.regs ∧ y.output = x.output ∧ y.durations = x.durations ∧
  (∀ q, q ∉ initScr → y.core.ptrs q = x.core.ptrs q) ∧
  y.core.ptrs 172 = r ∧ y.core.ptrs 173 = x.core.ptrs 173 + r ∧ y.core.ptrs 167 = x.core.ptrs 167 + r ∧
  y.core.ptrs 168 = (x.core.ptrs 168 + e0sum a b R r) % 4 ∧
  (∀ r' < r, y.intMem (x.core.ptrs 72 + site r') = (letterMul (letterMul (b r') (R r')) (a r') : ℕ) ∧
    y.intMem (x.core.ptrs 73 + site r') = 1 ∧ y.intMem (x.core.ptrs 133 + x.core.ptrs 167 + r') = site r') ∧
  (∀ z, (∀ r' < r, z ≠ x.core.ptrs 72 + site r' ∧ z ≠ x.core.ptrs 73 + site r' ∧
      z ≠ x.core.ptrs 133 + x.core.ptrs 167 + r') → y.intMem z = x.intMem z)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
/-- the block `[tbl d x y 170, tbl 182 x y 171, addE e 182, tbl 182 d z 171, addE e 182]` -/
def trip (d x y z e : ℕ) (s : MState) : MState :=
  (addE e 182).fin ((tbl 182 d z 171).fin ((addE e 182).fin ((tbl 182 x y 171).fin ((tbl d x y 170).fin s))))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
def bScr : Set ℕ := {167, 174, 175, 182, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
/-- the straight prefix of `bBody` -/
def bPre (y : MState) : MState :=
  ains (.pointerAdd 209 209 219) (ains (.integerLoad 219 174) (ains (.pointerAdd 174 73 215)
    (ains (.integerLoad 218 174) (ains (.pointerAdd 174 72 215) (ains (.integerLoad 217 174)
    (ains (.pointerAdd 174 174 46) (ains (.integerLoad 216 174) (ains (.pointerAdd 174 214 46)
    (ains (.integerLoad 215 214) y)))))))))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
def bIte : Stmt2 := .ite 219 10 (sq [pad 174 73 215, ist 174 11, pad 174 133 167, ist 174 215, pin 167]) skp
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
/-- the new sites appended by the term-site loop after `r` sites -/
def newL (site : ℕ → ℤ) (inl : ℕ → ℤ) (r : ℕ) : List ℤ := ((List.range r).filter (fun r' => inl r' = 0)).map site
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
def esum (f : ℕ → ℕ) (r : ℕ) : ℕ := ∑ r' ∈ Finset.range r, f r'
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
/-- invariant of the term-site loop -/
def bInv (x : MState) (site : ℕ → ℤ) (a bb q : ℕ → Fin 4) (inl : ℕ → ℤ) (r : ℕ) (y : MState) : Prop :=
  y.core.mem = x.core.mem ∧ y.core.regs = x.core.regs ∧ y.output = x.output ∧ y.durations = x.durations ∧
  (∀ p, p ∉ bScr → y.core.ptrs p = x.core.ptrs p) ∧
  y.core.ptrs 213 = r ∧ y.core.ptrs 214 = x.core.ptrs 214 + r ∧
  y.core.ptrs 210 = (x.core.ptrs 210 + esum (fun r' => phexp (bb r') (q r') + phexp (letterMul (bb r') (q r')) (a r')) r) % 4 ∧
  y.core.ptrs 211 = (x.core.ptrs 211 + esum (fun r' => phexp (bb r') (a r') + phexp (letterMul (bb r') (a r')) (q r')) r) % 4 ∧
  y.core.ptrs 212 = (x.core.ptrs 212 + esum (fun r' => phexp (q r') (bb r') + phexp (letterMul (q r') (bb r')) (a r')) r) % 4 ∧
  y.core.ptrs 209 = x.core.ptrs 209 + ∑ r' ∈ Finset.range r, inl r' ∧
  y.core.ptrs 167 = x.core.ptrs 167 + (newL site inl r).length ∧
  (∀ r' < r, y.intMem (x.core.ptrs 72 + site r') = (letterMul (letterMul (bb r') (q r')) (a r') : ℕ) ∧
    y.intMem (x.core.ptrs 73 + site r') = 1) ∧
  (∀ j < (newL site inl r).length, y.intMem (x.core.ptrs 133 + x.core.ptrs 167 + j) = (newL site inl r).getD j 0) ∧
  (∀ z, (∀ r' < r, z ≠ x.core.ptrs 72 + site r' ∧ z ≠ x.core.ptrs 73 + site r') →
    (∀ j < (newL site inl r).length, z ≠ x.core.ptrs 133 + x.core.ptrs 167 + j) → y.intMem z = x.intMem z)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
/-- the straight arithmetic tail of `cUpd` -/
def cArith : Stmt2 := sq [rcn 97 (1 / 2),
  rad 95 91 93, rmu 95 95 97, rsu 95 89 95, rad 96 92 94, rmu 96 96 97, rsu 96 90 96,
  p2r 99 209, rmu 98 85 86, rmu 98 98 99,
  rmu 30 83 87, rmu 31 84 88, rsu 30 30 31, rmu 32 83 88, rmu 33 84 87, rad 31 32 33,
  rmu 32 30 95, rmu 33 31 96, rsu 83 32 33, rmu 32 30 96, rmu 33 31 95, rad 84 32 33,
  rdi 83 83 98, rdi 84 84 98]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab phexp letterPhase_eq)
/-- state after the `termE` prefix -/
def tPre (y : MState) : MState :=
  ains (.core (.pinc 214)) (ains (.core (.pcopy 214 207)) (ains (.core (.pset 213 0)) (ains (.core (.pset 212 0))
  (ains (.core (.pset 211 0)) (ains (.core (.pset 210 0)) (ains (.core (.pset 209 0)) (ains (.integerLoad 208 207)
  (ains (.core (.load 88 174)) (ains (.core (.pinc 174)) (ains (.core (.load 87 174)) (ains (.core (.pdec 174))
  (ains (.core (.pdec 174)) (ains (.pointerAdd 174 207 18) (ains (.core (.load 86 206)) (ains (.integerLoad 207 206)
  (ains (.pointerAdd 206 206 202) (ains (.integerLoad 206 174) (ains (.pointerAdd 174 53 194) y))))))))))))))))))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- the term selection of `stepE` -/
def selE : Stmt2 := .ite 201 189
    (sq [pad 174 191 200, ild 202 174, .ite 199 202 (ps 203 0) (ps 203 1)])
    (sq [pad 174 190 200, pad 174 174 43, ild 204 174, pad 174 71 194, ild 174 174, pad 174 174 204, ild 202 174,
      .ite 202 205 (ps 203 0) (ps 203 1)])
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open Classical in
/-- the selected term index and validity flag -/
def selVal (w : MState) : ℤ × ℤ :=
  if 7 ≤ w.core.ptrs 189 then
    let u := w.intMem (w.core.ptrs 191 + w.core.ptrs 200)
    (u, if w.core.ptrs 199 ≤ u then 0 else 1)
  else
    let c := w.intMem (w.core.ptrs 190 + w.core.ptrs 200 + 3)
    let u := w.intMem (w.intMem (w.core.ptrs 71 + w.core.ptrs 194) + c)
    (u, if u ≤ -1 then 0 else 1)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- facts about the state `W` reached right before the coefficient branch of `stepE` -/
structure StepFacts (y W : MState) (b rn pwn L : ℕ) : Prop where
  intMem : W.intMem = y.intMem
  mem : W.core.mem = y.core.mem
  output : W.output = y.output
  durations : W.durations = y.durations
  regs : ∀ q, q ≠ 85 → q ≠ 99 → W.core.regs q = y.core.regs q
  r85 : W.core.regs 85 = ((pwn / L + (if rn % L < pwn % L then 1 else 0) : ℕ) : ℝ) / (pwn : ℝ)
  ptrs : ∀ p, p < 174 ∨ (174 < p ∧ p < 186) ∨ p = 201 ∨ 205 ≤ p → W.core.ptrs p = y.core.ptrs p
  p186 : W.core.ptrs 186 = b
  p189 : W.core.ptrs 189 = y.intMem (y.core.ptrs 166 + b + 5)
  p190 : W.core.ptrs 190 = y.core.ptrs 166 + b + 6
  p191 : W.core.ptrs 191 = y.core.ptrs 166 + b + 6 + y.core.ptrs 79 + 1
  p192 : W.core.ptrs 192 = (rn % L : ℕ)
  p194 : W.core.ptrs 194 = y.intMem (y.core.ptrs 133 + (rn % L : ℕ))
  p199 : W.core.ptrs 199 = y.intMem (y.core.ptrs 52 + y.intMem (y.core.ptrs 133 + (rn % L : ℕ)))
  p200 : W.core.ptrs 200 = y.intMem (y.core.ptrs 70 + y.intMem (y.core.ptrs 133 + (rn % L : ℕ)))
  p202 : W.core.ptrs 202 = (selVal W).1
  p203 : W.core.ptrs 203 = (selVal W).2
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def advS : Stmt2 := sq [pad 166 166 186, pad 166 166 79, pad 166 166 78, pad 166 166 224, pin 185, pin 185, pin 225]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def zeroS : Stmt2 := sq [rcn 83 0, rcn 84 0]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def stepCostE (rn pwn L cT : ℕ) : ℕ := 15 + (rn / L * 4 + 1) + 6 + (pwn / L * 5 + 1) + 4 + 7 + 13 + (cT + 3) + 7
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.AAux
open LindbladTolerant.Testing LindbladStructLearn
variable {n : ℕ}
/-- the intermediate pair determined by a set `T` -/
def mid (A : Finset (Fin n)) (c : Pauli n × Pauli n) : Pauli n × Pauli n :=
  (fun i => if i ∈ A then c.1 i else 0, fun i => if i ∈ A then c.2 i else 0)
end LindbladStructLearn.AAux

namespace LindbladStructLearn.AAux
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
/-- the single Lindblad term superoperator -/
def termSuper (Q : Pauli n × Pauli n) : Super (Qubits n) (Qubits n) :=
  leftRight (pauliMatrix Q.1) (pauliMatrix Q.2) -
      (1 / 2 : ℂ) • (leftRight (pauliMatrix Q.2 * pauliMatrix Q.1) 1 +
        leftRight 1 (pauliMatrix Q.2 * pauliMatrix Q.1))
end LindbladStructLearn.AAux

namespace LindbladStructLearn.AAux
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
open Classical in
/-- site sum of an index-set vector -/
def ss {k : ℕ} (y : Idx n k → ℂ) (i : Fin n) : ℝ :=
  ∑ b : Idx n k, if i ∈ pairSupport b.1 then ‖y b‖ else 0
end LindbladStructLearn.AAux

namespace LindbladStructLearn.AAux
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
lemma ss_nonneg {k : ℕ} (y : Idx n k → ℂ) (i : Fin n) : 0 ≤ ss y i := by
  unfold ss
  apply Finset.sum_nonneg
  intro b _
  split_ifs <;> simp
end LindbladStructLearn.AAux

namespace LindbladStructLearn.AAux
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
def ssN {k : ℕ} (y : Idx n k → ℂ) (i : Fin n) : ℝ≥0 := ⟨ss y i, ss_nonneg y i⟩
end LindbladStructLearn.AAux

namespace LindbladStructLearn.AAux
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
def supN {k : ℕ} (y : Idx n k → ℂ) : ℝ≥0 := Finset.univ.sup (ssN y)
end LindbladStructLearn.AAux

namespace LindbladStructLearn.AAux
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
/-- matrix-valued expectation of `c · Q` over a law of Algorithm-2 states -/
def MExp (μ : FinDist (ℂ × Pauli n × Finset (Fin n))) : Op (Qubits n) :=
  (μ.map (fun o => ((o.1 : ℂ) * o.2.1) • pauliMatrix o.2.2.1)).sum
end LindbladStructLearn.AAux

namespace LindbladStructLearn.AAux
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
/-- adjoint single-term superoperator -/
def termAdj (b : Pauli n × Pauli n) : Super (Qubits n) (Qubits n) :=
  leftRight (pauliMatrix b.2) (pauliMatrix b.1) -
      (1 / 2 : ℂ) • (leftRight (pauliMatrix b.2 * pauliMatrix b.1) 1 +
        leftRight 1 (pauliMatrix b.2 * pauliMatrix b.1))
end LindbladStructLearn.AAux

namespace LindbladStructLearn.AAux
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
/-- weight of site `i` under term weights `wt` -/
def wWeight {k : ℕ} (wt : Idx n k → ℝ) (i : Fin n) : ℝ :=
  ∑ b ∈ Finset.univ.filter (fun b : Idx n k => i ∈ pairSupport b.1), wt b
end LindbladStructLearn.AAux

namespace LindbladStructLearn.AAux
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
/-- one step of Algorithm 2 with term weights `wt` in place of `‖x‖` -/
def wStep {k : ℕ} (x : Idx n k → ℂ) (wt : Idx n k → ℝ) (s : ℂ × Pauli n × Finset (Fin n)) :
    FinDist (ℂ × Pauli n × Finset (Fin n)) :=
  let c := s.1
  let Q := s.2.1
  let A := s.2.2
  let W : ℝ := ∑ j ∈ A, wWeight wt j
  by classical exact
  if W = 0 ∨ c = 0 then [(1, (0, Q, A))]
  else
    ((A ×ˢ (Finset.univ : Finset (Idx n k))).filter
      (fun ib => ib.1 ∈ pairSupport ib.2.1 ∧ x ib.2 ≠ 0)).toList.map fun ib =>
      (wWeight wt ib.1 / W * (wt ib.2 / wWeight wt ib.1),
        (c * ((W : ℂ) / ((A ∩ pairSupport ib.2.1).card : ℂ)) * (x ib.2 / (wt ib.2 : ℂ)) *
            adjTermCoeff ib.2.1 Q,
          adjTermPauli ib.2.1 Q, A ∪ pairSupport ib.2.1))
end LindbladStructLearn.AAux

namespace LindbladStructLearn.AAux
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
def wRounds {k : ℕ} (x : Idx n k → ℂ) (wt : Idx n k → ℝ) :
    ℕ → ℂ × Pauli n × Finset (Fin n) → FinDist (ℂ × Pauli n × Finset (Fin n))
  | 0, s => [(1, s)]
  | r + 1, s => FinDist.bind (wRounds x wt r s) (wStep x wt)
end LindbladStructLearn.AAux

namespace LindbladStructLearn.AAux
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
def wLaw {k : ℕ} (x : Idx n k → ℂ) (wt : Idx n k → ℝ) (P : Pauli n × Pauli n) (ℓ : ℕ) : FinDist ℂ :=
  FinDist.bind (FinDist.uniform (paulisOn (pairSupport P))) fun R =>
    List.map (fun o => (o.1, o.2.1 * ntr (pauliMatrix o.2.2.1 * pauliMatrix R)))
      (wRounds x wt ℓ (pauliPhase P.2 R * pauliPhase (pauliProd P.2 R) P.1,
        pauliProd (pauliProd P.2 R) P.1, pairSupport P))
end LindbladStructLearn.AAux

namespace LindbladStructLearn.AAux
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
def w3Law {k : ℕ} (x : Idx n k → ℂ) (wt : Idx n k → ℝ) (P : Pauli n × Pauli n) (Γ : ℕ) (t : ℝ) :
    FinDist (ℕ × ℂ) :=
  FinDist.bind
    (List.map (fun ℓ => (if ℓ = 0 then (1 / 2 : ℝ) ^ Γ else (1 / 2 : ℝ) ^ ℓ, ℓ)) (List.range (Γ + 1)))
    fun ℓ => if ℓ = 0 then [(1, (0, 0))]
      else List.map (fun o => (o.1, (ℓ, ((2 : ℂ) ^ ℓ * (t : ℂ) ^ ℓ / (ℓ.factorial : ℂ)) * o.2)))
        (wLaw x wt P ℓ)
end LindbladStructLearn.AAux

namespace LindbladStructLearn.AAux
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
/-- one step with an arbitrary proposal `π A j b` for choosing site `j ∈ A` and term `b ∋ j` -/
def pStep {k : ℕ} (x : Idx n k → ℂ) (π : Finset (Fin n) → Fin n → Idx n k → ℝ)
    (s : ℂ × Pauli n × Finset (Fin n)) : FinDist (ℂ × Pauli n × Finset (Fin n)) :=
  let c := s.1
  let Q := s.2.1
  let A := s.2.2
  by classical exact
  if c = 0 then [(1, (0, Q, A))]
  else
    ((A ×ˢ (Finset.univ : Finset (Idx n k))).filter
      (fun ib => ib.1 ∈ pairSupport ib.2.1 ∧ x ib.2 ≠ 0)).toList.map fun ib =>
      (π A ib.1 ib.2,
        (c * (1 / ((π A ib.1 ib.2 : ℂ) * ((A ∩ pairSupport ib.2.1).card : ℂ))) * x ib.2 *
            adjTermCoeff ib.2.1 Q,
          adjTermPauli ib.2.1 Q, A ∪ pairSupport ib.2.1))
end LindbladStructLearn.AAux

namespace LindbladStructLearn.AAux
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
variable {n : ℕ}
def pRounds {k : ℕ} (x : Idx n k → ℂ) (π : Finset (Fin n) → Fin n → Idx n k → ℝ) :
    ℕ → ℂ × Pauli n × Finset (Fin n) → FinDist (ℂ × Pauli n × Finset (Fin n))
  | 0, s => [(1, s)]
  | r + 1, s => FinDist.bind (pRounds x π r s) (pStep x π)
end LindbladStructLearn.AAux

namespace LindbladStructLearn.Mach.R
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
/-- the per-round sampling tables built by the learner -/
structure Tables (n k : ℕ) where
  N : Fin n → ℕ
  e : Fin n → ℕ → Idx n k
  cell : Fin n → ℕ → Option ℕ
  B : ℕ
  B' : ℕ
  bsel : ℕ → ℕ
  bmax : ℕ
end LindbladStructLearn.Mach.R

namespace LindbladStructLearn.Mach.R
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
/-- number of `v < 2^b` with `v % L = pos` -/
def siteCnt (b L pos : ℕ) : ℕ := ((Finset.range (2 ^ b)).filter (fun v => v % L = pos)).card
end LindbladStructLearn.Mach.R

namespace LindbladStructLearn.Mach.R
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
def piSite (D : Tables n k) (L pos : ℕ) : ℝ := siteCnt (D.bsel L) L pos / 2 ^ (D.bsel L)
end LindbladStructLearn.Mach.R

namespace LindbladStructLearn.Mach.R
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
def cellCnt (D : Tables n k) (j : Fin n) (u : ℕ) : ℕ :=
  ((Finset.range (2 ^ D.B)).filter (fun c => D.cell j c = some u)).card
end LindbladStructLearn.Mach.R

namespace LindbladStructLearn.Mach.R
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
def pTerm (D : Tables n k) (j : Fin n) (u : ℕ) : ℝ :=
  7 / 8 * (cellCnt D j u / 2 ^ D.B) + 1 / 8 * ((if u < D.N j then 1 else 0) / 2 ^ D.B')
end LindbladStructLearn.Mach.R

namespace LindbladStructLearn.Mach.R
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
/-- term choice given the site `j` and the step randomness `(m, c, u')` -/
def pickTerm (D : Tables n k) (j : Fin n) (m c u' : ℕ) : Option ℕ :=
  if m = 7 then (if u' < D.N j then some u' else none) else D.cell j c
end LindbladStructLearn.Mach.R

namespace LindbladStructLearn.Mach.R
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
/-- the new sites contributed by a term, in increasing order -/
def newSites (L : List (Fin n)) (b : Idx n k) : List (Fin n) :=
  ((pairSupport b.1).sort (· ≤ ·)).filter (fun i => i ∉ L)
end LindbladStructLearn.Mach.R

namespace LindbladStructLearn.Mach.R
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
/-- one step of the learner's path sampler -/
def stepR (x : Idx n k → ℂ) (D : Tables n k) (σ : ℂ × Pauli n × List (Fin n))
    (ω : ℕ × ℕ × ℕ × ℕ) : ℂ × Pauli n × List (Fin n) :=
  if hL : σ.2.2.length = 0 then (0, σ.2.1, σ.2.2) else
  let L := σ.2.2
  let pos := (ω.1 % 2 ^ (D.bsel L.length)) % L.length
  let j := L.get ⟨pos, Nat.mod_lt _ (Nat.pos_of_ne_zero hL)⟩
  match pickTerm D j ω.2.1 ω.2.2.1 ω.2.2.2 with
  | none => (0, σ.2.1, L)
  | some u =>
    let b := D.e j u
    let π := piSite D L.length pos * pTerm D j u
    (σ.1 * (1 / ((π : ℂ) * ((L.toFinset ∩ pairSupport b.1).card : ℂ))) * x b *
        adjTermCoeff b.1 σ.2.1,
      adjTermPauli b.1 σ.2.1, L ++ newSites L b)
end LindbladStructLearn.Mach.R

namespace LindbladStructLearn.Mach.R
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
/-- the step randomness space -/
def Om (D : Tables n k) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  Finset.range (2 ^ D.bmax) ×ˢ Finset.range 8 ×ˢ Finset.range (2 ^ D.B) ×ˢ Finset.range (2 ^ D.B')
end LindbladStructLearn.Mach.R

namespace LindbladStructLearn.Mach.R
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
/-- value of a step outcome at site position `pos` and term choice `o` -/
def stepVal (x : Idx n k → ℂ) (D : Tables n k) (c : ℂ) (Q : Pauli n) (L : List (Fin n))
    (pos : ℕ) (o : Option ℕ) : Op (Qubits n) :=
  if h : pos < L.length then
    match o with
    | none => 0
    | some u =>
      let j := L.get ⟨pos, h⟩
      let b := D.e j u
      let π := piSite D L.length pos * pTerm D j u
      (c * (1 / ((π : ℂ) * ((L.toFinset ∩ pairSupport b.1).card : ℂ))) * x b *
        adjTermCoeff b.1 Q) • pauliMatrix (adjTermPauli b.1 Q)
  else 0
end LindbladStructLearn.Mach.R

namespace LindbladStructLearn.Mach.R
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
/-- hypotheses on the sampling tables, for cluster lists of length at most `Lmax` -/
structure TabOK (D : Tables n k) (Lmax : ℕ) : Prop where
  bsel_le : ∀ len, 0 < len → len ≤ Lmax → D.bsel len ≤ D.bmax
  len_le : ∀ len, 0 < len → len ≤ Lmax → len ≤ 2 ^ D.bsel len
  N_le : ∀ j, D.N j ≤ 2 ^ D.B'
  cell_lt : ∀ j c u, D.cell j c = some u → u < D.N j
  inj : ∀ j u u', u < D.N j → u' < D.N j → D.e j u = D.e j u' → u = u'
  mem : ∀ j u, u < D.N j → j ∈ pairSupport (D.e j u).1
  surj : ∀ j (b : Idx n k), j ∈ pairSupport b.1 → ∃ u < D.N j, D.e j u = b
end LindbladStructLearn.Mach.R

namespace LindbladStructLearn.Mach.R
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
def GoodSt (σ : ℂ × Pauli n × List (Fin n)) : Prop :=
  σ.2.2 ≠ [] ∧ σ.2.2.Nodup ∧ support σ.2.1 ⊆ σ.2.2.toFinset
end LindbladStructLearn.Mach.R

namespace LindbladStructLearn.Mach.R
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
/-- iterated step expectation (unnormalized) -/
def iterSum (x : Idx n k → ℂ) (D : Tables n k) : ℕ → ℂ × Pauli n × List (Fin n) → Op (Qubits n)
  | 0, σ => σ.1 • pauliMatrix σ.2.1
  | ℓ + 1, σ => ∑ ω ∈ Om D, iterSum x D ℓ (stepR x D σ ω)
end LindbladStructLearn.Mach.R

namespace LindbladStructLearn.Mach.R
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
def c0 (P : Pauli n × Pauli n) (R : Pauli n) : ℂ := pauliPhase P.2 R * pauliPhase (pauliProd P.2 R) P.1
end LindbladStructLearn.Mach.R

namespace LindbladStructLearn.Mach.R
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
def Q0 (P : Pauli n × Pauli n) (R : Pauli n) : Pauli n := pauliProd (pauliProd P.2 R) P.1
end LindbladStructLearn.Mach.R

namespace LindbladStructLearn.Mach.R
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
/-- generic iterated step sum with a final functional -/
def iterGen {M : Type*} [AddCommMonoid M] (x : Idx n k → ℂ) (D : Tables n k)
    (f : ℂ × Pauli n × List (Fin n) → M) : ℕ → ℂ × Pauli n × List (Fin n) → M
  | 0, σ => f σ
  | ℓ + 1, σ => ∑ ω ∈ Om D, iterGen x D f ℓ (stepR x D σ ω)
end LindbladStructLearn.Mach.R

namespace LindbladStructLearn.Mach.R
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
/-- the path using the first `ℓ` step pools -/
def pathL (x : Idx n k → ℂ) (D : Tables n k) (ℓ : ℕ) (ω : List (ℕ × ℕ × ℕ × ℕ))
    (σ : ℂ × Pauli n × List (Fin n)) : ℂ × Pauli n × List (Fin n) :=
  (ω.take ℓ).foldl (stepR x D) σ
end LindbladStructLearn.Mach.R

namespace LindbladStructLearn.Mach.R
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
/-- level of a sample: number of leading pairs different from `3` -/
def levOf {Γ : ℕ} (β : Fin Γ → Fin 4) : ℕ := ((List.ofFn β).takeWhile (fun a => a ≠ 3)).length
end LindbladStructLearn.Mach.R

namespace LindbladStructLearn.Mach.R
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
def cntLev (Γ ℓ : ℕ) : ℕ := if ℓ < Γ then 3 ^ ℓ * 4 ^ (Γ - ℓ - 1) else if ℓ = Γ then 3 ^ Γ else 0
end LindbladStructLearn.Mach.R

namespace LindbladStructLearn.Mach.R
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
/-- sorted site list of a pair -/
def sitesL (P : Pauli n × Pauli n) : List (Fin n) := (pairSupport P).sort (· ≤ ·)
end LindbladStructLearn.Mach.R

namespace LindbladStructLearn.Mach.R
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
/-- level weight -/
def wl (Γ : ℕ) (t : ℝ) (ℓ : ℕ) : ℂ := (t : ℂ) ^ ℓ / (ℓ.factorial : ℂ) * (4 ^ Γ : ℂ) / (cntLev Γ ℓ : ℂ)
end LindbladStructLearn.Mach.R

namespace LindbladStructLearn.Mach.R
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
/-- the value of one sample for coordinate `P` -/
def sampleVal (x : Idx n k → ℂ) (D : Tables n k) (Γ : ℕ) (t : ℝ) (P : Pauli n × Pauli n)
    (β : Fin Γ → Fin 4) (ρ : Pauli n) (ω : Fin Γ → ℕ × ℕ × ℕ × ℕ) : ℂ :=
  let ℓ := levOf β
  let R := restrict (pairSupport P) ρ
  let σ := pathL x D ℓ (List.ofFn ω) (c0 P R, Q0 P R, sitesL P)
  if ℓ = 0 then 0 else wl Γ t ℓ * (σ.1 * ntr (pauliMatrix σ.2.1 * pauliMatrix R))
end LindbladStructLearn.Mach.R

namespace LindbladStructLearn.Dis53
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
  LindbladStructLearn.AAux
variable {n : ℕ}
/-- sign of conjugating the letter `r` by `X` -/
def eps (r : Fin 4) : ℂ := if r = 0 ∨ r = 1 then 1 else -1
end LindbladStructLearn.Dis53

namespace LindbladStructLearn.Dis53
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
  LindbladStructLearn.AAux
variable {n : ℕ}
/-- `X` on a set of sites -/
def pXs (S : Finset (Fin n)) : Pauli n := fun i => if i ∈ S then 1 else 0
end LindbladStructLearn.Dis53

namespace LindbladStructLearn.Dis53
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
  LindbladStructLearn.AAux
variable {n : ℕ}
open Classical in
/-- dephasing on every site, coefficient `1` -/
def xd (k : ℕ) : Idx n k → ℂ := fun b => if ∃ s : Fin n, b.1 = (pXs {s}, pXs {s}) then 1 else 0
end LindbladStructLearn.Dis53

namespace LindbladStructLearn.Dis53
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.FourierAux
  LindbladStructLearn.AAux
variable {n : ℕ}
/-- the single-site Fourier coefficient of dephasing at `(X,X)` -/
def beta (t : ℝ) : ℂ := (1 - Complex.exp (-2 * t)) / 2
end LindbladStructLearn.Dis53

namespace LindbladStructLearn.Mach.R
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
/-- the term-table part of the hypotheses -/
structure TermOK (D : Tables n k) : Prop where
  N_le : ∀ j, D.N j ≤ 2 ^ D.B'
  cell_lt : ∀ j c u, D.cell j c = some u → u < D.N j
  inj : ∀ j u u', u < D.N j → u' < D.N j → D.e j u = D.e j u' → u = u'
  mem : ∀ j u, u < D.N j → j ∈ pairSupport (D.e j u).1
  surj : ∀ j (b : Idx n k), j ∈ pairSupport b.1 → ∃ u < D.N j, D.e j u = b
end LindbladStructLearn.Mach.R

namespace LindbladStructLearn.Mach.R
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
variable {n k : ℕ}
/-- tables with generous site-choice bits -/
def bigSite (D : Tables n k) (M : ℕ) : Tables n k :=
  { D with bsel := fun len => len + 3, bmax := M + 3 }
end LindbladStructLearn.Mach.R

namespace LindbladStructLearn.Mach.U
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites)
/-- the per-round sampling tables built by the learner (design v2) -/
structure Tables (n k : ℕ) where
  N : Fin n → ℕ
  e : Fin n → ℕ → Idx n k
  cell : Fin n → ℕ → Option ℕ
  Bp : Fin n → ℕ
  bs : ℕ → ℕ
  BG : ℕ
  BG' : ℕ
end LindbladStructLearn.Mach.U

namespace LindbladStructLearn.Mach.U
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites)
variable {n k : ℕ}
def piSite (D : Tables n k) (s L pos : ℕ) : ℝ := siteCnt (D.bs s) L pos / 2 ^ (D.bs s)
end LindbladStructLearn.Mach.U

namespace LindbladStructLearn.Mach.U
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites)
variable {n k : ℕ}
def cellCnt (D : Tables n k) (j : Fin n) (u : ℕ) : ℕ :=
  ((Finset.range (2 ^ (D.Bp j + 3))).filter (fun c => D.cell j c = some u)).card
end LindbladStructLearn.Mach.U

namespace LindbladStructLearn.Mach.U
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites)
variable {n k : ℕ}
def pTerm (D : Tables n k) (j : Fin n) (u : ℕ) : ℝ :=
  7 / 8 * (cellCnt D j u / 2 ^ (D.Bp j + 3)) + 1 / 8 * ((if u < D.N j then 1 else 0) / 2 ^ D.Bp j)
end LindbladStructLearn.Mach.U

namespace LindbladStructLearn.Mach.U
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites)
variable {n k : ℕ}
/-- term choice given the site `j` and the step randomness `(m, c, u')` -/
def pickTerm (D : Tables n k) (j : Fin n) (m c u' : ℕ) : Option ℕ :=
  if m = 7 then (if u' % 2 ^ D.Bp j < D.N j then some (u' % 2 ^ D.Bp j) else none)
  else D.cell j (c % 2 ^ (D.Bp j + 3))
end LindbladStructLearn.Mach.U

namespace LindbladStructLearn.Mach.U
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites)
variable {n k : ℕ}
/-- one step (number `s`) of the learner's path sampler -/
def stepR (x : Idx n k → ℂ) (D : Tables n k) (s : ℕ) (σ : ℂ × Pauli n × List (Fin n))
    (ω : ℕ × ℕ × ℕ × ℕ) : ℂ × Pauli n × List (Fin n) :=
  if hL : σ.2.2.length = 0 then (0, σ.2.1, σ.2.2) else
  let L := σ.2.2
  let pos := ω.1 % L.length
  let j := L.get ⟨pos, Nat.mod_lt _ (Nat.pos_of_ne_zero hL)⟩
  match pickTerm D j ω.2.1 ω.2.2.1 ω.2.2.2 with
  | none => (0, σ.2.1, L)
  | some u =>
    let b := D.e j u
    let π := piSite D s L.length pos * pTerm D j u
    (σ.1 * (1 / ((π : ℂ) * ((L.toFinset ∩ pairSupport b.1).card : ℂ))) * x b *
        adjTermCoeff b.1 σ.2.1,
      adjTermPauli b.1 σ.2.1, L ++ newSites L b)
end LindbladStructLearn.Mach.U

namespace LindbladStructLearn.Mach.U
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites)
variable {n k : ℕ}
/-- the step randomness space of step `s` -/
def Om (D : Tables n k) (s : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  Finset.range (2 ^ D.bs s) ×ˢ Finset.range 8 ×ˢ Finset.range (2 ^ D.BG) ×ˢ Finset.range (2 ^ D.BG')
end LindbladStructLearn.Mach.U

namespace LindbladStructLearn.Mach.U
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites)
variable {n k : ℕ}
/-- the old-format table for a fixed site, used to reuse `R.sum_pick` -/
def oldT (D : Tables n k) (j : Fin n) : R.Tables n k :=
  { N := D.N, e := D.e, cell := D.cell, B := D.Bp j + 3, B' := D.Bp j, bsel := fun _ => 0, bmax := 0 }
end LindbladStructLearn.Mach.U

namespace LindbladStructLearn.Mach.U
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites)
variable {n k : ℕ}
/-- value of a step outcome at site position `pos` and term choice `o` -/
def stepVal (x : Idx n k → ℂ) (D : Tables n k) (s : ℕ) (c : ℂ) (Q : Pauli n) (L : List (Fin n))
    (pos : ℕ) (o : Option ℕ) : Op (Qubits n) :=
  if h : pos < L.length then
    match o with
    | none => 0
    | some u =>
      let j := L.get ⟨pos, h⟩
      let b := D.e j u
      let π := piSite D s L.length pos * pTerm D j u
      (c * (1 / ((π : ℂ) * ((L.toFinset ∩ pairSupport b.1).card : ℂ))) * x b *
        adjTermCoeff b.1 Q) • pauliMatrix (adjTermPauli b.1 Q)
  else 0
end LindbladStructLearn.Mach.U

namespace LindbladStructLearn.Mach.U
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt c0 Q0 sitesL)
variable {n k : ℕ}
/-- hypotheses on the sampling tables (design v2) -/
structure TabOK (D : Tables n k) : Prop where
  len_le : ∀ s len, 0 < len → len ≤ k + k * s → 8 * len ≤ 2 ^ D.bs s
  N_le : ∀ j, D.N j ≤ 2 ^ D.Bp j
  BG_le : ∀ j, D.Bp j + 3 ≤ D.BG
  BG'_le : ∀ j, D.Bp j ≤ D.BG'
  cell_lt : ∀ j c u, D.cell j c = some u → u < D.N j
  inj : ∀ j u u', u < D.N j → u' < D.N j → D.e j u = D.e j u' → u = u'
  mem : ∀ j u, u < D.N j → j ∈ pairSupport (D.e j u).1
  surj : ∀ j (b : Idx n k), j ∈ pairSupport b.1 → ∃ u < D.N j, D.e j u = b
end LindbladStructLearn.Mach.U

namespace LindbladStructLearn.Mach.U
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt c0 Q0 sitesL)
variable {n k : ℕ}
/-- the path from step `s`, `ℓ` steps -/
def pathC (x : Idx n k → ℂ) (D : Tables n k) :
    ℕ → (ℓ : ℕ) → (Fin ℓ → ℕ × ℕ × ℕ × ℕ) → ℂ × Pauli n × List (Fin n) → ℂ × Pauli n × List (Fin n)
  | _, 0, _, σ => σ
  | s, ℓ + 1, ω, σ => pathC x D (s + 1) ℓ (Fin.tail ω) (stepR x D s σ (ω 0))
end LindbladStructLearn.Mach.U

namespace LindbladStructLearn.Mach.U
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt c0 Q0 sitesL)
variable {n k : ℕ}
/-- the randomness of `ℓ` steps from step `s` -/
def OmP (D : Tables n k) (s ℓ : ℕ) : Finset (Fin ℓ → ℕ × ℕ × ℕ × ℕ) :=
  Fintype.piFinset (fun i : Fin ℓ => Om D (s + i))
end LindbladStructLearn.Mach.U

namespace LindbladStructLearn.Mach.U
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt c0 Q0 sitesL)
variable {n k : ℕ}
def cardP (D : Tables n k) (s ℓ : ℕ) : ℕ := ∏ i ∈ Finset.range ℓ, (Om D (s + i)).card
end LindbladStructLearn.Mach.U

namespace LindbladStructLearn.Mach.U
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt c0 Q0 sitesL)
variable {n k : ℕ}
/-- the start state of a path for coordinate `P` and random letters `ρ` -/
def st0 (P : Pauli n × Pauli n) (ρ : Pauli n) : ℂ × Pauli n × List (Fin n) :=
  (c0 P (restrict (pairSupport P) ρ), Q0 P (restrict (pairSupport P) ρ), sitesL P)
end LindbladStructLearn.Mach.U

namespace LindbladStructLearn.Mach.U
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.AAux
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt c0 Q0 sitesL)
variable {n k : ℕ}
/-- the value of one level-`ℓ` sample for coordinate `P` -/
def lval (x : Idx n k → ℂ) (D : Tables n k) (t : ℝ) (P : Pauli n × Pauli n) (ℓ : ℕ) (ρ : Pauli n)
    (ω : Fin ℓ → ℕ × ℕ × ℕ × ℕ) : ℂ :=
  ((t : ℂ) ^ ℓ / (ℓ.factorial : ℂ)) *
    ((pathC x D 0 ℓ ω (st0 P ρ)).1 *
      ntr (pauliMatrix (pathC x D 0 ℓ ω (st0 P ρ)).2.1 * pauliMatrix (restrict (pairSupport P) ρ)))
end LindbladStructLearn.Mach.U

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (phexp)
def cellEnc : Option ℕ → ℤ
  | none => -1
  | some u => u
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (phexp)
/-- the read-only region during the RE steps -/
def ROr (A72 A133 : ℤ) (n cap : ℕ) (z : ℤ) : Prop := z < A72 ∨ (A72 + 2 * n ≤ z ∧ z < A133) ∨ A133 + cap ≤ z
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (phexp)
/-- the record at address `a` encodes the Pauli pair `b` with value `v` -/
def RecEnc {n : ℕ} (k : ℕ) (im : ℤ → ℤ) (rm : ℤ → ℝ) (a : ℤ) (b : Pauli n × Pauli n) (v : ℂ) : Prop :=
  ∃ site : ℕ → Fin n, (∀ r r', r < r' → r' < (pairSupport b).card → site r < site r') ∧
    (Finset.range (pairSupport b).card).image site = pairSupport b ∧
    im a = (pairSupport b).card ∧
    (∀ r < (pairSupport b).card, im (a + 1 + r) = ((site r : ℕ) : ℤ) ∧
      im (a + 1 + r + k) = ((b.1 (site r) : ℕ) : ℤ) ∧ im (a + 1 + r + k + k) = ((b.2 (site r) : ℕ) : ℤ)) ∧
    (rm (a + 3 * k + 1) : ℂ) + rm (a + 3 * k + 2) * Complex.I = v
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (phexp)
/-- the per-site sampling tables in memory -/
structure TabsAt {n k : ℕ} (D : U.Tables n k) (x : Idx n k → ℂ) (M0 : ℤ → ℤ) (rm : ℤ → ℝ)
    (NC LB BPJ CB : ℤ) (RO : ℤ → Prop) : Prop where
  N : ∀ j : Fin n, M0 (NC + (j : ℕ)) = D.N j ∧ RO (NC + (j : ℕ))
  Bp : ∀ j : Fin n, M0 (BPJ + (j : ℕ)) = D.Bp j ∧ RO (BPJ + (j : ℕ))
  cb : ∀ j : Fin n, RO (CB + (j : ℕ))
  cell : ∀ j : Fin n, ∀ c : ℕ, c < 2 ^ (D.Bp j + 3) →
    M0 (M0 (CB + (j : ℕ)) + c) = cellEnc (D.cell j c) ∧ RO (M0 (CB + (j : ℕ)) + c)
  lb : ∀ j : Fin n, RO (LB + (j : ℕ))
  pt : ∀ j : Fin n, ∀ u : ℕ, u < D.N j → rm (M0 (LB + (j : ℕ)) + u) = U.pTerm D j u ∧ RO (M0 (LB + (j : ℕ)) + u)
  recs : ∀ j : Fin n, ∀ u : ℕ, u < D.N j → RecEnc k M0 rm (M0 (M0 (LB + (j : ℕ)) + u)) (D.e j u).1 (x (D.e j u)) ∧
    ∀ i : ℕ, i ≤ 3 * k + 2 → RO (M0 (M0 (LB + (j : ℕ)) + u) + i)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (phexp)
/-- the machine encoding of a path state `(c, Q, L)` -/
structure Enc {n : ℕ} (A72 A133 : ℤ) (σ : ℂ × Pauli n × List (Fin n)) (y : MState) : Prop where
  c : (y.core.regs 83 : ℂ) + y.core.regs 84 * Complex.I = σ.1
  qa : ∀ i : Fin n, y.intMem (A72 + (i : ℕ)) = ((σ.2.1 i : ℕ) : ℤ)
  inl : ∀ i : Fin n, y.intMem (A72 + n + (i : ℕ)) = if i ∈ σ.2.2 then 1 else 0
  len : y.core.ptrs 167 = σ.2.2.length
  ll : ∀ j (h : j < σ.2.2.length), y.intMem (A133 + j) = ((σ.2.2.get ⟨j, h⟩ : ℕ) : ℤ)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (phexp)
/-- the persistent pointers used by the RE steps -/
structure SCtx (n k : ℕ) (NC LB BPJ CB A72 A133 : ℤ) (BG BG' : ℕ) (y : MState) : Prop where
  tab : TabE k y
  p52 : y.core.ptrs 52 = NC
  p53 : y.core.ptrs 53 = LB
  p70 : y.core.ptrs 70 = BPJ
  p71 : y.core.ptrs 71 = CB
  p72 : y.core.ptrs 72 = A72
  p73 : y.core.ptrs 73 = A72 + n
  p133 : y.core.ptrs 133 = A133
  p79 : y.core.ptrs 79 = BG
  p78 : y.core.ptrs 78 = BG'
  p43 : y.core.ptrs 43 = 3
  p201 : y.core.ptrs 201 = 7
  p205 : y.core.ptrs 205 = -1
  p18 : y.core.ptrs 18 = 3 * k + 3
  p224 : y.core.ptrs 224 = 8
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (phexp)
/-- the step randomness decoded from the bits -/
def omDec (bits : ℤ → ℤ) (bp : ℤ) (b BG BG' : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  ((pref bits bp b).toNat, (pref bits (bp + b) 3).toNat, (pref bits (bp + b + 3) BG).toNat,
    (pref bits (bp + b + 3 + BG) BG').toNat)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (phexp)
variable {n k : ℕ}
/-- post-state of one step (before the pointer advance `advS`) -/
def StepPost (y : MState) (M0 : ℤ → ℤ) (RO : ℤ → Prop) (A72 A133 : ℤ) (σ' : ℂ × Pauli n × List (Fin n))
    (Z : MState) : Prop :=
  Enc A72 A133 σ' Z ∧ (∀ z, RO z → Z.intMem z = M0 z) ∧ Z.core.mem = y.core.mem ∧
  Z.output = y.output ∧ Z.durations = y.durations ∧
  (∀ p, p < 167 ∨ (167 < p ∧ p < 174) ∨ p = 185 ∨ p = 201 ∨ p = 205 ∨ 223 < p → Z.core.ptrs p = y.core.ptrs p) ∧
  (∀ q, q < 30 ∨ (33 < q ∧ q < 83) ∨ 99 < q → Z.core.regs q = y.core.regs q)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (phexp)
variable {n k : ℕ}
/-- the state after one full step -/
def StepOut (y : MState) (M0 : ℤ → ℤ) (RO : ℤ → Prop) (A72 A133 : ℤ) (σ' : ℂ × Pauli n × List (Fin n))
    (w' : ℤ) (t : MState) : Prop :=
  Enc A72 A133 σ' t ∧ (∀ z, RO z → t.intMem z = M0 z) ∧ t.core.mem = y.core.mem ∧
  t.output = y.output ∧ t.durations = y.durations ∧
  (∀ p, p < 166 ∨ (167 < p ∧ p < 174) ∨ p = 201 ∨ p = 205 ∨ p = 224 ∨ 225 < p → t.core.ptrs p = y.core.ptrs p) ∧
  t.core.ptrs 166 = w' ∧ t.core.ptrs 185 = y.core.ptrs 185 + 2 ∧ t.core.ptrs 225 = y.core.ptrs 225 + 1 ∧
  (∀ q, q < 30 ∨ (33 < q ∧ q < 83) ∨ 99 < q → t.core.regs q = y.core.regs q)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (phexp)
variable {n k : ℕ}
def stepCostB (k b : ℕ) : ℕ := 140 + 9 * 2 ^ b + 132 * k
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (Tab)
variable {n k : ℕ}
/-- forward form of the path: `m` steps starting at step index `s0` -/
def pathF (x : Idx n k → ℂ) (D : U.Tables n k) (s0 : ℕ) (ω : ℕ → ℕ × ℕ × ℕ × ℕ) :
    ℕ → ℂ × Pauli n × List (Fin n) → ℂ × Pauli n × List (Fin n)
  | 0, σ => σ
  | m + 1, σ => U.stepR x D (s0 + m) (pathF x D s0 ω m σ) (ω m)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (Tab)
variable {n k : ℕ}
def extOm {ℓ : ℕ} (ω : Fin ℓ → ℕ × ℕ × ℕ × ℕ) (i : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  if h : i < ℓ then ω ⟨i, h⟩ else (0, 0, 0, 0)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (Tab)
variable {n k : ℕ}
/-- invariant of the step loop after `s` steps -/
def StepInv (k : ℕ) (y0 : MState) (M0 : ℤ → ℤ) (A72 A133 : ℤ) (cap : ℕ) (σs : ℕ → ℂ × Pauli n × List (Fin n))
    (w0 st0 : ℤ) (BG BG' : ℕ) (s : ℕ) (t : MState) : Prop :=
  Enc A72 A133 (σs s) t ∧ (∀ z, ROr A72 A133 n cap z → t.intMem z = M0 z) ∧ t.core.mem = y0.core.mem ∧
  t.output = y0.output ∧ t.durations = y0.durations ∧
  (∀ p, p < 166 ∨ (167 < p ∧ p < 174) ∨ p = 201 ∨ p = 205 ∨ p = 224 ∨ 225 < p → t.core.ptrs p = y0.core.ptrs p) ∧
  t.core.ptrs 166 = w0 + memOff k BG BG' s ∧ t.core.ptrs 185 = st0 + 2 * s ∧ t.core.ptrs 225 = s ∧
  (∀ q, q < 30 ∨ (33 < q ∧ q < 83) ∨ 99 < q → t.core.regs q = y0.core.regs q)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
open LindbladStructLearn.Mach.A1 (Tab)
variable {n k : ℕ}
def stepsCost (k ℓ : ℕ) : ℕ := ∑ s ∈ Finset.range ℓ, (stepCostB k (bsv k s) + 2) + 1
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
/-- the `Q = R` comparison value at list position `p226` -/
def chkR (s : MState) : ℤ :=
  if s.core.ptrs 169 ≤ s.core.ptrs 226 then 0 else s.intMem (s.core.ptrs 165 + s.intMem (s.core.ptrs 133 + s.core.ptrs 226))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
def chkQ (s : MState) : ℤ := s.intMem (s.core.ptrs 72 + s.intMem (s.core.ptrs 133 + s.core.ptrs 226))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
def chkQ' (y : MState) (p : ℕ) : ℤ := y.intMem (y.core.ptrs 72 + y.intMem (y.core.ptrs 133 + p))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
def chkR' (y : MState) (p : ℕ) : ℤ :=
  if y.core.ptrs 169 ≤ p then 0 else y.intMem (y.core.ptrs 165 + y.intMem (y.core.ptrs 133 + p))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt)
def chkScr : Set ℕ := {174, 226, 227, 228, 229, 230}
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL c0 Q0)
open LindbladStructLearn.Mach.A1 (phexp)
variable {n k : ℕ}
/-- the site part of a record encoding -/
def RecSites (k : ℕ) (im : ℤ → ℤ) (a : ℤ) (P : Pauli n × Pauli n) (site : ℕ → Fin n) : Prop :=
  (∀ r r', r < r' → r' < (pairSupport P).card → site r < site r') ∧
    (Finset.range (pairSupport P).card).image site = pairSupport P ∧
    im a = (pairSupport P).card ∧
    (∀ r < (pairSupport P).card, im (a + 1 + r) = ((site r : ℕ) : ℤ) ∧
      im (a + 1 + r + k) = ((P.1 (site r) : ℕ) : ℤ) ∧ im (a + 1 + r + k + k) = ((P.2 (site r) : ℕ) : ℤ))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL c0 Q0)
open LindbladStructLearn.Mach.A1 (phexp)
variable {n k : ℕ}
def blkTail : Stmt2 := sq [ps 230 1, ps 226 0, .loop 167 226 chkBody, p2r 34 230, rmu 35 82 34, rmu 36 35 83,
  rad 80 80 36, rmu 36 35 84, rad 81 81 36, ps 226 0, .loop 167 226 clrBody, pcp 163 166]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL c0 Q0)
open LindbladStructLearn.Mach.A1 (phexp)
variable {n k : ℕ}
/-- the state after the block head (before the step loop) -/
def HeadOut (y : MState) (M0 : ℤ → ℤ) (A72 A133 : ℤ) (cap : ℕ) (P : Pauli n × Pauli n) (ρ : Pauli n)
    (blk st0' : ℤ) (ℓ : ℕ) (f : ℝ) (y1 : MState) : Prop :=
  Enc A72 A133 (U.st0 P ρ) y1 ∧ (∀ z, ROr A72 A133 n cap z → y1.intMem z = M0 z) ∧ y1.core.mem = y.core.mem ∧
  y1.output = y.output ∧ y1.durations = y.durations ∧
  (∀ p, p < 164 ∨ p = 169 ∨ p = 170 ∨ p = 171 ∨ (182 < p ∧ p < 185) ∨ (185 < p ∧ p < 225) ∨ 225 < p →
    y1.core.ptrs p = y.core.ptrs p) ∧
  y1.core.ptrs 164 = ℓ ∧ y1.core.ptrs 165 = blk + 1 ∧ y1.core.ptrs 166 = blk + 1 + n ∧ y1.core.ptrs 185 = st0' ∧
  y1.core.ptrs 225 = 0 ∧ y1.core.regs 82 = f ∧ (∀ q, q ≠ 82 → q ≠ 83 → q ≠ 84 → y1.core.regs q = y.core.regs q)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL c0 Q0)
open LindbladStructLearn.Mach.A1 (phexp)
variable {n k : ℕ}
/-- the state after the block tail -/
def TailOut (n : ℕ) (y2 : MState) (A72 : ℤ) (flag : Prop) [Decidable flag] (t : MState) : Prop :=
  ((t.core.regs 80 : ℂ) + t.core.regs 81 * Complex.I) = ((y2.core.regs 80 : ℂ) + y2.core.regs 81 * Complex.I) +
    ((y2.core.regs 82 : ℂ) * (if flag then 1 else 0)) * ((y2.core.regs 83 : ℂ) + y2.core.regs 84 * Complex.I) ∧
  (∀ i : Fin n, t.intMem (A72 + (i : ℕ)) = 0 ∧ t.intMem (A72 + n + (i : ℕ)) = 0) ∧
  (∀ z, (z < A72 ∨ A72 + 2 * n ≤ z) → t.intMem z = y2.intMem z) ∧
  t.core.mem = y2.core.mem ∧ t.output = y2.output ∧ t.durations = y2.durations ∧
  (∀ p, p ≠ 163 → p ≠ 174 → p < 226 ∨ 230 < p → t.core.ptrs p = y2.core.ptrs p) ∧
  t.core.ptrs 163 = y2.core.ptrs 166 ∧
  (∀ q, q ≠ 34 → q ≠ 35 → q ≠ 36 → q ≠ 80 → q ≠ 81 → t.core.regs q = y2.core.regs q)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL c0 Q0)
variable {n k : ℕ}
/-- the decoded step randomness of a block starting at bit offset `bp0` -/
def omBlk (k BG BG' : ℕ) (bits : ℤ → ℤ) (bp0 : ℤ) (m : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  omDec bits (bp0 + bitOff k BG BG' m) (bsv k m) BG BG'
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL c0 Q0)
variable {n k : ℕ}
/-- the state after one block -/
def BlockOut (n : ℕ) (y : MState) (M0 : ℤ → ℤ) (A72 A133 : ℤ) (cap : ℕ) (v : ℂ) (blk' : ℤ) (t : MState) : Prop :=
  ((t.core.regs 80 : ℂ) + t.core.regs 81 * Complex.I) = ((y.core.regs 80 : ℂ) + y.core.regs 81 * Complex.I) + v ∧
  (∀ i : Fin n, t.intMem (A72 + (i : ℕ)) = 0 ∧ t.intMem (A72 + n + (i : ℕ)) = 0) ∧
  (∀ z, ROr A72 A133 n cap z → t.intMem z = M0 z) ∧
  t.core.mem = y.core.mem ∧ t.output = y.output ∧ t.durations = y.durations ∧
  (∀ p, p < 163 ∨ p = 169 ∨ p = 170 ∨ p = 171 ∨ p = 201 ∨ p = 205 ∨ p = 224 ∨ 230 < p →
    t.core.ptrs p = y.core.ptrs p) ∧
  t.core.ptrs 163 = blk' ∧
  (∀ q, q < 30 ∨ (36 < q ∧ q < 80) ∨ 99 < q → t.core.regs q = y.core.regs q)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL c0 Q0)
variable {n k : ℕ}
def blkCost (k ℓ : ℕ) : ℕ := 10 + (k * 72 + 1) + 9 + 2 + (stepsCost k ℓ +
  (2 + ((k + k * ℓ) * (16 + 2) + 1) + 7 + ((k + k * ℓ) * (7 + 2) + 1) + 1))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL c0 Q0)
variable {n k : ℕ}
/-- what one block needs in memory -/
structure BlkOK (n k : ℕ) (M0 : ℤ → ℤ) (rm : ℤ → ℝ) (cap : ℕ) (A72 A133 : ℤ) (BG BG' : ℕ) (st0' : ℤ)
    (bits : ℤ → ℤ) (a : ℤ) (ℓ : ℕ) (f : ℝ) (ρ : Pauli n) (bp0 : ℤ) : Prop where
  hℓ : M0 a = ℓ
  hf : rm a = f
  hρ : ∀ j : Fin n, M0 (a + 1 + (j : ℕ)) = ((ρ j : ℕ) : ℤ)
  hbRO : ∀ i : ℕ, i < bsz n k BG BG' ℓ → ROr A72 A133 n cap (a + i)
  hsteps : ∀ s < ℓ, StepAt M0 bits BG BG' (a + 1 + n + memOff k BG BG' s) (bp0 + bitOff k BG BG' s) (bsv k s)
  hST : ∀ s < ℓ, M0 (st0' + 2 * s) = bsv k s ∧ ROr A72 A133 n cap (st0' + 2 * s)
  hcap : k + k * ℓ ≤ cap
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL c0 Q0)
variable {n k : ℕ}
/-- the value contributed by one block -/
def blkVal (x : Idx n k → ℂ) (D : U.Tables n k) (BG BG' : ℕ) (bits : ℤ → ℤ) (P : Pauli n × Pauli n)
    (ℓ : ℕ) (f : ℝ) (ρ : Pauli n) (bp0 : ℤ) : ℂ :=
  let σℓ := pathF x D 0 (omBlk k BG BG' bits bp0) ℓ (U.st0 P ρ)
  (f : ℂ) * (σℓ.1 * ntr (pauliMatrix σℓ.2.1 * pauliMatrix (restrict (pairSupport P) ρ)))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL c0 Q0)
variable {n k : ℕ}
def recBody : Stmt2 := sq [rcn 80 0, rcn 81 0, ild 169 160, pcp 163 159, .loop 121 163 blockE,
    rst 160 80, pad 174 160 43, rst 174 81]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL c0 Q0)
variable {n k : ℕ}
/-- the state after one record -/
def RecOut (n k : ℕ) (y : MState) (M0 : ℤ → ℤ) (A72 A133 : ℤ) (cap : ℕ) (fl : ℤ) (rec : ℤ) (V : ℂ)
    (t : MState) : Prop :=
  (∀ z, ROr A72 A133 n cap z → t.intMem z = M0 z) ∧
  (∀ i : Fin n, t.intMem (A72 + (i : ℕ)) = 0 ∧ t.intMem (A72 + n + (i : ℕ)) = 0) ∧
  t.output = y.output ∧ t.durations = y.durations ∧
  t.core.mem = (if 0 < fl then Function.update (Function.update y.core.mem rec V.re) (rec + 3) V.im
    else y.core.mem) ∧
  (∀ p, p < 160 ∨ p = 170 ∨ p = 171 ∨ p = 201 ∨ p = 205 ∨ p = 224 ∨ 231 < p → t.core.ptrs p = y.core.ptrs p) ∧
  t.core.ptrs 160 = y.core.ptrs 160 + (3 * k + 3) ∧ t.core.ptrs 161 = y.core.ptrs 161 + 1 ∧
  t.core.ptrs 162 = y.core.ptrs 162 + 1 ∧
  (∀ q, q < 30 ∨ (36 < q ∧ q < 80) ∨ 99 < q → t.core.regs q = y.core.regs q)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL c0 Q0)
variable {n k : ℕ}
def recCost (k T : ℕ) (ℓs : ℕ → ℕ) : ℕ := 1 + (4 + (∑ g ∈ Finset.range T, (blkCost k (ℓs g) + 2) + 1) + 3 + 2) + 3
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL c0 Q0)
variable {n k : ℕ}
/-- real memory after the first `j` records -/
def memUpd (rm0 : ℤ → ℝ) (fl : ℕ → ℤ) (recA : ℕ → ℤ) (V : ℕ → ℂ) : ℕ → ℤ → ℝ
  | 0 => rm0
  | j + 1 => if 0 < fl j then Function.update (Function.update (memUpd rm0 fl recA V j) (recA j) (V j).re)
      (recA j + 3) (V j).im else memUpd rm0 fl recA V j
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL c0 Q0)
open LindbladStructLearn.Mach.A1 (Tab)
variable {n k : ℕ}
/-- persistent pointers before `RE` (RE sets 170, 171, 201, 205, 224 itself) -/
structure SCtx0 (n k : ℕ) (NC LB BPJ CB A72 A133 : ℤ) (BG BG' : ℕ) (y : MState) : Prop where
  tab : Tab y.intMem
  p46 : y.core.ptrs 46 = k
  p47 : y.core.ptrs 47 = 4
  p11 : y.core.ptrs 11 = 1
  p10 : y.core.ptrs 10 = 0
  p45 : y.core.ptrs 45 = 2
  p52 : y.core.ptrs 52 = NC
  p53 : y.core.ptrs 53 = LB
  p70 : y.core.ptrs 70 = BPJ
  p71 : y.core.ptrs 71 = CB
  p72 : y.core.ptrs 72 = A72
  p73 : y.core.ptrs 73 = A72 + n
  p133 : y.core.ptrs 133 = A133
  p79 : y.core.ptrs 79 = BG
  p78 : y.core.ptrs 78 = BG'
  p43 : y.core.ptrs 43 = 3
  p18 : y.core.ptrs 18 = 3 * k + 3
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.R (siteCnt newSites GoodSt sitesL c0 Q0)
open LindbladStructLearn.Mach.A1 (Tab)
variable {n k : ℕ}
def RECost (k T K : ℕ) (ℓs : ℕ → ℕ) : ℕ := 10 + (K * (recCost k T ℓs + 2) + 1)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- real memory after RF on the first `j` records -/
def rfUpd (m0 : ℤ → ℝ) (recA : ℕ → ℤ) (k : ℕ) (tt : ℝ) : ℕ → ℤ → ℝ
  | 0 => m0
  | j + 1 => Function.update (Function.update (rfUpd m0 recA k tt j) (recA j + 3 * k + 1)
      ((m0 (recA j) - m0 (recA j + 1)) / tt)) (recA j + 3 * k + 2) ((m0 (recA j + 3) - m0 (recA j + 2)) / tt)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- `P` agrees with the Algorithm 1 learner `prog k` on its sampling, record and estimation code -/
def Agrees (P : Program) (k : ℕ) : Prop := ∀ i, 71 ≤ i → i < 297 → P[i]? = (prog k)[i]?
end LindbladStructLearn.Mach.A1

namespace LindbladStructLearn.Mach.A1
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- weight of a round when experiments run for time `τ` -/
def wtt {n : ℕ} (evo : ℝ → Super (Qubits n) (Qubits n)) (τ : ℝ) (g : Fin n → C5) (w : Qubits n) : ℝ≥0∞ :=
  (1 / 32) ^ n * ENNReal.ofReal (bornAmp (evo τ) (fun j => letA (g j)) (fun j => bitV (g j))
    (fun j => letB (g j)) w).re
end LindbladStructLearn.Mach.A1

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- COPY: for every record `rec`: `mem[rec+1] := mem[rec+3k+1]`, `mem[rec+2] := mem[rec+3k+2]`; int cell `1 := p250` -/
def copyBody : Stmt2 := sq [pad 174 160 18, pde 174, pde 174, rld 30 174, pin 174, rld 31 174, pcp 174 160, pin 174,
  rst 174 30, pin 174, rst 174 31, pad 160 160 18, pin 162]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def COPY : Stmt2 := sq [pcp 160 12, pin 160, ps 162 0, .loop 14 162 copyBody, ps 251 1, ist 251 250]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- the raw coin loop at address `a`: `G = p113` fair bits stored from `p132`, counter `p130`; exits to `a + 6` -/
def coinCode (a : ℕ) : List Instr :=
  [.core (.pjle 113 130 (a + 6)), .coin 138, .integerStore 132 138, .core (.pinc 132), .core (.pinc 130),
    .core (.pjle 0 0 a)]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- recompute the list base `p133 := p76 + 3 p101 + 2` (RD3 does not record `p133`) -/
def fix133 : Stmt2 := sq [pad 133 76 101, pad 133 133 101, pad 133 133 101, pin 133, pin 133]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- the deterministic part after the coins -/
def RPostX : Stmt2 := sq [RD3, fix133, RE, RF]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def aH : ℕ := 297 + COPY.len
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def aR : ℕ := aH + 1
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def aCoin (k : ℕ) : ℕ := aR + (RPre k).len
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def aPost (k : ℕ) : ℕ := aCoin k + 6
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def aJ (k : ℕ) : ℕ := aPost k + RPostX.len
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def aPRE (k : ℕ) : ℕ := aJ k + 1
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- the round code (from `aR`) -/
def roundCode (k : ℕ) : List Instr :=
  (RPre k).comp aR ++ coinCode (aCoin k) ++ RPostX.comp (aPost k) ++ [.core (.pjle 0 0 aH)]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.B
/-- one iteration of the coin loop with bit `c` (pc-free) -/
def coinStep (t : MState) (c : ℤ) : MState :=
  tick (ains (.core (.pinc 130)) (ains (.core (.pinc 132)) (ains (.integerStore 132 138) (cset (tick t) 138 c))))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladStructLearn.Mach.B
def coinRun : (r : ℕ) → MState → (Fin r → Fin 2) → MState
  | 0, t, _ => t
  | r + 1, t, b => coinRun r (coinStep t ((b 0 : ℕ) : ℤ)) (Fin.tail b)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
open LindbladStructLearn.Mach.A1 (recCell)
variable {n k : ℕ}
/-- the records written by Phase I -/
def RecMem (n k : ℕ) (im : ℤ → ℤ) (p : ℤ) : Prop :=
  ∀ j < Kc k n, ∀ i ≤ 3 * k, im (recA k p j + i) = recCell k n j i
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
open LindbladStructLearn.Mach.A1 (recCell)
variable {n k : ℕ}
/-- the site function of a valid record -/
def siteOf (hn : 1 ≤ n) (D : ℕ → ℕ) (r : ℕ) : Fin n := ⟨D (1 + r) % n, Nat.mod_lt _ (by omega)⟩
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
open LindbladStructLearn.Mach.CW
variable {n k : ℕ}
open Classical in
/-- the index named by record `jr` (a default `d0` for records that are not indices) -/
def recIdx (_hn : 1 ≤ n) (d0 : Idx n k) (jr : ℕ) : Idx n k :=
  if h : (pairOf n k (Dseq k n jr)).1 ≠ 0 ∧ (pairSupport (pairOf n k (Dseq k n jr))).card ≤ k then
    ⟨pairOf n k (Dseq k n jr), h⟩
  else d0
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
open LindbladStructLearn.Mach.CW
variable {n k : ℕ}
/-- the record index at position `u` of the list of site `j` -/
def jrOf (k : ℕ) (im : ℤ → ℤ) (p : ℤ) (K : ℕ) (j u : ℕ) : ℕ := (lstR k im p j K).getD u 0
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
open LindbladStructLearn.Mach.CW
variable {n k : ℕ}
/-- the sampling tables built by `RB`/`RC` (from the `RC` start state `v0`) -/
def machTab (hn : 1 ≤ n) (d0 : Idx n k) (v0 : MState) (im : ℤ → ℤ) (p : ℤ) (K : ℕ) : U.Tables n k where
  N j := Nj v0 j
  e j u := recIdx hn d0 (jrOf k im p K j u)
  cell j c := if cellU (wj k v0 j) (Nj v0 j) (ncj v0 j) c < Nj v0 j then some (cellU (wj k v0 j) (Nj v0 j) (ncj v0 j) c)
    else none
  Bp j := bpj v0 j
  bs := bsv k
  BG := maxbp v0 n + 3
  BG' := maxbp v0 n
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.Flat
/-- number of blocks before level `l + 1` -/
def cumL (ml : ℕ → ℕ) (l : ℕ) : ℕ := ∑ l' ∈ Finset.range l, ml (l' + 1)
end LindbladStructLearn.Mach.Flat

namespace LindbladStructLearn.Mach.Flat
open Classical in
/-- the level index (0-based) of block `g` -/
def lv (ml : ℕ → ℕ) (g : ℕ) : ℕ := Nat.findGreatest (fun l => cumL ml l ≤ g) g
end LindbladStructLearn.Mach.Flat

namespace LindbladStructLearn.Mach.Flat
/-- the position of block `g` within its level -/
def ix (ml : ℕ → ℕ) (g : ℕ) : ℕ := g - cumL ml (lv ml g)
end LindbladStructLearn.Mach.Flat

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def rcBound (n k K : ℕ) : ℕ := 11 + 700 * (k * K + n)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- what Phase I and COPY guarantee at the start of a round -/
structure RStart (n k K : ℕ) (P : RParams) (s : MState) : Prop where
  pre : RBPre n k K s
  K_eq : P.K = K
  Kpos : 0 < K
  p11 : s.core.ptrs 11 = 1
  p43 : s.core.ptrs 43 = 3
  p45 : s.core.ptrs 45 = 2
  p47 : s.core.ptrs 47 = 4
  tab : LindbladStructLearn.Mach.A1.Tab s.intMem
  p12 : 36 ≤ s.core.ptrs 12
  m1 : s.core.mem 1 = P.t
  m2 : s.core.mem 2 = P.eta
  m3 : s.core.mem 3 = P.delta
  i1 : s.intMem 1 = P.T
  hT : 0 ≤ P.T
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def rbCost (n k K : ℕ) : ℕ := K * 4 + 5 + 7 + (n * 14 + 10) + (K * (30 * k + 42) + 5)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
noncomputable def RPreCost (n k K : ℕ) (P : RParams) (h : 0 < P.teta) : ℕ :=
  rbCost n k K + rcBound n k K + rd1Cost P h +
    (11 + (∑ i ∈ Finset.range (P.Gam h), (rd2Cost k (mlev P.m) i + 2) + 1)) + (14 + k * 4 + 1)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- the raw postconditions of the phases of `RPre` -/
def RPreOut (n k K : ℕ) (P : RParams) (h : 0 < P.teta) (s y : MState) : Prop :=
  ∃ v sT w1 sT2, RBPost n k K s v ∧ rcInv k (rcStart v) n sT ∧
    RD1Post P h (ains (.pointerAdd 79 78 43) (tick sT)) w1 ∧
    rd2Inv n k (2 * maxbp (rcStart v) n + 6) (mlev P.m) (rd2Start k w1) (P.Gam h) sT2 ∧
    (y.intMem = sT2.intMem ∧ y.core.mem = sT2.core.mem ∧ y.core.regs = sT2.core.regs ∧
      y.output = sT2.output ∧ y.durations = sT2.durations ∧
      (∀ q, q < 130 ∨ 137 < q → y.core.ptrs q = sT2.core.ptrs q) ∧
      y.core.ptrs 133 = sT2.core.ptrs 76 + 3 * (P.Gam h) + 2 ∧
      y.core.ptrs 132 = sT2.core.ptrs 76 + 3 * (P.Gam h) + 2 + k * ((P.Gam h) + 1) + 1 ∧
      y.core.ptrs 137 = sT2.core.ptrs 76 + 3 * (P.Gam h) + 2 + k * ((P.Gam h) + 1) + 1 ∧ y.core.ptrs 130 = 0)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.A1 (Tab)
open LindbladStructLearn.Mach.CW
open Classical in
/-- the memory layout after `RPre` (`v0`: the `RC` start state) -/
structure Lay (n k K : ℕ) (P : RParams) (h : 0 < P.teta) (s y v0 : MState) : Prop where
  q0 : y.core.ptrs 0 = n
  q10 : y.core.ptrs 10 = 0
  q11 : y.core.ptrs 11 = 1
  q12 : y.core.ptrs 12 = s.core.ptrs 12
  q14 : y.core.ptrs 14 = K
  q18 : y.core.ptrs 18 = 3 * k + 3
  q43 : y.core.ptrs 43 = 3
  q45 : y.core.ptrs 45 = 2
  q46 : y.core.ptrs 46 = k
  q47 : y.core.ptrs 47 = 4
  q50 : y.core.ptrs 50 = recA k (s.core.ptrs 12) K
  v52 : v0.core.ptrs 52 = recA k (s.core.ptrs 12) K + K
  v53 : v0.core.ptrs 53 = v0.core.ptrs 52 + n
  v70 : v0.core.ptrs 70 = v0.core.ptrs 52 + 2 * n
  v71 : v0.core.ptrs 71 = v0.core.ptrs 52 + 3 * n
  v72 : v0.core.ptrs 72 = v0.core.ptrs 52 + 4 * n
  v73 : v0.core.ptrs 73 = v0.core.ptrs 52 + 5 * n
  v54 : v0.core.ptrs 54 = v0.core.ptrs 52 + 6 * n
  v77 : v0.core.ptrs 77 = n * K
  v76 : v0.core.ptrs 76 = v0.core.ptrs 54 + n * K + n * K
  q52 : y.core.ptrs 52 = v0.core.ptrs 52
  q53 : y.core.ptrs 53 = v0.core.ptrs 53
  q70 : y.core.ptrs 70 = v0.core.ptrs 70
  q71 : y.core.ptrs 71 = v0.core.ptrs 71
  q72 : y.core.ptrs 72 = v0.core.ptrs 72
  q73 : y.core.ptrs 73 = v0.core.ptrs 73
  q76 : y.core.ptrs 76 = celj v0 n
  q78 : y.core.ptrs 78 = maxbp v0 n
  q79 : y.core.ptrs 79 = maxbp v0 n + 3
  q101 : y.core.ptrs 101 = P.Gam h
  q113 : y.core.ptrs 113 = GLs n k (2 * maxbp v0 n + 6) (mlev P.m) (P.Gam h)
  q130 : y.core.ptrs 130 = 0
  q133 : y.core.ptrs 133 = celj v0 n + 3 * (P.Gam h) + 2
  q132 : y.core.ptrs 132 = celj v0 n + 3 * (P.Gam h) + 2 + k * ((P.Gam h) + 1) + 1
  q137 : y.core.ptrs 137 = celj v0 n + 3 * (P.Gam h) + 2 + k * ((P.Gam h) + 1) + 1
  low : ∀ z, z < recA k (s.core.ptrs 12) K → y.intMem z = s.intMem z
  flag : ∀ j < K, y.intMem (recA k (s.core.ptrs 12) K + j) =
    if idxR k s.intMem (s.core.ptrs 12) j then 1 else 0
  nc : ∀ j < n, y.intMem (v0.core.ptrs 52 + j) = Nj v0 j
  nl : ∀ j < n, Nj v0 j = (lstR k s.intMem (s.core.ptrs 12) j K).length
  lbv : ∀ j < n, y.intMem (v0.core.ptrs 53 + j) = Lj v0 j
  lbe : ∀ j < n, Lj v0 j = v0.core.ptrs 54 + j * K
  lst : ∀ j < n, ∀ u < Nj v0 j, y.intMem (Lj v0 j + u) = recA k (s.core.ptrs 12)
    (jrOf k s.intMem (s.core.ptrs 12) K j u)
  bp : ∀ j < n, y.intMem (v0.core.ptrs 70 + j) = bpj v0 j
  cb : ∀ j < n, y.intMem (v0.core.ptrs 71 + j) = celj v0 j
  cell : ∀ j < n, ∀ c < ncj v0 j, y.intMem (celj v0 j + c) = cellval (wj k v0 j) (Nj v0 j) (ncj v0 j) c
  qa : ∀ i < n, y.intMem (v0.core.ptrs 72 + i) = 0 ∧ y.intMem (v0.core.ptrs 73 + i) = 0
  lt : ∀ l, 1 ≤ l → l ≤ P.Gam h → y.intMem (celj v0 n + l) = mlev P.m l
  st : ∀ j < P.Gam h, y.intMem (celj v0 n + (P.Gam h) + 1 + 2 * j) = bsv k j ∧
    y.intMem (celj v0 n + (P.Gam h) + 1 + 2 * j + 1) = 2 ^ bsv k j
  mlow : ∀ z, z < v0.core.ptrs 52 → y.core.mem z = s.core.mem z
  pt : ∀ j < n, ∀ u < Nj v0 j, y.core.mem (Lj v0 j + u) = ptv k v0 j u
  ltr : ∀ l, 1 ≤ l → l ≤ P.Gam h → y.core.mem (celj v0 n + l) = flev P.t P.m l
  r50 : y.core.regs 50 = P.t
  out : y.output = s.output
  dur : y.durations = s.durations
  v0lst : ∀ j < n, ∀ u < Nj v0 j, v0.intMem (Lj v0 j + u) = recA k (s.core.ptrs 12)
    (jrOf k s.intMem (s.core.ptrs 12) K j u)
  v0m : v0.core.mem = s.core.mem
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- the bit at offset `i` of a bit string (0 outside) -/
def bitAt {r : ℕ} (b : Fin r → Fin 2) (i : ℤ) : ℤ :=
  if h : 0 ≤ i ∧ i < r then (((b ⟨i.toNat, by omega⟩ : Fin 2) : ℕ) : ℤ) else 0
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
/-- the bit count `G` of a round -/
noncomputable def Gbits (n k : ℕ) (P : RParams) (h : 0 < P.teta) (v0 : MState) : ℕ :=
  ∑ l ∈ Finset.range (P.Gam h), mlev P.m (l + 1) * bbits n k (maxbp v0 n + 3) (maxbp v0 n) (l + 1)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
/-- the state after the coins -/
def afterCoins (y : MState) (G : ℕ) (b : Fin G → Fin 2) : MState := tick (coinRun G y b)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.CW
noncomputable def rd3Cost (n k : ℕ) (P : RParams) (h : 0 < P.teta) (v0 : MState) : ℕ :=
  6 + (∑ l ∈ Finset.range (P.Gam h), (lvlCost n k (maxbp v0 n + 3) (maxbp v0 n) (mlev P.m) l + 2) + 1)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat
variable (n k BG BG' : ℕ) (ml : ℕ → ℕ) (B0 b0 : ℤ)
/-- address of the `g`-th block -/
def bAddr (g : ℕ) : ℤ := blkBase n k BG BG' ml B0 (lv ml g) + ix ml g * bsz n k BG BG' (lv ml g + 1)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat
variable (n k BG BG' : ℕ) (ml : ℕ → ℕ) (B0 b0 : ℤ)
/-- bit offset of the `g`-th block -/
def bBit (g : ℕ) : ℤ := bitBase n k BG BG' ml b0 (lv ml g) + ix ml g * bbits n k BG BG' (lv ml g + 1)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat
/-- the Pauli string `ρ` of a block from its first `2n` bits -/
def rhoOf (n : ℕ) (xi : ℤ → ℤ) (bo : ℤ) : Pauli n := fun j =>
  ⟨(2 * xi (bo + 2 * (j : ℕ)) + xi (bo + 2 * (j : ℕ) + 1)).toNat % 4, Nat.mod_lt _ (by norm_num)⟩
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec
open LindbladStructLearn.Mach.CW
variable {n k : ℕ}
/-- the round's per-record estimate (sum over all blocks) -/
noncomputable def roundV (hn : 1 ≤ n) (d0 : Idx n k) (x : Idx n k → ℂ) (P : RParams) (h : 0 < P.teta)
    (s v0 : MState) (xi : ℤ → ℤ) (j : ℕ) : ℂ :=
  ∑ g ∈ Finset.range (cumL (mlev P.m) (P.Gam h)),
    blkVal x (machTab hn d0 v0 s.intMem (s.core.ptrs 12) (Kc k n)) (maxbp v0 n + 3) (maxbp v0 n) xi
      (pairOf n k (Dseq k n j)) (lv (mlev P.m) g + 1) (flev P.t P.m (lv (mlev P.m) g + 1))
      (rhoOf n xi (bBit n k (maxbp v0 n + 3) (maxbp v0 n) (mlev P.m)
        (celj v0 n + 3 * (P.Gam h) + 2 + k * ((P.Gam h) + 1) + 1) g))
      (bBit n k (maxbp v0 n + 3) (maxbp v0 n) (mlev P.m)
        (celj v0 n + 3 * (P.Gam h) + 2 + k * ((P.Gam h) + 1) + 1) g + 2 * n)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Mach.A1 (Tab)
variable {n k : ℕ}
open Classical in
/-- what a round leaves behind (relative to the round start `s`) -/
def RPostOut (hn : 1 ≤ n) (d0 : Idx n k) (x : Idx n k → ℂ) (P : RParams) (h : 0 < P.teta) (s v0 : MState)
    (xi : ℤ → ℤ) (u : MState) : Prop :=
  u.output = s.output ∧ u.durations = s.durations ∧
  (u.core.ptrs 0 = n ∧ u.core.ptrs 10 = 0 ∧ u.core.ptrs 11 = 1 ∧ u.core.ptrs 12 = s.core.ptrs 12 ∧
    u.core.ptrs 14 = Kc k n ∧ u.core.ptrs 18 = 3 * k + 3 ∧ u.core.ptrs 43 = 3 ∧ u.core.ptrs 45 = 2 ∧
    u.core.ptrs 46 = k ∧ u.core.ptrs 47 = 4) ∧
  (∀ w, w < recA k (s.core.ptrs 12) (Kc k n) → u.intMem w = s.intMem w) ∧
  (∀ w, w ≤ s.core.ptrs 12 → u.core.mem w = s.core.mem w) ∧
  (∀ jr < Kc k n, u.core.mem (recA k (s.core.ptrs 12) jr + 1) = s.core.mem (recA k (s.core.ptrs 12) jr + 1) ∧
    u.core.mem (recA k (s.core.ptrs 12) jr + 2) = s.core.mem (recA k (s.core.ptrs 12) jr + 2)) ∧
  (∀ jr < Kc k n, idxR k s.intMem (s.core.ptrs 12) jr →
    u.core.mem (recA k (s.core.ptrs 12) jr + 3 * k + 1) =
      ((roundV hn d0 x P h s v0 xi jr).re - s.core.mem (recA k (s.core.ptrs 12) jr + 1)) / P.t ∧
    u.core.mem (recA k (s.core.ptrs 12) jr + 3 * k + 2) =
      ((roundV hn d0 x P h s v0 xi jr).im - s.core.mem (recA k (s.core.ptrs 12) jr + 2)) / P.t)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Mach.A1 (Tab)
variable {n k : ℕ}
noncomputable def postCost (n k : ℕ) (P : RParams) (h : 0 < P.teta) (v0 : MState) : ℕ :=
  rd3Cost n k P h v0 + (5 + (RECost k (cumL (mlev P.m) (P.Gam h)) (Kc k n) (fun g => lv (mlev P.m) g + 1) +
    (3 + (Kc k n * (20 + 2) + 1))))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Mach.A1 (Tab)
variable {n k : ℕ}
/-- the placements of the round code -/
structure RoundPlaced (P : Program) (k : ℕ) : Prop where
  pre : Placed P aR ((RPre k).comp aR)
  coin : Placed P (aCoin k) (coinCode (aCoin k))
  post : Placed P (aPost k) (RPostX.comp (aPost k))
  jmp : P[aJ k]? = some (.core (.pjle 0 0 aH))
  halt : P[aH]? = some (.halt 12)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Mach.A1 (Tab)
variable {n k : ℕ}
/-- the halted state at the end of a round -/
def endSt (u : MState) : MState := haltSt (setpc (tick u) aH) 12
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.Seg
/-- the bit string split into consecutive segments -/
def segs {T : ℕ} (L : Fin T → ℕ) (b : Fin (∑ g, L g) → Fin 2) : ∀ g : Fin T, Fin (L g) → Fin 2 :=
  fun g i => b (finSigmaFinEquiv ⟨g, i⟩)
end LindbladStructLearn.Mach.Seg

namespace LindbladStructLearn.Mach.Seg
def segEquiv {T : ℕ} (L : Fin T → ℕ) : (Fin (∑ g, L g) → Fin 2) ≃ (∀ g : Fin T, Fin (L g) → Fin 2) :=
  ((finSigmaFinEquiv (m := T) (n := L)).symm.arrowCongr (Equiv.refl (Fin 2))).trans
    (Equiv.piCurry (fun _ _ => Fin 2))
end LindbladStructLearn.Mach.Seg

namespace LindbladStructLearn.Mach.B
/-- little-endian binary value of a bit string -/
def binVal {b : ℕ} (c : Fin b → Fin 2) : ℕ := ∑ i : Fin b, (c i : ℕ) * 2 ^ (i : ℕ)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
/-- decoding of one step's bits `(r | m3 | c | u)` -/
def decStep (b BG BG' : ℕ) (c : Fin (b + 3 + BG + BG') → Fin 2) : ℕ × ℕ × ℕ × ℕ :=
  (binVal (fun i : Fin b => c (Fin.castAdd BG' (Fin.castAdd BG (Fin.castAdd 3 i)))),
   binVal (fun i : Fin 3 => c (Fin.castAdd BG' (Fin.castAdd BG (Fin.natAdd b i)))),
   binVal (fun i : Fin BG => c (Fin.castAdd BG' (Fin.natAdd (b + 3) i))),
   binVal (fun i : Fin BG' => c (Fin.natAdd (b + 3 + BG) i)))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
/-- bits of steps `s0 .. s0+ℓ-1` -/
def Wst (k BG BG' : ℕ) (s0 ℓ : ℕ) : ℕ := ∑ m ∈ Finset.range ℓ, (bsv k (s0 + m) + 3 + BG + BG')
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
lemma Wst_succ (k BG BG' s0 ℓ : ℕ) :
    bsv k s0 + 3 + BG + BG' + Wst k BG BG' (s0 + 1) ℓ = Wst k BG BG' s0 (ℓ + 1) := by
  unfold Wst; rw [Finset.sum_range_succ']; simp only [add_zero]; rw [add_comm]
  congr 1; refine Finset.sum_congr rfl (fun m _ => ?_); congr 2; ring
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
/-- decoding of the bits of `ℓ` consecutive steps -/
def decSteps (k BG BG' : ℕ) : (s0 ℓ : ℕ) → (Fin (Wst k BG BG' s0 ℓ) → Fin 2) → Fin ℓ → ℕ × ℕ × ℕ × ℕ
  | _, 0, _ => Fin.elim0
  | s0, ℓ + 1, c => Fin.cons
      (decStep (bsv k s0) BG BG' (fun i => c (Fin.cast (Wst_succ k BG BG' s0 ℓ) (Fin.castAdd _ i))))
      (decSteps k BG BG' (s0 + 1) ℓ (fun i => c (Fin.cast (Wst_succ k BG BG' s0 ℓ) (Fin.natAdd _ i))))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
/-- the 2-bit letter (first bit high) -/
def letter2 (f : Fin 2 → Fin 2) : Fin 4 := ⟨2 * (f 0 : ℕ) + (f 1 : ℕ), by have := (f 0).isLt; have := (f 1).isLt; omega⟩
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
def letter2Equiv : (Fin 2 → Fin 2) ≃ Fin 4 where
  toFun := letter2
  invFun a := fun i => if i = 0 then ⟨(a : ℕ) / 2, by omega⟩ else ⟨(a : ℕ) % 2, by omega⟩
  left_inv f := by
    funext i
    fin_cases i <;> simp [letter2] <;> apply Fin.ext <;> simp <;> omega
  right_inv a := by apply Fin.ext; simp [letter2]; omega
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
/-- pairs of bits `(c (2j), c (2j+1))` -/
def pairEquiv (n : ℕ) : (Fin (2 * n) → Fin 2) ≃ (Fin n → Fin 2 → Fin 2) where
  toFun c := fun j b => c ⟨2 * (j : ℕ) + (b : ℕ), by have := j.isLt; have := b.isLt; omega⟩
  invFun d := fun i => d ⟨(i : ℕ) / 2, by have := i.isLt; omega⟩ ⟨(i : ℕ) % 2, by omega⟩
  left_inv c := by
    funext i; exact congrArg c (Fin.ext (by simp; omega))
  right_inv d := by
    funext j b; simp
    congr 1
    · apply Fin.ext; simp; have := b.isLt; omega
    · apply Fin.ext; simp; have := b.isLt; omega
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
/-- the Pauli string `ρ` from `2n` bits -/
def decRho (n : ℕ) (c : Fin (2 * n) → Fin 2) : Fin n → Fin 4 := fun j =>
  ⟨(2 * (c ⟨2 * (j : ℕ), by omega⟩ : ℕ) + (c ⟨2 * (j : ℕ) + 1, by omega⟩ : ℕ)) % 4, Nat.mod_lt _ (by norm_num)⟩
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
/-- a bit string as a total function on `ℕ` -/
def bitsN {L : ℕ} (c : Fin L → Fin 2) (i : ℕ) : ℕ := if h : i < L then (c ⟨i, h⟩ : ℕ) else 0
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
/-- the values of the decoded steps -/
def stepVals (k BG BG' s : ℕ) (v : ℕ → ℕ) (off : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (∑ i ∈ Finset.range (bsv k s), v (off + i) * 2 ^ i, ∑ i ∈ Finset.range 3, v (off + bsv k s + i) * 2 ^ i,
    ∑ i ∈ Finset.range BG, v (off + bsv k s + 3 + i) * 2 ^ i,
    ∑ i ∈ Finset.range BG', v (off + bsv k s + 3 + BG + i) * 2 ^ i)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n k : ℕ}
/-- the block's value for decoded randomness `(ρ, ω)` (without the factor `f`) -/
def blkCore (x : Idx n k → ℂ) (D : U.Tables n k) (P : Pauli n × Pauli n) (ℓ : ℕ) (ρ : Pauli n)
    (ω : Fin ℓ → ℕ × ℕ × ℕ × ℕ) : ℂ :=
  (U.pathC x D 0 ℓ ω (U.st0 P ρ)).1 *
    ntr (pauliMatrix (U.pathC x D 0 ℓ ω (U.st0 P ρ)).2.1 * pauliMatrix (restrict (pairSupport P) ρ))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
variable {n k : ℕ}
/-- a block's value as a function of its own bits -/
def Yblk (x : Idx n k → ℂ) (D : U.Tables n k) (BG BG' : ℕ) (P : Pauli n × Pauli n) (ℓ : ℕ) (f : ℝ)
    (c : Fin (2 * n + Wst k BG BG' 0 ℓ) → Fin 2) : ℂ :=
  (f : ℂ) * blkCore x D P ℓ (decRho n (fun i => c (Fin.castAdd _ i)))
    (decSteps k BG BG' 0 ℓ (fun i => c (Fin.natAdd (2 * n) i)))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Mach.Seg
open LindbladStructLearn.Rec (Kc)
variable {n k : ℕ}
/-- segment lengths of the blocks of a round -/
def segL (n k BG BG' : ℕ) (ml : ℕ → ℕ) (T : ℕ) : Fin T → ℕ := fun g => 2 * n + Wst k BG BG' 0 (lv ml g + 1)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Mach.Seg
open LindbladStructLearn.Rec
variable {n k : ℕ}
/-- the bad event of a round: some index record has a coordinate off by more than `ε` -/
def roundBad (hn : 1 ≤ n) (d0 : Idx n k) (x : Idx n k → ℂ) (P : RParams) (h : 0 < P.teta) (s v0 : MState)
    (xi : ℤ → ℤ) (ε : ℝ) : Prop :=
  ∃ jr < Kc k n, idxR k s.intMem (s.core.ptrs 12) jr ∧
    (ε < |(roundV hn d0 x P h s v0 xi jr - Etrunc (P.Gam h) P.t (ext x) (Rec.pairOf n k (Rec.Dseq k n jr))).re| ∨
     ε < |(roundV hn d0 x P h s v0 xi jr - Etrunc (P.Gam h) P.t (ext x) (Rec.pairOf n k (Rec.Dseq k n jr))).im|)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Supplement
variable {n k : ℕ}
/-- the invariant of the halted learner between session rounds -/
structure SInv (n k : ℕ) (Prm : RParams) (s : MState) : Prop where
  pc : s.core.pc = aR
  out : s.output = some (s.core.ptrs 12)
  p0 : s.core.ptrs 0 = n
  p10 : s.core.ptrs 10 = 0
  p11 : s.core.ptrs 11 = 1
  p14 : s.core.ptrs 14 = Kc k n
  p18 : s.core.ptrs 18 = 3 * k + 3
  p43 : s.core.ptrs 43 = 3
  p45 : s.core.ptrs 45 = 2
  p46 : s.core.ptrs 46 = k
  p47 : s.core.ptrs 47 = 4
  tab : LindbladStructLearn.Mach.A1.Tab s.intMem
  recs : RecMem n k s.intMem (s.core.ptrs 12)
  cnt : s.intMem (s.core.ptrs 12) = Kc k n
  p12 : 36 ≤ s.core.ptrs 12
  m1 : s.core.mem 1 = Prm.t
  m2 : s.core.mem 2 = Prm.eta
  m3 : s.core.mem 3 = Prm.delta
  i1 : s.intMem 1 = Prm.T
  hT : 0 ≤ Prm.T
  K_eq : Prm.K = Kc k n
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Supplement
variable {n k : ℕ}
/-- the Phase-I estimate stored in record `jr` -/
def Ehat (k : ℕ) (s : MState) (jr : ℕ) : ℂ :=
  (s.core.mem (recA k (s.core.ptrs 12) jr + 1) : ℂ) + s.core.mem (recA k (s.core.ptrs 12) jr + 2) * Complex.I
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Supplement
variable {n k : ℕ}
/-- the step bound of a round -/
noncomputable def roundCost (n k : ℕ) (Prm : RParams) (h : 0 < Prm.teta) (v0 : MState) : ℕ :=
  RPreCost n k (Kc k n) Prm h + (Gbits n k Prm h v0 * 6 + 1) + postCost n k Prm h v0 + 2
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec
/-- the weighted level sum `S = Σ_l m_(l+1) (l+1)²` -/
def levS (ml : ℕ → ℕ) (Γ : ℕ) : ℕ := ∑ l ∈ Finset.range Γ, ml (l + 1) * (l + 1) ^ 2
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Supplement
variable {n k : ℕ}
/-- accuracy of the stored Phase-I estimates -/
def EAcc (hn : 1 ≤ n) (d0 : Idx n k) (E0 : Idx n k → ℂ) (θ : ℝ) (s : MState) : Prop :=
  ∀ jr < Kc k n, validD k (Dseq k n jr) → (pairOf n k (Dseq k n jr)).1 ≠ 0 →
    ‖Ehat k s jr - E0 (recIdx hn d0 jr)‖ ≤ θ
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Supplement
variable {n k : ℕ}
/-- accuracy of the revealed estimates -/
def AccH (t η : ℝ) (lamI : Idx n k → ℂ) (next : List (Idx n k → ℂ) → Idx n k → ℂ)
    (h : List (Idx n k → ℂ)) : Prop :=
  ∀ j < h.length, ‖Fvec t lamI (next (h.take j)) - h.getD j 0‖ ≤ η
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- `K`-loop body: `r59 *= n·16`, `r63 *= 16`, counter `p112` -/
def kBodyP : Stmt2 := sq [rmu 59 59 60, rmu 59 59 61, rmu 63 63 61, pin 112]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def preA1 (k : ℕ) : Stmt2 := sq [ps 100 1, rld 50 100, pin 100, rld 51 100, pin 100, rld 52 100, rmu 53 50 51,
  ild 0 10, ps 111 ((k : ℤ) + 1), p2r 59 111, p2r 60 0, rcn 61 16, rcn 63 1, ps 113 k, ps 112 0]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def preA2 : Stmt2 := sq [rcn 57 8, rmu 61 59 57, rdi 61 61 52, rcn 62 1, ps 105 0, gtFlag 108 61 62 58]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def preA3 : Stmt2 := sq [p2r 64 105, rcn 65 4096, rmu 67 64 65, rmu 67 67 63, rmu 66 53 53, rdi 67 67 66,
  rcn 70 0, ps 107 0, gtFlag 109 67 70 58]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def preA4 : Stmt2 := sq [ps 100 1, ild 250 100, ist 100 107, rld 0 100]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- PRE, part A: from the inputs compute `M = ⌈4096·16^k·J₁/(tη)²⌉` with `2^J₁ ≥ 8K/δ`,
save `T` in `p250`, store `M` in int cell 1, and set the experiment time `r0 := t` -/
def preA (k : ℕ) : Stmt2 := sq [preA1 k, .loop 113 112 kBodyP, preA2, .loop 108 10 jBody, preA3,
  .loop 109 10 ceilBody, preA4]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- the Algorithm-1 initialisation `S0 k`, as a `Stmt2` -/
def S0x (k : ℕ) : Stmt2 := sq ([ild 0 10, ps 6 1, ild 1 6, pad 2 0 0, pad 2 2 2, ps 11 1,
  ps 18 (3 * k + 3), ps 43 3, ps 45 2, ps 46 k, ps 47 4] ++
  (A1.tableEntries.map fun e => sq [ps 6 e.1, ps 9 e.2, ist 6 9]) ++
  [rcn 4 4, rcn 5 1, p2r 8 1, rdi 6 5 8, ps 4 (A1.cSAMP k), ps 3 0])
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def PRE (k : ℕ) : Stmt2 := .seq (preA k) (S0x k)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- the learner of Theorem 5.5 -/
def prog55 (k : ℕ) : Program :=
  ((A1.prog k).take 297).set 0 (.core (.pjle 0 0 (aPRE k))) ++ COPY.comp 297 ++ [.halt 12] ++ roundCode k ++
    (PRE k).comp (aPRE k) ++ [.core (.pjle 0 0 71)]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- `8K/δ` as computed by PRE -/
def X1 (k n : ℕ) (δ : ℝ) : ℝ := ((k : ℝ) + 1) * ((n : ℝ) * 16) ^ k * 8 / δ
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
/-- the number of Phase-I samples -/
def Mval (k n : ℕ) (t η δ : ℝ) : ℕ := ⌈(jN (X1 k n δ) : ℝ) * 4096 * 16 ^ k / ((t * η) * (t * η))⌉₊
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
def preCost (k n : ℕ) (t η δ : ℝ) : ℕ :=
  15 + (k * (4 + 2) + 1) + 9 + (jN (X1 k n δ) * 8 + 1) + 12 + (Mval k n t η δ * 8 + 1) + 4 + 71
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
structure PreOut (k n M T : ℕ) (t : ℝ) (x u : MState) : Prop where
  out : u.output = x.output
  dur : u.durations = x.durations
  mem : u.core.mem = x.core.mem
  p0 : u.core.ptrs 0 = n
  p1 : u.core.ptrs 1 = M
  p2 : u.core.ptrs 2 = 4 * n
  p3 : u.core.ptrs 3 = 0
  p4 : u.core.ptrs 4 = A1.cSAMP k
  p10 : u.core.ptrs 10 = 0
  p11 : u.core.ptrs 11 = 1
  p18 : u.core.ptrs 18 = 3 * k + 3
  p43 : u.core.ptrs 43 = 3
  p45 : u.core.ptrs 45 = 2
  p46 : u.core.ptrs 46 = k
  p47 : u.core.ptrs 47 = 4
  p250 : u.core.ptrs 250 = T
  r0 : u.core.regs 0 = t
  r4 : u.core.regs 4 = 4
  r5 : u.core.regs 5 = 1
  r6 : u.core.regs 6 = 1 / M
  int : u.intMem = A1.mem0 n M
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open Classical in
/-- real memory after COPY of the first `J` records -/
def copyMem (k : ℕ) (p : ℤ) (J : ℕ) (m : ℤ → ℝ) : ℤ → ℝ := fun z =>
  if ∃ j < J, z = recA k p j + 1 ∨ z = recA k p j + 2 then m (z + 3 * k) else m z
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1
variable {n : ℕ}
/-- facts at the end of the estimation phase (before COPY) -/
structure TailOutG (k n M T : ℕ) (t : ℝ) (x : MState) (G : Fin M → Rd n) (s3 : MState) : Prop where
  out : s3.output = none
  dur : s3.durations = List.replicate M t
  p0 : s3.core.ptrs 0 = n
  p10 : s3.core.ptrs 10 = 0
  p11 : s3.core.ptrs 11 = 1
  p12 : s3.core.ptrs 12 = pEnd k n M
  p14 : s3.core.ptrs 14 = Kc k n
  p18 : s3.core.ptrs 18 = 3 * k + 3
  p43 : s3.core.ptrs 43 = 3
  p45 : s3.core.ptrs 45 = 2
  p46 : s3.core.ptrs 46 = k
  p47 : s3.core.ptrs 47 = 4
  p250 : s3.core.ptrs 250 = T
  tab : Tab s3.intMem
  cnt : s3.intMem (pEnd k n M) = Kc k n
  recs : RecMem n k s3.intMem (pEnd k n M)
  val : ∀ j < Kc k n, validD k (Dseq k n j) →
    s3.core.mem (recA k (pEnd k n M) j + 3 * k + 1) = (tsum k n M G j).re * (1 / M) ∧
    s3.core.mem (recA k (pEnd k n M) j + 3 * k + 2) = (tsum k n M G j).im * (1 / M)
  mlow : ∀ z, z ≤ pEnd k n M → s3.core.mem z = x.core.mem z
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1
variable {n : ℕ}
def tailCost (k n M : ℕ) : ℕ := Kc k n * (130 * k + 62) + 5 + (Kc k n * (M * (70 * k + 32) + 4 * k + 32) + 3)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
/-- the input configuration of Theorem 5.5 -/
noncomputable def s0in (n T : ℕ) (g t η δ : ℝ) : MState := listInput [(n : ℤ), (T : ℤ)] [g, t, η, δ]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
def copyCost (k n : ℕ) : ℕ := 3 + (Kc k n * (13 + 2) + 1) + 2
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
def phase1Cost (k n : ℕ) (t η δ : ℝ) : ℕ :=
  1 + preCost k n t η δ + 1 + Mval k n t η δ * (19 * n + 7) + 2 + tailCost k n (Mval k n t η δ) + copyCost k n + 1
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth Rec
open LindbladStructLearn.Mach.A1 LindbladStructLearn.Supplement
variable {n : ℕ}
/-- the run parameters of the session, read from the inputs -/
def prmOf (k n T : ℕ) (t η δ : ℝ) : RParams := ⟨t, η, δ, T, Kc k n⟩
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.CPT
open LindbladTolerant.Testing Matrix
variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
/-- the amplified operator `a ⊗ 1` -/
def amp (a : Op I) : Matrix (I × K) (I × K) ℂ := fun u v => a u.1 v.1 * (if u.2 = v.2 then 1 else 0)
end LindbladStructLearn.CPT

namespace LindbladStructLearn.CPT
open LindbladTolerant.Testing LindbladStructLearn Matrix LindbladStructLearn.AAux
variable {n : ℕ}
/-- the pairs with both letters non-identity -/
def NN (n : ℕ) : Finset (Pauli n × Pauli n) := Finset.univ.filter (fun P => P.1 ≠ 0 ∧ P.2 ≠ 0)
end LindbladStructLearn.CPT

namespace LindbladStructLearn.CPT
open LindbladTolerant.Testing LindbladStructLearn Matrix LindbladStructLearn.AAux
variable {n : ℕ}
/-- the pairs `(P, I)` with `P ≠ I` -/
def NZ (n : ℕ) : Finset (Pauli n × Pauli n) := Finset.univ.filter (fun P => P.1 ≠ 0 ∧ P.2 = 0)
end LindbladStructLearn.CPT

namespace LindbladStructLearn.CPT
open LindbladTolerant.Testing LindbladStructLearn Matrix LindbladStructLearn.AAux
variable {n : ℕ}
def N1 (n : ℕ) : Finset (Pauli n × Pauli n) := Finset.univ.filter (fun P : Pauli n × Pauli n => P.1 ≠ 0)
end LindbladStructLearn.CPT

namespace LindbladStructLearn.CPT
open LindbladTolerant.Testing LindbladStructLearn Matrix LindbladStructLearn.AAux
variable {n : ℕ}
/-- the jump part of the generator -/
def jumpPart (lam : Pauli n × Pauli n → ℂ) : Super (Qubits n) (Qubits n) :=
  ∑ P ∈ NN n, lam P • leftRight (pauliMatrix P.1) (pauliMatrix P.2)
end LindbladStructLearn.CPT

namespace LindbladStructLearn.CPT
open LindbladTolerant.Testing LindbladStructLearn Matrix LindbladStructLearn.AAux
variable {n : ℕ}
/-- the drift operator `G` -/
def driftG (lam : Pauli n × Pauli n → ℂ) : Op (Qubits n) :=
  ∑ P ∈ NZ n, lam P • pauliMatrix P.1 + ∑ P ∈ N1 n, (-(1 / 2 : ℂ) * lam P) • (pauliMatrix P.2 * pauliMatrix P.1)
end LindbladStructLearn.CPT

namespace LindbladStructLearn.CPT
open LindbladTolerant.Testing LindbladStructLearn Matrix LindbladStructLearn.AAux
variable {n : ℕ}
def driftG' (lam : Pauli n × Pauli n → ℂ) : Op (Qubits n) :=
  ∑ P ∈ N1 n, (-(1 / 2 : ℂ) * lam P) • (pauliMatrix P.2 * pauliMatrix P.1)
end LindbladStructLearn.CPT

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
/-- `Σ_j j² (3/4)^j` -/
def C2 : ℝ := ∑' j : ℕ, ((j : ℝ) ^ 2 * (3 / 4 : ℝ) ^ j)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Rec
/-- the constant of the logarithm comparison -/
def cA (k : ℕ) : ℝ := Real.log (8 * ((k : ℝ) + 1) * 16 ^ k) / Real.log 2
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def Stmt2.Adm : Stmt2 → Prop
  | .ins i => AdmI i
  | .seq a b => Stmt2.Adm a ∧ Stmt2.Adm b
  | .loop _ _ b => Stmt2.Adm b
  | .ite _ _ a b => Stmt2.Adm a ∧ Stmt2.Adm b
  | .iteR _ a b => Stmt2.Adm a ∧ Stmt2.Adm b
end LindbladStructLearn.Mach.B


