-- Prove2me | Definitions.hex_b0.hex_04.Def_LindbladStructLearn_Learner13
-- name    : LindbladStructLearn_Learner13
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T18:32:02.630046+00:00
-- url     : https://prove2.me/theorems/b004cc85-0d09-4bf4-b321-0f4a9c2403ac
-- title:
--   Learner program of Theorem 5.13 and its verification vocabulary
-- statement:
--   This file defines the learner program of Supplement Theorem 5.13 (structure learning of a $k$-local Hamiltonian from real-time evolution) and the vocabulary used to verify it.
--
--   **The program.** `prog13 k` is a single admissible program of the learner's machine, fixed once $k$ is fixed. It runs Algorithm 5 on top of the session learner `prog55 k` of Theorem 5.5 (published as `LindbladStructLearn_Learner55`). Three jumps of `prog55 k` are redirected, and four code blocks are appended.
--
--   1. *Start* (`PRE13a`, `PRE13b`): read $n$ and $g,\varepsilon,\delta$. If $g\le\varepsilon$ or $1\le\varepsilon$, halt at once with the all-zero output. Otherwise compute the round count $T=\lceil\log_2(1/\varepsilon)\rceil$ and the parameters
--   $$t=\frac{1}{400k\,g},\qquad \eta=\frac{\varepsilon}{20},$$
--   and enter phase I of `prog55 k` with inputs $(n,T)$ and $(t,\eta,\delta)$.
--   2. *Phase I* (unchanged from `prog55 k`): Algorithm 1 at time $t$ estimates the local Fourier coefficients $\widehat E(\lambda)$ of the evolution. Its final halt is replaced by a jump to the initialization block.
--   3. *Initialization* (`INIT13`): for every record, store the factor $2$ if the record is a Hamiltonian coordinate $(P,I)$ with $P\ne I$, and $0$ otherwise. Set the backup copy of the iterate $x^{(0)}=0$ and the query values to $0$. Set the round counter $j=0$ and the threshold $\tau=1/4$.
--   4. *Rounds*: the session round of `prog55 k` estimates $\widehat F(x^{(j)})$, the real-time map $F$ of Theorem 5.11 at the current iterate. Its final halt is replaced by a jump to the update block `UPD13`. That block computes
--   $$x^{(j+1)}=\mathrm{Round}_{2^{-j}/4}\big(x^{(j)}-\widehat F(x^{(j)})\big)$$
--   entrywise, stores it as the new backup, and writes the query vector $2x^{(j+1)}$ (the Lindblad coefficients $\lambda_{(P,I)}=2x_P$) into the value cells. It then halves $\tau$ and increments $j$. After $T$ rounds the learner halts and outputs $x^{(T)}$.
--
--   **Verification vocabulary.**
--   - The addresses of the appended blocks (`aT13`, `aZ13`, `aI13`, `aU13`, `aF13`) and the auxiliary programs `paux1`, `paux2`, in which a redirected jump is replaced by a halt again.
--   - The memory layout of the backup blocks (`bkA`), the record factor `facM`, the thresholding `thrRe`, `thrIm`, and the step costs `initCost`, `updCost`, `pre13bCost`, `Br13` and `Ntot13`.
--   - The halt-substitution continuation `simG` and the resumption `resume`.
--   - The invariants `CInv`, `DInv` and `RFacts` (record table, round invariant, round result) and the success indicator `ffin13`.
--   - For Lemma 5.12, the Pauli-one-norm predicate `PB` and the operators $A(x)=\sum_Qx_Q\sigma_Q$ (`hamA`), $\mathrm{ad}_{A(x)}$ (`adA`, `adS`), and the Taylor terms `aTerm`.
--   - The Lindblad coefficient vector `hv2` of a Hamiltonian, $\mathrm{hv2}(x)_{(P,I)}=2x_P$.
--
--   **Formalization Note** The file also contains small helper definitions used only inside proofs: code segments `s1`–`s9`, the statement fragments `restI13`, `sufI13`, `pre4`, `pre6`, the loop invariant `InvI`, and the weighted support list `supp`.
-- source:
--   Lewis–Tang–Wright, Learning the structure of open quantum systems, arXiv:2606.30358, Supplement Theorem 5.13, Algorithm 5 (pp.46–48), Lemma 5.12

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

import Definitions.hex_e6.hex_e1.Def_LindbladStructLearn_Learner55

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
noncomputable section


namespace LindbladStructLearn.AAux
end LindbladStructLearn.AAux
namespace LindbladStructLearn.Mach
end LindbladStructLearn.Mach
namespace LindbladStructLearn.Mach.A1
end LindbladStructLearn.Mach.A1
namespace LindbladStructLearn.Mach.B
end LindbladStructLearn.Mach.B
namespace LindbladStructLearn.Mach.CW
end LindbladStructLearn.Mach.CW
namespace LindbladStructLearn.Mach.Flat
end LindbladStructLearn.Mach.Flat
namespace LindbladStructLearn.Mach.S13
end LindbladStructLearn.Mach.S13
namespace LindbladStructLearn.Rec
end LindbladStructLearn.Rec
namespace LindbladStructLearn.Supplement
end LindbladStructLearn.Supplement
namespace LindbladStructLearn.Supplement.H511
end LindbladStructLearn.Supplement.H511
namespace LindbladStructLearn.Supplement.H513
end LindbladStructLearn.Supplement.H513

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Mach.A1 (Tab)
open LindbladStructLearn.Supplement (wexp)
variable {n k : ℕ}
/-- the placements of the round code, the round ending with a halt at `aJ` -/
structure RoundPlaced13 (P : Program) (k : ℕ) : Prop where
  pre : Placed P aR ((RPre k).comp aR)
  coin : Placed P (aCoin k) (coinCode (aCoin k))
  post : Placed P (aPost k) (RPostX.comp (aPost k))
  halt : P[aJ k]? = some (.halt 12)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Mach.A1 (Tab)
open LindbladStructLearn.Supplement (wexp)
variable {n k : ℕ}
/-- the halted state at the end of a round (halt at `aJ`) -/
def endSt13 (k : ℕ) (u : MState) : MState := haltSt (setpc u (aJ k)) 12
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth
open LindbladStructLearn.Mach.Flat LindbladStructLearn.Rec LindbladStructLearn.Mach.CW
open LindbladStructLearn.Mach.A1 (Tab)
open LindbladStructLearn.Supplement (wexp)
variable {n k : ℕ}
/-- the invariant of the record table (all fields of `SInv` but the control state) -/
structure CInv (n k : ℕ) (Prm : RParams) (s : MState) : Prop where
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

namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
/-- resuming a halted state at `tg` -/
def resume (tg : ℕ) (s : MState) : MState :=
  ⟨⟨tg, s.core.regs, s.core.ptrs, s.core.mem⟩, s.intMem, none, s.durations, s.work⟩
end LindbladStructLearn.Mach.S13

namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
open Classical in
/-- the continuation after a halt at `z`: resume at `tg` and run `Q` for `m` steps -/
def simG (Q : Program) (z tg m : ℕ) (f : MState → ℝ≥0∞) (s : MState) : ℝ≥0∞ :=
  if s.output.isSome ∧ s.core.pc = z + 1 then wexp Q n evo m (resume tg s) f else 0
end LindbladStructLearn.Mach.S13

namespace LindbladStructLearn.Mach.S13
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement (wexp)
variable {P : Program} {n : ℕ} {evo : ℝ → Super (Qubits n) (Qubits n)}
/-- the weighted list of time-`N` states -/
def supp (P : Program) (n : ℕ) (evo : ℝ → Super (Qubits n) (Qubits n)) : ℕ → MState → List (ℝ≥0∞ × MState)
  | 0, s => [(1, s)]
  | N + 1, s => (branches P n evo s).flatMap fun b => (supp P n evo N b.2).map fun c => (b.1 * c.1, c.2)
end LindbladStructLearn.Mach.S13

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
/-- read `g` (real cell 0) and `ε` (real cell 1); `r303 = g - ε`, `r304 = 1 - ε` -/
def PRE13a : Stmt2 := sq [ps 300 0, rld 300 300, pin 300, rld 301 300, rcn 302 1, rsu 303 300 301,
  rsu 304 302 301]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
/-- the doubling loop: `p310 := ⌈log₂ (1/ε)⌉` -/
def dblBody13 : Stmt2 := sq [rsu 305 302 306, .iteR 305 (ps 311 0) (sq [rad 306 306 306, pin 310])]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
/-- the parameters `t = c₀/g`, `η = ε/20`, `δ`, `T` written to the 5.5 input cells -/
def PRE13b (k : ℕ) : Stmt2 := sq [ps 310 0, ps 311 1, rcn 307 0, rad 306 301 307, .loop 311 10 dblBody13,
  rcn 308 (1 / (400 * k)), rdi 309 308 300, rcn 308 (1 / 20), rmu 311 301 308, ps 300 2, rld 312 300,
  ps 300 1, rst 300 309, ps 300 2, rst 300 311, ps 300 3, rst 300 312, ps 300 1, ist 300 310]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
/-- scan the letters of a record: `p308 = 1` iff `P₁ ≠ I`, `p307 = 1` iff `P₂ = I` -/
def letBody13 : Stmt2 := sq [pad 305 300 46, pin 305, pad 305 305 303, ild 306 305, .ite 306 10 skp (ps 308 1),
  pad 305 305 46, ild 306 305, .ite 306 10 skp (ps 307 0), pin 303]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
/-- initialize one record: factor `2·[P₂ = I ∧ P₁ ≠ I]`, backup `0`, value `0` -/
def initBody13 : Stmt2 := sq [ild 304 300, ps 307 1, ps 308 0, ps 303 0, .loop 304 303 letBody13,
  rcn 309 0, .ite 307 10 skp (.ite 308 10 skp (rcn 309 2)),
  rst 301 309, pde 301, rst 301 310, pde 301, rst 301 310, pde 301,
  pad 305 300 18, pde 305, pde 305, rst 305 310, pin 305, rst 305 310, pad 300 300 18, pin 302]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def INIT13 : Stmt2 := sq [pcp 300 12, pin 300, ps 301 (-2), ps 302 0, rcn 310 0, rcn 311 2,
  .loop 14 302 initBody13, ps 305 (-1), rcn 306 (1 / 4), rst 305 306, ps 309 0, ist 305 309]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
/-- update one record: `y = x - F̂`, thresholded at `τ`; backup `y`, value `f·y` (`y` in the last round) -/
def updBody13 : Stmt2 := sq [pad 305 300 18, pde 305, pde 305, rld 300 305, pin 305, rld 301 305,
  pcp 312 301, pde 312, rld 302 312, pde 312, rld 303 312,
  rsu 304 302 300, rsu 305 303 301,
  rmu 307 304 304, rmu 308 305 305, rad 307 307 308, rmu 308 306 306, rsu 307 307 308,
  .iteR 307 (sq [rcn 304 0, rcn 305 0]) skp,
  pcp 312 301, pde 312, rst 312 304, pde 312, rst 312 305,
  rld 309 301, .ite 310 309 (rcn 309 1) skp, rmu 304 304 309, rmu 305 305 309,
  pde 305, rst 305 304, pin 305, rst 305 305,
  pad 300 300 18, pde 301, pde 301, pde 301, pin 302]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def UPD13 : Stmt2 := sq [ps 305 (-1), rld 306 305, ild 309 305, pin 309, ist 305 309, ps 311 1, ild 310 311,
  pcp 300 12, pin 300, ps 301 (-2), ps 302 0, rcn 310 0,
  .loop 14 302 updBody13, rcn 308 (1 / 2), rmu 306 306 308, ps 305 (-1), rst 305 306]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
/-- addresses of the appended code -/
def aT13 (k : ℕ) : ℕ := (prog55 k).length
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def aZ13 (k : ℕ) : ℕ := aT13 k + PRE13a.len + 2 + (PRE13b k).len + 1
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def aI13 (k : ℕ) : ℕ := aZ13 k + 2
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def aU13 (k : ℕ) : ℕ := aI13 k + INIT13.len + 1
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def aF13 (k : ℕ) : ℕ := aU13 k + UPD13.len + 2
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def tail13 (k : ℕ) : List Instr :=
  PRE13a.comp (aT13 k) ++ [.core (.jle 303 (aZ13 k)), .core (.jle 304 (aZ13 k))] ++
  (PRE13b k).comp (aT13 k + PRE13a.len + 2) ++ [.core (.pjle 0 0 (aPRE k))] ++
  [.core (.pset 305 2), .halt 305] ++
  INIT13.comp (aI13 k) ++ [.core (.pjle 0 0 aR)] ++
  UPD13.comp (aU13 k) ++ [.core (.pjle 310 309 (aF13 k)), .core (.pjle 0 0 aR), .halt 12]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
/-- the learner of Theorem 5.13 -/
def prog13 (k : ℕ) : Program :=
  ((((prog55 k).set 0 (.core (.pjle 0 0 (aT13 k)))).set aH (.core (.pjle 0 0 (aI13 k)))).set (aJ k)
    (.core (.pjle 0 0 (aU13 k)))) ++ tail13 k
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
/-- the auxiliary programs: phase I ends with the halt of 5.5, a round ends with a halt at `aJ` -/
def paux1 (k : ℕ) : Program := (prog13 k).set aH (.halt 12)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def paux2 (k : ℕ) : Program := (prog13 k).set (aJ k) (.halt 12)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def M13 (k : ℕ) : Program :=
  (((prog55 k).set 0 (.core (.pjle 0 0 (aT13 k)))).set aH (.core (.pjle 0 0 (aI13 k)))).set (aJ k)
    (.core (.pjle 0 0 (aU13 k)))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def s1 (k : ℕ) : List Instr := PRE13a.comp (aT13 k)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def s2 (k : ℕ) : List Instr := [.core (.jle 303 (aZ13 k)), .core (.jle 304 (aZ13 k))]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def s3 (k : ℕ) : List Instr := (PRE13b k).comp (aT13 k + PRE13a.len + 2)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def s4 (k : ℕ) : List Instr := [.core (.pjle 0 0 (aPRE k))]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def s5 : List Instr := [.core (.pset 305 2), .halt 305]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def s6 (k : ℕ) : List Instr := INIT13.comp (aI13 k)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def s7 : List Instr := [.core (.pjle 0 0 aR)]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def s8 (k : ℕ) : List Instr := UPD13.comp (aU13 k)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def s9 (k : ℕ) : List Instr := [.core (.pjle 310 309 (aF13 k)), .core (.pjle 0 0 aR), .halt 12]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
/-- the backup block of record `jr`: factor at `bkA jr`, real part at `bkA jr - 1`, imaginary at `bkA jr - 2` -/
def bkA (jr : ℕ) : ℤ := -2 - 3 * (jr : ℤ)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open Classical in
/-- the factor computed from the integer cells of the record at `b`: `2` iff all `P₂`-letters vanish and
some `P₁`-letter does not (the letters `r < s`, `s` = cell `b`) -/
def facM (k : ℕ) (im : ℤ → ℤ) (b : ℤ) : ℝ :=
  if (∀ r : ℕ, (r : ℤ) < im b → im (b + 1 + 2 * k + r) ≤ 0) ∧
      (∃ r : ℕ, (r : ℤ) < im b ∧ ¬ im (b + 1 + k + r) ≤ 0) then 2 else 0
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
/-- thresholding of `(a, b)` at `τ` (the entrywise `Round_τ`) -/
def thrRe (τ a b : ℝ) : ℝ := if a * a + b * b - τ * τ ≤ 0 then 0 else a
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def thrIm (τ a b : ℝ) : ℝ := if a * a + b * b - τ * τ ≤ 0 then 0 else b
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def initCost (k K : ℕ) : ℕ := 20 + K * (40 + (k + 1) * 15)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def updCost (K : ℕ) : ℕ := 30 + K * 60
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
/-- the number of rounds of Algorithm 5 -/
def T13 (ε : ℝ) : ℕ := ⌈Real.logb 2 (1 / ε)⌉₊
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def pre13bCost (T : ℕ) : ℕ := 4 + ((T + 1) * (5 + 2) + 1) + 14
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Supplement
/-- the start state -/
abbrev s13 (n : ℕ) (g ε δ : ℝ) : MState := listInput [(n : ℤ)] [g, ε, δ]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
/-- `X` has a Pauli expansion with coefficient one-norm at most `B`, all of whose Paulis have
support of size at most `m`. -/
def PB (X : Op (Qubits n)) (m : ℕ) (B : ℝ) : Prop :=
  ∃ c : Pauli n → ℂ, X = ∑ R, c R • pauliMatrix R ∧ ∑ R, ‖c R‖ ≤ B ∧
    ∀ R, c R ≠ 0 → (support R).card ≤ m
end LindbladStructLearn.Supplement.H513

namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
def hamA (x : HIdx n k → ℂ) : Op (Qubits n) := ∑ Q : HIdx n k, x Q • pauliMatrix Q.1
end LindbladStructLearn.Supplement.H513

namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux
variable {n k : ℕ}
def adA (x : HIdx n k → ℂ) (X : Op (Qubits n)) : Op (Qubits n) := hamA x * X - X * hamA x
end LindbladStructLearn.Supplement.H513

namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
/-- the commutator superoperator `X ↦ A X − X A` -/
def adS (x : HIdx n k → ℂ) : Super (Qubits n) (Qubits n) :=
  leftRight (hamA x) 1 + leftRight 1 (-hamA x)
end LindbladStructLearn.Supplement.H513

namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
def aTerm (x : HIdx n k → ℂ) (P : HIdx n k) (ℓ : ℕ) : ℂ :=
  pauliAvg (support P.1) (fun R => ntr ((adA x)^[ℓ] (pauliMatrix R) * (pauliMatrix R * pauliMatrix P.1)))
end LindbladStructLearn.Supplement.H513

namespace LindbladStructLearn.Supplement.H513
open scoped ComplexOrder BigOperators Matrix NNReal
open LindbladTolerant.Testing LindbladStructLearn LindbladStructLearn.Supplement LindbladStructLearn.AAux
  LindbladStructLearn.FourierAux LindbladStructLearn.CPT
variable {n k : ℕ}
/-- the Lindblad coefficient vector of `H(x)`: `λ_(P,I) = 2 x_P` -/
def hv2 (x : HIdx n k → ℂ) : Pauli n × Pauli n → ℂ := fun P => 2 * hamVec x P
end LindbladStructLearn.Supplement.H513

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513
variable {n k : ℕ}
/-- the invariant at the start of round `j` of Algorithm 5, with current iterate `x` -/
structure DInv (hn : 1 ≤ n) (d0 : Idx n k) (Prm : RParams) (θ : ℝ) (E0 : Idx n k → ℂ) (D0 : List ℝ)
    (j : ℕ) (x : HIdx n k → ℂ) (V : MState) : Prop where
  pc : V.core.pc = aR
  out : V.output = none
  C : CInv n k Prm V
  ij : V.intMem (-1) = j
  mt : V.core.mem (-1) = 1 / 4 * (1 / 2) ^ j
  fac : ∀ jr < Kc k n, validD k (Dseq k n jr) →
    V.core.mem (bkA jr) = if (pairOf n k (Dseq k n jr)).2 = 0 ∧ (pairOf n k (Dseq k n jr)).1 ≠ 0 then 2 else 0
  bk : ∀ jr < Kc k n, validD k (Dseq k n jr) → (pairOf n k (Dseq k n jr)).2 = 0 →
    (pairOf n k (Dseq k n jr)).1 ≠ 0 →
    V.core.mem (bkA jr - 1) = (hamVec x (pairOf n k (Dseq k n jr))).re ∧
    V.core.mem (bkA jr - 2) = (hamVec x (pairOf n k (Dseq k n jr))).im
  val : ∀ jr < Kc k n, validD k (Dseq k n jr) →
    V.core.mem (recA k (V.core.ptrs 12) jr + 3 * k + 1) = (hv2 x (pairOf n k (Dseq k n jr))).re ∧
    V.core.mem (recA k (V.core.ptrs 12) jr + 3 * k + 2) = (hv2 x (pairOf n k (Dseq k n jr))).im
  E : EAcc hn d0 E0 θ V
  dur : V.durations = D0
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513
variable {n k : ℕ}
/-- what a round of the 5.5 learner leaves behind -/
structure RFacts (Prm : RParams) (V U : MState) : Prop where
  C : CInv n k Prm U
  out : U.output = some (V.core.ptrs 12)
  pc : U.core.pc = aJ k + 1
  p12 : U.core.ptrs 12 = V.core.ptrs 12
  dur : U.durations = V.durations
  eh : ∀ jr < Kc k n, Ehat k U jr = Ehat k V jr
  mem : ∀ w, w ≤ V.core.ptrs 12 → U.core.mem w = V.core.mem w
  int : ∀ w, w < recA k (V.core.ptrs 12) (Kc k n) → U.intMem w = V.intMem w
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
variable {n k : ℕ}
open Classical in
/-- the success indicator of Theorem 5.13 -/
def ffin13 (n k : ℕ) (lam : HIdx n k → ℂ) (ε : ℝ) (s : MState) : ℝ≥0∞ :=
  if Halted s ∧ ∀ Q : HIdx n k, ‖decode n k s (Q.1, 0) - lam Q‖ ≤ ε then 1 else 0
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13
variable {n k : ℕ}
/-- the per-round budget -/
def Br13 (k n Cr : ℕ) : ℕ := Cr + updCost (Kc k n) + 3
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def restI13 : Stmt2 := sq [rcn 309 0, .ite 307 10 skp (.ite 308 10 skp (rcn 309 2)),
  rst 301 309, pde 301, rst 301 310, pde 301, rst 301 310, pde 301,
  pad 305 300 18, pde 305, pde 305, rst 305 310, pin 305, rst 305 310, pad 300 300 18, pin 302]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def sufI13 : Stmt2 := sq [ps 305 (-1), rcn 306 (1 / 4), rst 305 306, ps 309 0, ist 305 309]
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def pre4 (y : MState) : MState := ains (.core (.pset 303 0)) (ains (.core (.pset 308 0))
  (ains (.core (.pset 307 1)) (ains (.integerLoad 304 300) y)))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
def pre6 (x : MState) : MState := ains (.core (.const 311 2)) (ains (.core (.const 310 0))
  (ains (.core (.pset 302 0)) (ains (.core (.pset 301 (-2))) (ains (.core (.pinc 300))
  (ains (.core (.pcopy 300 12)) x)))))
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
/-- loop invariant of the record loop of `INIT13` -/
def InvI (k : ℕ) (x : MState) (p : ℤ) (jr : ℕ) (y : MState) : Prop :=
  y.intMem = x.intMem ∧ y.output = x.output ∧ y.durations = x.durations ∧
  (∀ q, q < 300 → y.core.ptrs q = x.core.ptrs q) ∧
  y.core.ptrs 300 = recA k p jr ∧ y.core.ptrs 301 = bkA jr ∧ y.core.ptrs 302 = jr ∧ y.core.regs 310 = 0 ∧
  (∀ i < jr, y.core.mem (bkA i) = facM k x.intMem (recA k p i) ∧ y.core.mem (bkA i - 1) = 0 ∧
    y.core.mem (bkA i - 2) = 0 ∧ y.core.mem (recA k p i + 3 * k + 1) = 0 ∧
    y.core.mem (recA k p i + 3 * k + 2) = 0) ∧
  (∀ z, (∀ i < jr, z ≠ bkA i ∧ z ≠ bkA i - 1 ∧ z ≠ bkA i - 2 ∧
      z ≠ recA k p i + 3 * k + 1 ∧ z ≠ recA k p i + 3 * k + 2) → y.core.mem z = x.core.mem z)
end LindbladStructLearn.Mach.B

namespace LindbladStructLearn.Mach.B
open scoped ComplexOrder BigOperators Matrix ENNReal NNReal
open LindbladTolerant.Testing LindbladStructLearn SmaleNinth LindbladStructLearn.Mach
open LindbladStructLearn.Rec LindbladStructLearn.Supplement LindbladStructLearn.Supplement.H511
open LindbladStructLearn.Supplement.H513 LindbladStructLearn.Mach.S13 LindbladStructLearn.Mach.A1
variable {n k : ℕ}
/-- the total step budget of the main branch -/
def Ntot13 (k n : ℕ) (g ε δ : ℝ) (Cr : ℕ) : ℕ :=
  11 + pre13bCost (T13 ε) + phase1Cost k n (1 / (400 * k) / g) (ε * (1 / 20)) δ +
    (initCost k (Kc k n) + 1) + T13 ε * Br13 k n Cr
end LindbladStructLearn.Mach.B


