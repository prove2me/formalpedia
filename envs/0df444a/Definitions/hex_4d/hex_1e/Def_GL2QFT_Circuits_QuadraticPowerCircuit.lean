-- Prove2me | Definitions.hex_4d.hex_1e.Def_GL2QFT_Circuits_QuadraticPowerCircuit
-- name    : GL2QFT_Circuits_QuadraticPowerCircuit
-- status  : Definition
-- author  : @marozols
-- created : 2026-12-02T13:44:29.693161+00:00
-- url     : https://prove2.me/theorems/4d1e4ba2-5135-5cb4-aa67-4f59e32db1c4
-- title:
--   Explicit clean reversible quadratic power circuits
-- statement:
--   A concrete fresh-register compiler for quadratic-extension powering. Each field instruction writes a new polynomial-basis register. A quadratic multiplication uses six base-field multiplications, one addition and two subtractions. Each exponent bit uses two quadratic multiplications and two controlled accumulator copies. The internal digit width is labW+2, providing modular-arithmetic headroom for every field, including q=2. The power-product circuit computes, copies its result to the native output words, and reverses the computation. Exponent subtraction uses two such clean stages, the second erasing the original input by addition, followed by a register swap. The definitions include complete layouts, work widths, Clifford+T compilation and adequate loop-fuel predicates.
-- source:
--   Concrete implementation of GL2QFT.Circuits.quadraticPowerProgram_uniform in the Quantum Fourier transform toolbox mission. Reuses the published BaseFieldProgramCoreRL reversible arithmetic gate definitions.

import Definitions.hex_00.hex_0f.Def_GL2QFT_Circuits_QuadraticPowerProgram
import Definitions.hex_f3.hex_4d.Def_GL2QFT_Circuits_BranchOutputCircuit

-- Explicit fresh-register instruction compiler and clean quadratic power circuits.
set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms
open GL2QFT.Circuits.QuadraticPowerProgram BaseFieldProgramCoreRL
namespace QuadraticSSADataRL

abbrev Cmd := ℕ×ℕ×ℕ×ℕ

def cmdLoad (a : ℕ) : Cmd := (0,a,0,0)

def cmdInput (a : ℕ) : Cmd := (1,a,0,0)

def cmdAdd (a b : ℕ) : Cmd := (2,a,b,0)

def cmdSub (a b : ℕ) : Cmd := (3,a,b,0)

def cmdMul (a b : ℕ) : Cmd := (4,a,b,0)

def cmdMux (ctrl a b : ℕ) : Cmd := (5,ctrl,a,b)

def cmdZero : Cmd := (6,0,0,0)

def value (D : FieldData) (κ ξ : ℕ→D.Fq) (σ : ℕ→Bool) (v : ℕ→D.Fq) (c : Cmd) : D.Fq :=
  if c.1=0 then κ c.2.1 else if c.1=1 then ξ c.2.1 else
  if c.1=2 then v c.2.1+v c.2.2.1 else if c.1=3 then v c.2.1-v c.2.2.1 else
  if c.1=4 then v c.2.1*v c.2.2.1 else
  if c.1=5 then (if σ c.2.1 then v c.2.2.1 else v c.2.2.2) else 0

def run (D : FieldData) (κ ξ : ℕ→D.Fq) (σ : ℕ→Bool) : ℕ→(ℕ→D.Fq)→List Cmd→(ℕ→D.Fq)
  | _,v,[]=>v
  | n,v,c::cs=>run D κ ξ σ (n+1) (Function.update v n (value D κ ξ σ v c)) cs

def ValidCmd (ctrl E n : ℕ) (c : Cmd) : Prop :=
  (c.1=0 ∧ c.2.1 < 5) ∨ (c.1=1 ∧ c.2.1 < 2) ∨
  (c.1=2 ∧ c.2.1 < n ∧ c.2.2.1 < n ∧ c.2.1 < c.2.2.1) ∨
  (c.1=3 ∧ c.2.1 < n ∧ c.2.2.1 < n) ∨
  (c.1=4 ∧ c.2.1 < n ∧ c.2.2.1 < n) ∨
  (c.1=5 ∧ ctrl ≤ c.2.1 ∧ c.2.1 < ctrl+E ∧ c.2.2.1 < n ∧ c.2.2.2 < n) ∨ c.1=6

def ValidSeq (ctrl E : ℕ) : ℕ→List Cmd→Prop
  | _,[]=>True
  | n,c::cs=>ValidCmd ctrl E n c ∧ ValidSeq ctrl E (n+1) cs

def pairAt {K : Type} (v : ℕ→K) (a : ℕ) : K×K := (v a,v (a+1))

def mulCmds (n a b : ℕ) : List Cmd :=
  [cmdMul a b,cmdMul (a+1) (b+1),cmdMul a (b+1),cmdMul (a+1) b,
   cmdMul 2 (n+1),cmdMul 3 (n+1),cmdAdd (n+2) (n+3),cmdSub n (n+4),cmdSub (n+6) (n+5)]

def sqRef (start x m : ℕ) := if m=0 then x else start+20*(m-1)+7

def accRef (start m : ℕ) := if m=0 then 6 else start+20*(m-1)+18

def stepCmds (n a b ctrl : ℕ) := mulCmds n a a++mulCmds (n+9) b a++
  [cmdMux ctrl (n+16) b,cmdMux ctrl (n+17) (b+1)]

def powerCmds (start x eoff m : ℕ) :=
  (List.range m).flatMap (fun j=>stepCmds (start+20*j) (sqRef start x j) (accRef start j) (eoff+j))

end QuadraticSSADataRL

open QuadraticSSADataRL

namespace QuadraticSSADataRL

def constants (D : FieldData) (i : ℕ) : D.Fq :=
  if i=0 then D.F.coeff 0 else if i=1 then D.F.coeff 1 else
  if i=2 then (coords D D.h).1 else if i=3 then (coords D D.h).2 else 1

def inputValues (D : FieldData) (x : Pair D) (i : ℕ) : D.Fq := if i=0 then x.1 else x.2

def initCmds : List Cmd := [cmdInput 0,cmdInput 1,cmdLoad 0,cmdLoad 1,
  cmdLoad 2,cmdLoad 3,cmdLoad 4,cmdZero]

def pmCmds (E eoff : ℕ) : List Cmd := initCmds++powerCmds 8 4 eoff E++
  powerCmds (8+20*E) 0 (eoff+E) E++mulCmds (8+40*E) (accRef 8 E) (accRef (8+20*E) E)

def esCmds (add : Bool) (E eoff : ℕ) : List Cmd := initCmds++powerCmds 8 4 eoff E++
  [if add then cmdAdd 0 (accRef 8 E) else cmdSub 0 (accRef 8 E),
   if add then cmdAdd 1 (accRef 8 E+1) else cmdSub 1 (accRef 8 E+1)]

def execute (D : FieldData) (x : Pair D) (σ : ℕ→Bool) (cs : List Cmd) : ℕ→D.Fq :=
  run D (constants D) (inputValues D x) σ 0 (fun _=>0) cs

end QuadraticSSADataRL

open QuadraticSSADataRL

namespace QuadraticFieldCellsRL

def loadOps (fuel : List ℕ) (digs : List ℕ) (r dst L : ℕ) : List Op :=
  (rangeFuel fuel r).flatMap (fun j => initConstOps fuel (dst + j * L) (digs[j]?.getD 0) L)

end QuadraticFieldCellsRL

open QuadraticFieldCellsRL

namespace QuadraticCopyWordsRL

def copyWordsOps (fuel : List ℕ) (r src dst aL bL len : ℕ) : List Op :=
  (rangeFuel fuel r).flatMap (fun j=>cnotCopyOps fuel (src+j*aL) (dst+j*bL) len)

end QuadraticCopyWordsRL

open QuadraticCopyWordsRL

namespace QuadraticSSACompilerRL

def compileCmd (fuel negF : List ℕ) (cs : List (List ℕ))
    (r w L source B nreg M K n : ℕ) (c : Cmd) : List Op :=
  let dst := B+n*(r*L)
  let scr := B+nreg*(r*L)
  let reg := fun a=>B+a*(r*L)
  if c.1=0 then loadOps fuel (cs[c.2.1]?.getD []) r dst L else
  if c.1=1 then copyWordsOps fuel r (source+c.2.1*(r*w)) dst w L w else
  if c.1=2 then fqAddOps fuel r (reg c.2.1) (reg c.2.2.1) dst scr K L else
  if c.1=3 then fqSubOps fuel r (reg c.2.1) (reg c.2.2.1) dst scr M K L else
  if c.1=4 then fqMulOps fuel negF r (reg c.2.1) (reg c.2.2.1) dst scr K L else
  if c.1=5 then muxCopyOps fuel c.2.1 (reg c.2.2.1) (reg c.2.2.2) dst (r*L) else []

def compileSeq (fuel negF : List ℕ) (cs : List (List ℕ))
    (r w L source B nreg M K : ℕ) : ℕ→List Cmd→List Op
  | _,[]=>[]
  | n,c::rest=>compileCmd fuel negF cs r w L source B nreg M K n c++
    compileSeq fuel negF cs r w L source B nreg M K (n+1) rest

end QuadraticSSACompilerRL

open QuadraticSSACompilerRL

namespace QuadraticBennettRL

def digL (D : FieldData) (x : D.Fq) : List ℕ := (List.range D.r).map (fun j=>D.digit x j)

def constLists (D : FieldData) : List (List ℕ) := (List.range 5).map (fun j=>digL D (constants D j))

def pairDigit (D : FieldData) (x : Pair D) (j : ℕ) := if j < D.r then D.digit x.1 j else D.digit x.2 (j-D.r)

def pairBits (D : FieldData) (x : Pair D) : ℕ→Bool := toInf (pairCode D x)

def computation (D : FieldData) (fuel : List ℕ) (B L source : ℕ) (prog : List Cmd) :=
  compileSeq fuel (negFList D) (constLists D) D.r D.labW L source B prog.length D.p (2^L-D.p) 0 prog

def programOps (D : FieldData) (fuel : List ℕ) (B L source dst outRef : ℕ) (prog : List Cmd) :=
  let comp := computation D fuel B L source prog
  comp++copyWordsOps fuel (2*D.r) (B+outRef*(D.r*L)) dst L D.labW D.labW++comp.reverse

def XorPair (D : FieldData) (σ : ℕ→Bool) (dst : ℕ) (x : Pair D) (k : ℕ) :=
  if dst ≤ k ∧ k < dst+2*(D.r*D.labW) then xor (σ k) (pairBits D x (k-dst)) else σ k

end QuadraticBennettRL

open QuadraticBennettRL

namespace QuadraticCircuitRL

def L (D : FieldData) := D.labW+2

def R (D : FieldData) := D.r*L D

def rw (D : FieldData) := D.r*D.labW

def Ready (D : FieldData) (N : ℕ) := max (2*R D) (max D.r (L D)) ≤ N

def pmI (D : FieldData) := 2*D.r*D.labW+(D.labW+D.labW)

def esI (D : FieldData) := 2*D.r*D.labW+D.labW

def pmB (D : FieldData) := pmI D+2*D.r*D.labW

def esB (D : FieldData) := esI D+2*D.r*D.labW

def pmProg (D : FieldData) := pmCmds D.labW (2*rw D)

def esProg (D : FieldData) (add : Bool) := esCmds add D.labW (2*rw D)

def pmRef (D : FieldData) := 15+40*D.labW

def esRef (D : FieldData) := 8+20*D.labW

def pmW (D : FieldData) := pmB D+(pmProg D).length*R D+fqMulScrW D.r (L D)

def esW (D : FieldData) := esB D+(esProg D false).length*R D+fqMulScrW D.r (L D)

def pmOps (D : FieldData) (fuel : List ℕ) := programOps D fuel (pmB D) (L D) 0 (pmI D) (pmRef D) (pmProg D)

def esStage (D : FieldData) (fuel : List ℕ) (add : Bool) :=
  programOps D fuel (esB D) (L D) (if add then esI D else 0) (if add then 0 else esI D) (esRef D) (esProg D add)

def esOps (D : FieldData) (fuel : List ℕ) :=
  esStage D fuel false++esStage D fuel true++swapRangeOps fuel 0 (esI D) (2*rw D)

def pmCircuit (D : FieldData) (N : ℕ) := compileOps (pmW D) (pmOps D (List.range N))

def esCircuit (D : FieldData) (N : ℕ) := compileOps (esW D) (esOps D (List.range N))

end QuadraticCircuitRL

open QuadraticCircuitRL

namespace QuadraticCircuitBoundsRL

def weight (D : FieldData) := (D.labW+1)*D.r*D.r*L D*L D

end QuadraticCircuitBoundsRL

open QuadraticCircuitBoundsRL


