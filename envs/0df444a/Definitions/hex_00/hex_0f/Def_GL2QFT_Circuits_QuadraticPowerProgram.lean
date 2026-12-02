-- Prove2me | Definitions.hex_00.hex_0f.Def_GL2QFT_Circuits_QuadraticPowerProgram
-- name    : GL2QFT_Circuits_QuadraticPowerProgram
-- status  : Definition
-- author  : @marozols
-- created : 2026-12-02T12:51:13.723163+00:00
-- url     : https://prove2.me/theorems/000f1670-4f7a-514a-ba07-84cb51d2b927
-- title:
--   Base-field program for quadratic-extension powers and products
-- statement:
--   Fix a quadratic field model $\mathbb F_q[\tau]$ with $\tau^2+u\tau+v=0$. Represent $a+b\tau$ by $(a,b)\in\mathbb F_q^2$. Multiplication is the base-field program
--   $$ (a,b)(c,d)=(ac-vbd,\ ad+bc-ubd). $$
--   A binary-power state contains a current square and a partial product, initially $(x,1)$. At bit position $j$, the square is squared and the partial product is multiplied by it precisely when the exponent's bit $j$ is set. The program performs $L=\lceil\log_2(q^2)\rceil$ steps. It defines the coordinate versions of $(z,s,t)\mapsto((z,s,t),h^sz^t)$ and $(z,e)\mapsto(z-h^e,e)$, with the original input/output register codes expressed as packed coefficient words. All arithmetic in these programs takes place in the base field; their parameters are coefficients from the supplied field-data description.
-- source:
--   Derived implementation of GL2QFT.Circuits.fq2_powMul_and_exp_uniform in the Quantum Fourier transform toolbox mission; polynomial-basis quadratic field model and binary square-and-multiply.

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms

namespace GL2QFT.Circuits.QuadraticPowerProgram

abbrev Pair (D : FieldData) := D.Fq×D.Fq

def eval (D : FieldData) (x : Pair D) : D.Fq2 :=
  algebraMap D.Fq D.Fq2 x.1+algebraMap D.Fq D.Fq2 x.2*AdjoinRoot.root D.F

def coords (D : FieldData) (z : D.Fq2) : Pair D :=
  let p:=AdjoinRoot.modByMonicHom D.F_monic z
  (p.coeff 0,p.coeff 1)

def one (D : FieldData) : Pair D := (1,0)

def mul (D : FieldData) (x y : Pair D) : Pair D :=
  (x.1*y.1-D.F.coeff 0*(x.2*y.2),
    x.1*y.2+x.2*y.1-D.F.coeff 1*(x.2*y.2))

def sub (D : FieldData) (x y : Pair D) : Pair D := (x.1-y.1,x.2-y.2)

/-- The state consists of the next square and the partial product. -/
def states (D : FieldData) (x : Pair D) (n : ℕ) : ℕ→Pair D×Pair D
  | 0=>(x,one D)
  | m+1=>
    let st:=states D x n m
    (mul D st.1 st.1,if n.testBit m then mul D st.2 st.1 else st.2)

def power (D : FieldData) (x : Pair D) (n : ℕ) := (states D x n D.labW).2

def pairCode (D : FieldData) (x : Pair D) : Qubits (2*D.r*D.labW) :=
  packNat (2*D.r) D.labW fun i=>
    if i.val < D.r then D.digit x.1 i.val else D.digit x.2 (i.val-D.r)

abbrev PMNative (D : FieldData) := D.Fq2×(D.Lab2×D.Lab2)
abbrev ESNative (D : FieldData) := D.Fq2×D.Lab2
abbrev PMInput (D : FieldData) := Pair D×(D.Lab2×D.Lab2)
abbrev ESInput (D : FieldData) := Pair D×D.Lab2

def pm (D : FieldData) (x : PMInput D) : PMInput D×Pair D :=
  (x,mul D (power D (coords D D.h) x.2.1.val) (power D x.1 x.2.2.val))

def es (D : FieldData) (x : ESInput D) : ESInput D :=
  (sub D x.1 (power D (coords D D.h) x.2.val),x.2)

def pmNative (D : FieldData) (x : PMNative D) : PMNative D×D.Fq2 :=
  (x,D.h^x.2.1.val*x.1^x.2.2.val)

def esNative (D : FieldData) (x : ESNative D) : ESNative D :=
  (x.1-D.h^x.2.val,x.2)

def pmCoords (D : FieldData) (x : PMNative D) : PMInput D := (coords D x.1,x.2)
def esCoords (D : FieldData) (x : ESNative D) : ESInput D := (coords D x.1,x.2)
def pmOutCoords (D : FieldData) (y : PMNative D×D.Fq2) : PMInput D×Pair D :=
  (pmCoords D y.1,coords D y.2)

def pmInCode (D : FieldData) :=
  appendCode (pairCode D)
    (appendCode (zmodCode D.labW (D.q^2-1)) (zmodCode D.labW (D.q^2-1)))

def pmOutCode (D : FieldData) := appendCode (pmInCode D) (pairCode D)

def esCode (D : FieldData) := appendCode (pairCode D) (zmodCode D.labW (D.q^2-1))

end GL2QFT.Circuits.QuadraticPowerProgram


