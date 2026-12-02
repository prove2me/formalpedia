-- Prove2me | Definitions.hex_e8.hex_90.Def_GL2QFT_Circuits_BranchOutputProgram
-- name    : GL2QFT_Circuits_BranchOutputProgram
-- status  : Definition
-- author  : @marozols
-- created : 2026-12-02T10:37:29.725595+00:00
-- url     : https://prove2.me/theorems/e89084b5-601b-562b-bd9c-dfb4f2a9a2ac
-- title:
--   Base-field coordinate program for the quadratic branching arguments
-- statement:
--   Write the quadratic field model as $E=\mathbb F_q[\tau]/(\tau^2+u\tau+v)$. For input $(\gamma,\beta,a,b)$, the Boolean $\beta$ selects the nonsplit branch and $a+b\tau$ is the ratio in polynomial coordinates. Define
--   $$
--   c=1+a,\qquad \Delta=c^2-ucb+vb^2,\qquad d=\Delta^{q-2},
--   $$
--   $$
--   s=c^{q-2},\qquad n_0=1-(c-ub)d,\qquad n_1=bd.
--   $$
--   The selected output field arguments are
--   $$
--   (S,(N_0,N_1))=\begin{cases}
--   (1,(1,0)),&(a,b)=(1,0)\text{ or }(-1,0),\\
--   (1,(n_0,n_1)),&\beta=\mathrm{true}\text{ away from those pairs},\\
--   (s,(1,0)),&\beta=\mathrm{false}\text{ away from those pairs}.
--   \end{cases}
--   $$
--   The input code stores the exponent label, the Boolean branch bit, and both base-field coefficient words. The output code retains that input and appends the character-argument registers $(\gamma,S)$ and $(\widetilde\gamma,N_0+N_1\tau)$, with the prescribed lift of the exponent label. These definitions specify codes for the coefficient words directly, so every arithmetic operation appearing in the program is an operation in $\mathbb F_q$.
--
--   The coordinate map extracts $a$ and $b$ from the mission's quadratic ratio register. For $q>2$, the subsequent correctness theorem identifies the output code on every valid branch ratio with the existing argument-preparation target.
--
--   **Formalization Note.** This is an explicit coordinate implementation derived from the paper's ratio phases. Its circuit implementation and its agreement with the mission's field operations are separate theorem statements.
-- source:
--   C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko, M. Ozols, Quantum Fourier transform toolbox, https://arxiv.org/html/2608.28573v2, §6, polynomial-basis field models; §6.5.1, Definition 6.17, equations (136)–(137); §6.5.3, Lemma 6.29. The coefficient recipe is a derived implementation of the specified ratios, obtained from the quadratic defining-polynomial relation, rather than a separately numbered formula in the paper.

import Definitions.hex_fb.hex_ef.Def_GL2QFT_Circuits_BranchOutputOperands

set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms
open GL2QFT.Supplement.AGammaGates

namespace GL2QFT.Circuits.BranchOutputProgram

abbrev Input (D : FieldData) := D.Lab × (Bool × (D.Fq × D.Fq))

def quadraticEval (D : FieldData) (a b : D.Fq) : D.Fq2 :=
  algebraMap D.Fq D.Fq2 a + algebraMap D.Fq D.Fq2 b * AdjoinRoot.root D.F

def denominator (D : FieldData) (c b : D.Fq) : D.Fq :=
  c*c - D.F.coeff 1*c*b + D.F.coeff 0*b*b

/-- Base-field powering is used for both reciprocal computations. -/
def values (D : FieldData) (x : Input D) : D.Fq × (D.Fq × D.Fq) :=
  let a := x.2.2.1
  let b := x.2.2.2
  let exceptional := (a=1 ∧ b=0) ∨ (a=-1 ∧ b=0)
  let c := 1+a
  let d := denominator D c b ^ (D.q-2)
  if exceptional then (1,(1,0)) else
    if x.2.1 then (1,(1-(c-D.F.coeff 1*b)*d,b*d))
    else (c^(D.q-2),(1,0))

def fieldPairCode (D : FieldData) (p : D.Fq × D.Fq) : Qubits (2*D.r*D.labW) :=
  packNat (2*D.r) D.labW fun i =>
    if i.val < D.r then D.digit p.1 i.val else D.digit p.2 (i.val-D.r)

def inputCode (D : FieldData) :=
  appendCode (fun γ : D.Lab => packNat 1 D.labW ![γ.val])
    (boolAppCode (fieldPairCode D))

def outputCode (D : FieldData) (x : Input D) :=
  appendCode (inputCode D)
    (appendCode
      (appendCode (zmodCode D.labW (D.q-1)) (fun a : D.Fq => D.tagCode (.inl a)))
      (appendCode (zmodCode D.labW (D.q^2-1)) (fieldPairCode D)))
    (x,((x.1,(values D x).1),(theta0Lab D x.1,(values D x).2)))

def coordinates (D : FieldData) (x : D.Lab × BranchSrc D) : Input D :=
  let p := (AdjoinRoot.modByMonicHom D.F_monic) x.2.val.2
  (x.1,(x.2.val.1,(p.coeff 0,p.coeff 1)))

end GL2QFT.Circuits.BranchOutputProgram


