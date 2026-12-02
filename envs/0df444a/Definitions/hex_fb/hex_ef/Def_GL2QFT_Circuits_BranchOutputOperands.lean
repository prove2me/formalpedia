-- Prove2me | Definitions.hex_fb.hex_ef.Def_GL2QFT_Circuits_BranchOutputOperands
-- name    : GL2QFT_Circuits_BranchOutputOperands
-- status  : Definition
-- author  : @marozols
-- created : 2026-12-02T08:59:23.540504+00:00
-- url     : https://prove2.me/theorems/fbef8430-9f4c-513f-9c3e-023522f7e7e9
-- title:
--   Field arguments and register codes for the output phases of quadratic branching
-- statement:
--   Fix field data $D$ and write $E=\mathbb F_{q^2}$. A branch label $b=(\tau,r)$ is split when $\tau=\mathrm{sp}$ and $r$ is a nonzero base-field element, and nonsplit when $\tau=\mathrm{ns}$ and $r\in E^*$ has norm one. Set both scalar arguments to one at $r=\pm1$. On the remaining rows define
--   $$
--   s(b)=\begin{cases}(1+r)^{-1}&\tau=\mathrm{sp},\\1&\tau=\mathrm{ns},\end{cases}
--   \qquad
--   n(b)=\begin{cases}1&\tau=\mathrm{sp},\\r/(1+r)&\tau=\mathrm{ns}.\end{cases}
--   $$
--   On a split row, $r$ in the first formula means the base-field preimage; the constant coefficient in the polynomial basis recovers it. The two arguments are nonzero on this branch domain.
--
--   The independent character-argument space consists of $(\alpha,a;\lambda,z)$ with $a\in\mathbb F_q^*$ and $z\in E^*$. Its phase function is
--   $$
--   C_D(\alpha,a;\lambda,z)=\chi_\alpha(a)\theta_\lambda(z).
--   $$
--   The argument preparation map retains $(\gamma,b)$ and appends $(\gamma,s(b);\widetilde\gamma,n(b))$, where $\widetilde\gamma$ is the prescribed extension label. Register codes use binary character exponents and polynomial-basis field elements. They provide a common interface for reversible argument preparation and character-phase evaluation.
--
--   **Formalization Note.** A total conversion from field elements to units replaces zero by one. The reduction proves that this replacement is never used for the scalar arguments on the valid branch domain.
-- source:
--   C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko, M. Ozols, Quantum Fourier transform toolbox, https://arxiv.org/html/2608.28573v2, §6.4.1, Lemma 6.8 and (108); §6.5.1, Definition 6.17 and (136)–(137); §6.5.3, Lemma 6.29. The mission uses the earlier numbering Definition 6.18, (151)–(152).

import Definitions.hex_83.hex_ea.Def_GL2QFT_Circuits_BranchPhases

set_option autoImplicit false
noncomputable section
open Classical GL2QFT GL2QFT.Circuits QAlgorithms
open GL2QFT.Supplement.AGammaGates

namespace GL2QFT.Circuits.BranchOutputOperands

/-- Total conversion to a unit; the zero input is replaced by one. -/
def unitOrOne {K : Type*} [Field K] (x : K) : Kˣ :=
  if h : x = 0 then 1 else Units.mk0 x h

/-- Independent base-field and extension-field character arguments. -/
abbrev CharArgs (D : FieldData) := (D.Lab × D.Fqˣ) × (D.Lab2 × D.Fq2ˣ)

def charCode (D : FieldData) :=
  appendCode
    (appendCode (zmodCode D.labW (D.q - 1))
      (fun a : D.Fqˣ => D.tagCode (.inl (a : D.Fq))))
    (appendCode (zmodCode D.labW (D.q ^ 2 - 1))
      (fun z : D.Fq2ˣ => fq2Code D (z : D.Fq2)))

def charPhase (D : FieldData) (a : CharArgs D) : ℂ :=
  D.chi a.1.1 (a.1.2 : D.Fq) * D.theta a.2.1 (a.2.2 : D.Fq2)

/-- The split character argument, with inactive and exceptional rows set to one. -/
def splitScalar (D : FieldData) (b : BranchSrc D) : D.Fq :=
  if b.val.2 = 1 ∨ b.val.2 = -1 then 1 else
    if b.val.1 then 1 else
      (1 + ((AdjoinRoot.modByMonicHom D.F_monic) b.val.2).coeff 0)⁻¹

/-- The nonsplit character argument, with inactive and exceptional rows set to one. -/
def nonsplitScalar (D : FieldData) (b : BranchSrc D) : D.Fq2 :=
  if b.val.2 = 1 ∨ b.val.2 = -1 then 1 else
    if b.val.1 then b.val.2 / (1 + b.val.2) else 1

/-- Preserve the ratio register while appending both character arguments. -/
def view (D : FieldData) (x : D.Lab × BranchSrc D) :
    (D.Lab × BranchSrc D) × CharArgs D :=
  (x, ((x.1, unitOrOne (splitScalar D x.2)),
    (theta0Lab D x.1, unitOrOne (nonsplitScalar D x.2))))

def framedCode (D : FieldData) := appendCode (gammaFq2BranchCode D) (charCode D)

def code (D : FieldData) (x : D.Lab × BranchSrc D) := framedCode D (view D x)

end GL2QFT.Circuits.BranchOutputOperands


