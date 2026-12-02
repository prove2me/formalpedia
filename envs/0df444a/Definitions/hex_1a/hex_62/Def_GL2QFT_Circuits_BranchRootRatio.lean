-- Prove2me | Definitions.hex_1a.hex_62.Def_GL2QFT_Circuits_BranchRootRatio
-- name    : GL2QFT_Circuits_BranchRootRatio
-- status  : Definition
-- author  : @marozols
-- created : 2026-12-02T14:29:39.906152+00:00
-- url     : https://prove2.me/theorems/1a62a56c-aabf-59fd-aade-b2b04b8a18ab
-- title:
--   Root triples, the branch row of a root, and the registers of the root-ratio stage
-- statement:
--   Auxiliary registers and one function for the root-ratio stage of the quadratic branching map $B_\gamma$ of Definition 6.18.
--
--   Let $D$ be field data with $q = p^r$, and let $\mathbb{F}_{q^2} = \mathbb{F}_q[Y]/(F)$ be its quadratic extension. For $t \in \mathbb{F}_q$ the two roots of $X^2 - X + t$ lie in $\mathbb{F}_{q^2}$ and have sum one.
--
--   1. **Root triples.** `RootTriple D` is the set of triples $(c, t, z)$ with $c \in \{0,1\}$, $t \in \mathbb{F}_q$ and $z \in \mathbb{F}_{q^2}$ such that $z^2 - z + t = 0$, where $t$ is not the double-root parameter: $t \ne 1/4$ when $p$ is odd.
--
--   2. **The branch row of a root.** `branchRatioOf D (c, (t, z))` is the pair
--
--   $$
--   \rho(c, t, z) =
--   \begin{cases}
--   (c,\ 1), & t = 0,\\[2pt]
--   \bigl([\,z \notin \mathbb{F}_q\,],\ x/(1-x)\bigr), & t \ne 0,
--   \end{cases}
--   \qquad x = \begin{cases} z, & c = 0,\\ 1 - z, & c = 1.\end{cases}
--   $$
--
--   Its first component is the split/nonsplit flag and its second component is the ratio of the selected root $x$ to the other root $1 - x$.
--
--   3. **Rows with their parameter.** `RatioParam D` is the set of pairs $((f, \rho), t)$ with $f \in \{0,1\}$, $\rho \in \mathbb{F}_{q^2}$ and $t \in \mathbb{F}_q$ such that either $\rho = 1$ and $t = 0$, or $\rho \ne 1$ and $t\,(1+\rho)^2 = \rho$.
--
--   4. **Register layouts.** A *row* is stored as the flag bit followed by the two $\mathbb{F}_q$-coordinates of $\rho$ in the basis $1, Y$; a parameter $t$ is stored in the tagged polynomial-basis register of §6.4.1. The three layouts are `rootTripleCode` (selector, parameter, root), `ratioTripleCode` (row, parameter, root) and `ratioParamCode` (row, parameter), each the concatenation of the listed registers.
--
--   These are the intermediate registers of a circuit for the in-place map from a selector and a parameter to a branch row: a root is computed next to the parameter, the selector is replaced by the row of that root, the root is uncomputed, and the parameter is erased. If $x$ is a root with ratio $\rho = x/(1-x)$ then $t = x(1-x) = \rho/(1+\rho)^2$, which is the relation in item 3; the two roots $z, 1-z$ give the ratios $x/y, y/x$ of (151) and $z/z^q, z^q/z$ of (152).
--
--   **Formalization Note** `branchRatioOf` is a total function on $\{0,1\} \times (\mathbb{F}_q \times \mathbb{F}_{q^2})$; it is used only on root triples. The ratio is written as $(\text{if } c \text{ then } 1 - z \text{ else } z)/(\text{if } c \text{ then } z \text{ else } 1 - z)$, and the flag as the truth value of $\forall a \in \mathbb{F}_q,\ a \ne z$.
-- source:
--   Auxiliary definitions for the reduction of GL2QFT.Circuits.branchRootRatio_uniform. They formalize the ratios x/y, y/x of the roots in F_q and z/z^q, z^q/z of the roots in F_{q^2} from C. Bruinsma, P. M. Posta, J. Stokvis, D. Grinko and M. Ozols, Quantum Fourier transform toolbox, https://arxiv.org/abs/2608.28573v2, §6.5, Definition 6.18, equations (151)–(152), p. 49. The named objects are intermediate registers of a circuit and do not appear in the paper.

import Definitions.hex_fe.hex_3f.Def_GL2QFT_Circuits_Leaves

set_option autoImplicit false

noncomputable section

open Classical

namespace GL2QFT
namespace Circuits

open GL2QFT QAlgorithms

/-- A selector bit `c`, a parameter `t ∈ F_q` other than the double-root parameter `1/4`, and a
root `z ∈ F_{q²}` of `X² − X + t`. -/
abbrev RootTriple (D : FieldData) : Type :=
  {x : Bool × (D.Fq × D.Fq2) //
    x.2.2 ^ 2 - x.2.2 + algebraMap D.Fq D.Fq2 x.2.1 = 0 ∧
    ¬ (ringChar D.Fq ≠ 2 ∧ x.2.1 = (4 : D.Fq)⁻¹)}

/-- The branch row selected by `c` from a root `z` of `X² − X + t`, as a function of `(c, (t, z))`.
For `t = 0` it is the row `(c, 1)`. Otherwise it is the flag "`z ∉ F_q`" (the nonsplit branch)
together with the ratio `x / (1 − x)` of the root `x = z` for `c = 0`, or `x = 1 − z` for
`c = 1`. -/
def branchRatioOf (D : FieldData) (x : Bool × (D.Fq × D.Fq2)) : Bool × D.Fq2 :=
  if x.2.1 = 0 then (x.1, 1)
  else (decide (∀ a : D.Fq, algebraMap D.Fq D.Fq2 a ≠ x.2.2),
    (if x.1 then 1 - x.2.2 else x.2.2) / (if x.1 then x.2.2 else 1 - x.2.2))

/-- A branch row `(flag, ρ)` together with its parameter `t ∈ F_q`: `t = 0` when `ρ = 1`, and
`t (1 + ρ)² = ρ` otherwise. -/
abbrev RatioParam (D : FieldData) : Type :=
  {p : (Bool × D.Fq2) × D.Fq //
    (p.1.2 = 1 ∧ p.2 = 0) ∨
    (p.1.2 ≠ 1 ∧ algebraMap D.Fq D.Fq2 p.2 * (1 + p.1.2) ^ 2 = p.1.2)}

/-- Register layout `selector | tagged parameter | root`. -/
abbrev rootTripleCode (D : FieldData) :
    Bool × (D.Fq × D.Fq2) → Qubits (1 + ((D.r + 1) * D.labW + 2 * D.r * D.labW)) :=
  appendCode (fun (c : Bool) (_ : Fin 1) => c)
    (appendCode (fun t : D.Fq => D.tagCode (.inl t)) (fq2Code D))

/-- Register layout `branch row | tagged parameter | root`. -/
abbrev ratioTripleCode (D : FieldData) :
    (Bool × D.Fq2) × (D.Fq × D.Fq2) →
      Qubits ((1 + 2 * D.r * D.labW) + ((D.r + 1) * D.labW + 2 * D.r * D.labW)) :=
  appendCode (boolAppCode (fq2Code D))
    (appendCode (fun t : D.Fq => D.tagCode (.inl t)) (fq2Code D))

/-- Register layout `branch row | tagged parameter`. -/
abbrev ratioParamCode (D : FieldData) :
    (Bool × D.Fq2) × D.Fq → Qubits ((1 + 2 * D.r * D.labW) + (D.r + 1) * D.labW) :=
  appendCode (boolAppCode (fq2Code D)) (fun t : D.Fq => D.tagCode (.inl t))

end Circuits
end GL2QFT


