-- Prove2me | Definitions.hex_5e.hex_bc.Def_AdvFTQC_HomProduct_CSSCodes
-- name    : AdvFTQC_HomProduct_CSSCodes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T07:25:42.7707+00:00
-- url     : https://prove2.me/theorems/5ebcf638-f610-57bb-acf1-d8ebde6910c7
-- title:
--   Linear codes, duals, tensor products and CSS subsystem codes — dimension, $d_X$, $d_Z$, non-subsystem codes, subsystem products (Definitions 3.1 and 3.8)
-- statement:
--   Definitions 3.1 and 3.8 of Breuckmann, Golowich and Vazirani, *Fault-Tolerant Quantum Computation with Adversarial Errors* (arXiv:2608.16857v2, pp. 18–22), as used in Appendix A.
--
--   Let $F$ be a field (the paper's $\mathbb F_q$) and $N$ a finite coordinate set. A classical code is a subspace $C\subseteq F^N$.
--
--   - **Dual.** $C^\perp=\{x\in F^N : x\cdot c=0\ \text{for all}\ c\in C\}$ with $x\cdot y=\sum_ix_iy_i$.
--   - **Tensor product.** For codes $C_i\subseteq F^{N_i}$ indexed by a finite set, $\bigotimes_iC_i=\operatorname{span}\{\bigotimes_ic_i : c_i\in C_i\}\subseteq F^{\prod_iN_i}$, where $(\bigotimes_ic_i)(x)=\prod_ic_i(x_i)$.
--   - **CSS subsystem code.** A pair $C=(C_X,C_Z)$ of codes in $F^N$. Its dimension is $k=\dim(C_Z+C_X^\perp)-\dim C_X^\perp$. Its X-distance is $d_X=\min\{|c| : c\in(C_X+C_Z^\perp)\setminus C_Z^\perp\}$ and its Z-distance is $d_Z=\min\{|c| : c\in(C_Z+C_X^\perp)\setminus C_X^\perp\}$, with $|c|$ the Hamming weight; both take values in $\mathbb N\cup\{\infty\}$, and the minimum over the empty set is $\infty$. The distance is $d=\min\{d_X,d_Z\}$.
--   - **Non-subsystem code.** $C$ is a CSS non-subsystem code if $C_X^\perp\subseteq C_Z$.
--   - **Logical quotients.** $C_Z/C_X^\perp$ and $C_X/C_Z^\perp$, formed as the quotients of $C_Z$ by $C_X^\perp\cap C_Z$ and of $C_X$ by $C_Z^\perp\cap C_X$ (for a non-subsystem code these intersections are $C_X^\perp$ and $C_Z^\perp$).
--   - **Subsystem product.** For CSS codes $C^i$ with coordinate sets $N_i$, $\bigotimes_iC^i=(\bigotimes_iC^i_X,\bigotimes_iC^i_Z)$, a code with coordinate set $\prod_iN_i$.
--
--   Mission II drafts the same notions in `AdvFTQC.Codes`; as that mission is not yet published, this mission keeps its own copy.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Definitions 3.1 and 3.8, pp. 18–22

import Mathlib
import Definitions.hex_63.hex_78.Def_AdvFTQC_Codes_LinearCode

namespace AdvFTQC.HomProduct

/-!
Definitions 3.1 and 3.8 (arXiv:2608.16857v2, pp. 18–22), restated for Appendix A: classical
linear codes, their duals and tensor products, and quantum CSS subsystem codes with their
dimension, X- and Z-distances, non-subsystem codes and subsystem products.

(Mission II drafts the same notions in `AdvFTQC.Codes`; drafts cannot import drafts, so this
mission keeps its own copy.)

A classical code over a field `F` (the paper's `𝔽_q`) with coordinate set a finite type `N`
(the paper's `[n]`, or a product `[n₁] × ⋯ × [n_u]`) is a subspace of `N → F`.
-/

variable {F : Type*} [Field F]

/-- Definition 3.8: a quantum CSS subsystem code over `F` with coordinate set `N` is a pair
`C = (C_X, C_Z)` of classical codes `C_X, C_Z ⊆ F^N`. -/
structure CSSCode (F : Type*) [Field F] (N : Type*) where
  /-- the code `C_X` -/
  CX : Submodule F (N → F)
  /-- the code `C_Z` -/
  CZ : Submodule F (N → F)

namespace CSSCode

variable {N : Type*} [Fintype N]

/-- Definition 3.8: the dimension `k = dim(C_Z + C_X^⊥) − dim(C_X^⊥)`. The subtraction in `ℕ`
is not truncated, as `C_X^⊥ ⊆ C_Z + C_X^⊥`. -/
noncomputable def dimension (C : CSSCode F N) : ℕ :=
  Module.finrank F ↥(C.CZ ⊔ AdvFTQC.Codes.dual C.CX) - Module.finrank F ↥(AdvFTQC.Codes.dual C.CX)

/-- Definition 3.8: the X-distance `d_X = min_{c ∈ (C_X + C_Z^⊥) ∖ C_Z^⊥} |c|`, with `|c|` the
Hamming weight, valued in `ℕ∞` (the minimum over the empty set is `⊤ = ∞`). -/
noncomputable def xDistance [DecidableEq F] (C : CSSCode F N) : ℕ∞ :=
  ⨅ c ∈ C.CX ⊔ AdvFTQC.Codes.dual C.CZ, ⨅ (_ : c ∉ AdvFTQC.Codes.dual C.CZ), (hammingNorm c : ℕ∞)

/-- Definition 3.8: the Z-distance `d_Z = min_{c ∈ (C_Z + C_X^⊥) ∖ C_X^⊥} |c|`, in `ℕ∞`. -/
noncomputable def zDistance [DecidableEq F] (C : CSSCode F N) : ℕ∞ :=
  ⨅ c ∈ C.CZ ⊔ AdvFTQC.Codes.dual C.CX, ⨅ (_ : c ∉ AdvFTQC.Codes.dual C.CX), (hammingNorm c : ℕ∞)

/-- Definition 3.8: the distance `d = min {d_X, d_Z}`. -/
noncomputable def distance [DecidableEq F] (C : CSSCode F N) : ℕ∞ :=
  min C.xDistance C.zDistance

/-- Definition 3.8: `C` is a quantum CSS non-subsystem code if `C_X^⊥ ⊆ C_Z`. -/
def IsNonSubsystem (C : CSSCode F N) : Prop :=
  AdvFTQC.Codes.dual C.CX ≤ C.CZ

/-- The quotient `C_Z / C_X^⊥` (the logical space of a non-subsystem code), formed as the
quotient of `C_Z` by `C_X^⊥ ∩ C_Z` (which is `C_X^⊥` for a non-subsystem code). -/
abbrev LogicalZ (C : CSSCode F N) : Type _ :=
  ↥C.CZ ⧸ (AdvFTQC.Codes.dual C.CX).comap C.CZ.subtype

/-- The quotient `C_X / C_Z^⊥`, formed as the quotient of `C_X` by `C_Z^⊥ ∩ C_X`. -/
abbrev LogicalX (C : CSSCode F N) : Type _ :=
  ↥C.CX ⧸ (AdvFTQC.Codes.dual C.CZ).comap C.CX.subtype

/-- Definition 3.8: the subsystem product `⊗ᵢ Cⁱ = (⊗ᵢ Cⁱ_X, ⊗ᵢ Cⁱ_Z)` of codes `Cⁱ` with
coordinate sets `Nᵢ`, a code with coordinate set `∏ᵢ Nᵢ`. The index type `ι` plays the role
of `[u]`. -/
def subsystemProduct {ι : Type*} [Fintype ι] {Nᵢ : ι → Type*} (C : ∀ i, CSSCode F (Nᵢ i)) :
    CSSCode F (∀ i, Nᵢ i) where
  CX := AdvFTQC.Codes.tensorCode fun i => (C i).CX
  CZ := AdvFTQC.Codes.tensorCode fun i => (C i).CZ

end CSSCode

end AdvFTQC.HomProduct


