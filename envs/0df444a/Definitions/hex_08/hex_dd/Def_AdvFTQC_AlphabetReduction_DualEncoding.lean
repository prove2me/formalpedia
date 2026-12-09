-- Prove2me | Definitions.hex_08.hex_dd.Def_AdvFTQC_AlphabetReduction_DualEncoding
-- name    : AdvFTQC_AlphabetReduction_DualEncoding
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T09:00:07.311789+00:00
-- url     : https://prove2.me/theorems/08ddcba5-28f2-517f-8de4-a52c0d490fb1
-- title:
--   Dualization $C^\perp=(C_Z,C_X)$ of a CSS subsystem code and dual encoding maps (Definition 5.9)
-- statement:
--   Let $C=(C_X,C_Z)$ be a CSS subsystem code on the qudits $V$ with CSS encoding map $\mathrm{Enc}:\mathbb F_q^k\oplus\mathbb F_q^{k'}\xrightarrow{\sim}(C_Z+C_X^\perp)/(C_Z\cap C_X^\perp)$.
--   * The **dualization** of $C$ is $C^\perp:=(C_Z,C_X)$.
--   * An encoding map $\mathrm{Enc}':\mathbb F_q^k\oplus\mathbb F_q^{k'}\xrightarrow{\sim}(C_X+C_Z^\perp)/(C_X\cap C_Z^\perp)$ for $C^\perp$ is **dual** to $\mathrm{Enc}$ if $\mathrm{Enc}(x)\cdot\mathrm{Enc}'(x')=x\cdot x'$ for all $x,x'\in\mathbb F_q^{k+k'}$ (Equation (33)). Here, for subspaces $A^\perp\subseteq B$, the product of cosets $(a+B^\perp)\cdot(b+A^\perp)=a\cdot b$ is well defined.
--
--   **Formalization Note** Encoding maps are stored through linear lifts into $\mathbb F_q^V$, as in `EncodedCode`. For CSS encoding maps the lifts take values in $C_Z+C_X^\perp$ and $C_X+C_Z^\perp$, so Equation (33) is the dot product of the lifts and does not depend on the lifts chosen. "An encoding map for $C^\perp$" is read as a CSS encoding map (Definition 3.10), with the same logical and gauge registers $K,K'$ as $\mathrm{Enc}$. `IsDualEncoding D D'` also records that $\mathrm{Enc}$ is a CSS encoding map of $C$, the standing assumption of Definition 5.9.
--
--   This definition item repeats `AdvFTQC.CodeSwitching.DualEncoding` of mission IV (a draft) declaration for declaration, under the same short names, because drafts cannot import drafts; the consolidation step is expected to merge the copies.
--
--   Mission VI copy: this definition item repeats `AdvFTQC.LargeAlphabet.DualEncoding` of mission V (a draft) declaration for declaration, under the same short names, because drafts cannot import drafts; the consolidation step is expected to merge the copies.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Definition 5.9 and Equation (33), p. 55

import Mathlib
import Definitions.hex_c2.hex_e3.Def_AdvFTQC_AlphabetReduction_Codes

open scoped BigOperators Matrix

namespace AdvFTQC.AlphabetReduction

/-!
# Dualization of a CSS subsystem code and dual encoding maps

Mission VI copy: this module repeats `AdvFTQC.LargeAlphabet` (`Definitions.Def_AdvFTQC_LargeAlphabet_DualEncoding`,
mission V) declaration for declaration, under the same short names: mission V is a draft and
drafts cannot import drafts.

This module repeats `AdvFTQC.CodeSwitching` (`Definitions.Def_AdvFTQC_CodeSwitching_DualEncoding`, mission IV)
declaration for declaration, under the same short names: mission IV is a draft and drafts cannot
import drafts.

N. P. Breuckmann, L. Golowich, U. Vazirani, *Fault-Tolerant Quantum Computation with Adversarial
Errors*, arXiv:2608.16857v2, Definition 5.9 and Equation (33) (p. 55).

**Formalization Note.**
* The dualization of `C = (C_X, C_Z)` is `C^⊥ = (C_Z, C_X)` (the two classical codes swapped).
* As in `EncodedCode`, an encoding map is stored through a linear lift `enc` into `F^V`; the
  encoding map is `x ↦ enc x + (C_Z ∩ C_X^⊥)`. For CSS encoding maps `Enc` of `C` and `Enc'` of
  `C^⊥`, the lifts take values in `C_Z + C_X^⊥` and `C_X + C_Z^⊥`, and the product
  `(a + B^⊥) · (b + A^⊥) = a · b` of p. 55 (`A = C_Z + C_X^⊥`, `B = C_X + C_Z^⊥`) is the dot product
  of the lifts, independent of the lifts chosen. Equation (33) is therefore stated on the lifts.
* "`Enc'` an encoding map for `C^⊥`" (Definition 5.9) is read as a CSS encoding map of `C^⊥`
  (Definition 3.10 is the paper's only notion of encoding map, and Lemma 5.11 uses `Enc^⊥` in a
  decorated code, which requires one). The logical and gauge registers `K`, `K'` of `Enc'` are
  those of `Enc` (Definition 5.9 writes `F^k ⊕ F^{k'}` for both).
* `IsDualEncoding D D'` includes that `Enc` is a CSS encoding map of `C` (the standing assumption
  of Definition 5.9).
-/

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The **dualization** `C^⊥ := (C_Z, C_X)` of a CSS subsystem code `C = (C_X, C_Z)`
(Definition 5.9, p. 55). -/
def CSSCode.dualization (C : CSSCode F V) : CSSCode F V := ⟨C.CZ, C.CX⟩

variable {K K' : Type} [Fintype K] [DecidableEq K] [Fintype K'] [DecidableEq K']

/-- **Dual encoding maps** (Definition 5.9, Equation (33), p. 55). For a CSS subsystem code `C`
with CSS encoding map `Enc : F^{K ⊕ K'} → (C_Z + C_X^⊥)/(C_Z ∩ C_X^⊥)` (the encoded code `D`), the
encoded code `D'` is the dualization `C^⊥` with an encoding map
`Enc' : F^{K ⊕ K'} → (C_X + C_Z^⊥)/(C_X ∩ C_Z^⊥)` dual to `Enc`:
`Enc(x) · Enc'(x') = x · x'` for all `x, x' ∈ F^{K ⊕ K'}`. -/
def IsDualEncoding (D D' : EncodedCode F V K K') : Prop :=
  D.IsCSSEncoding ∧ D'.toCSSCode = D.toCSSCode.dualization ∧ D'.IsCSSEncoding ∧
    ∀ x x' : (K ⊕ K') → F, D.enc x ⬝ᵥ D'.enc x' = x ⬝ᵥ x'

end AdvFTQC.AlphabetReduction


