-- Prove2me | Definitions.hex_98.hex_2a.Def_AdvFTQC_Codes_CSSSubsystemCode
-- name    : AdvFTQC_Codes_CSSSubsystemCode
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T07:25:35.420118+00:00
-- url     : https://prove2.me/theorems/982a0f3c-f9d7-55f1-b8a2-b88a8443b3a5
-- title:
--   CSS subsystem codes, dimension, X- and Z-distance, non-subsystem codes and subsystem products (Definition 3.8)
-- statement:
--   Definition 3.8 of arXiv:2608.16857v2 (pp. 21–22).
--
--   A quantum CSS subsystem code over a field $F$ (the paper's $\mathbb F_q$) with coordinate set $N$ (the paper's $[n]$) is a pair $C=(C_X,C_Z)$ of classical linear codes $C_X,C_Z\subseteq F^N$.
--
--   - Its **dimension** is $k=\dim(C_Z+C_X^\perp)-\dim(C_X^\perp)$.
--   - Its **X-distance** is $d_X=\min_{c\in(C_X+C_Z^\perp)\setminus C_Z^\perp}|c|$.
--   - Its **Z-distance** is $d_Z=\min_{c\in(C_Z+C_X^\perp)\setminus C_X^\perp}|c|$.
--   - Its **distance** is $d=\min\{d_X,d_Z\}$.
--
--   Distances take values in $\mathbb N\cup\{\infty\}$, and a minimum over the empty set is $\infty$. The code is a **non-subsystem** code if $C_X^\perp\subseteq C_Z$. The **subsystem product** of codes $C^i=(C^i_X,C^i_Z)$, indexed by a finite set (the paper's $[u]$), with coordinate sets $N_i$ is $\bigotimes_iC^i=(\bigotimes_iC^i_X,\bigotimes_iC^i_Z)$, a code with coordinate set $\prod_iN_i$. The paper forms subsystem products of non-subsystem codes, and that condition is stated where it is used.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Definition 3.8, pp. 21–22

import Mathlib
import Definitions.hex_63.hex_78.Def_AdvFTQC_Codes_LinearCode

namespace AdvFTQC.Codes

/-!
Definition 3.8 (arXiv:2608.16857v2, pp. 21–22): CSS subsystem codes, their dimension and
X- and Z-distances, non-subsystem codes, and subsystem products.

Coordinates are indexed by a finite type `N` (the paper's `[n]`).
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

/-- Definition 3.8: the dimension `k = dim(C_Z + C_X^⊥) − dim(C_X^⊥)` (the subtraction is not
truncated, as `C_X^⊥ ⊆ C_Z + C_X^⊥`). -/
noncomputable def dimension (C : CSSCode F N) : ℕ :=
  Module.finrank F ↥(C.CZ ⊔ dual C.CX) - Module.finrank F ↥(dual C.CX)

/-- Definition 3.8: the X-distance `d_X = min_{c ∈ (C_X + C_Z^⊥) ∖ C_Z^⊥} |c|`, in `ℕ∞`
(the minimum over the empty set is `⊤ = ∞`). -/
noncomputable def xDistance [DecidableEq F] (C : CSSCode F N) : ℕ∞ :=
  ⨅ c ∈ C.CX ⊔ dual C.CZ, ⨅ (_ : c ∉ dual C.CZ), (hammingNorm c : ℕ∞)

/-- Definition 3.8: the Z-distance `d_Z = min_{c ∈ (C_Z + C_X^⊥) ∖ C_X^⊥} |c|`, in `ℕ∞`. -/
noncomputable def zDistance [DecidableEq F] (C : CSSCode F N) : ℕ∞ :=
  ⨅ c ∈ C.CZ ⊔ dual C.CX, ⨅ (_ : c ∉ dual C.CX), (hammingNorm c : ℕ∞)

/-- Definition 3.8: the distance `d = min {d_X, d_Z}`. -/
noncomputable def distance [DecidableEq F] (C : CSSCode F N) : ℕ∞ :=
  min C.xDistance C.zDistance

/-- Definition 3.8: `C` is a quantum CSS non-subsystem code if `C_X^⊥ ⊆ C_Z`. -/
def IsNonSubsystem (C : CSSCode F N) : Prop :=
  dual C.CX ≤ C.CZ

/-- Definition 3.8: the subsystem product `⊗ᵢ Cⁱ = (⊗ᵢ Cⁱ_X, ⊗ᵢ Cⁱ_Z)` of codes `Cⁱ` with
coordinate sets `Nᵢ` (the paper's `[nᵢ]`), a code with coordinate set `∏ᵢ Nᵢ`. The index type
`ι` plays the role of `[u]`. (The paper forms it from non-subsystem codes; that condition is
stated where it is used.) -/
def subsystemProduct {ι : Type*} [Fintype ι] {Nᵢ : ι → Type*} (C : ∀ i, CSSCode F (Nᵢ i)) :
    CSSCode F (∀ i, Nᵢ i) where
  CX := tensorCode fun i => (C i).CX
  CZ := tensorCode fun i => (C i).CZ

end CSSCode

end AdvFTQC.Codes


