-- Prove2me | Definitions.hex_5c.hex_3c.Def_AdvFTQC_AlphabetReduction_RestrictedCode
-- name    : AdvFTQC_AlphabetReduction_RestrictedCode
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-09T09:00:06.876237+00:00
-- url     : https://prove2.me/theorems/5c3c3616-ffcc-57e9-b506-d2d8dc563326
-- title:
--   The codes $C(q,u,n,k,K)=C|_K=(C_X+C_Z^\perp,\mathrm{Enc}_C(\mathbb F_q^K,0))$ (Definition 6.9), relabelled logical qudits and disjoint unions of encoded codes
-- statement:
--   **Definition 6.9** (p. 68). Fix an encoded code $(C,\mathrm{Enc}_C)$ with logical qudits $[k]^u$ (in Theorem 6.1 a member of $\mathcal C^{[u]}$). For $K\subseteq[k]^u$,
--   $$C|_K=(C_X+C_Z^\perp,\ \mathrm{Enc}_C(\mathbb F_q^K,0)),\qquad \mathrm{Enc}_{C|_K}=\mathrm{Enc}_C|_K,$$
--   where $\mathbb F_q^K\subseteq\mathbb F_q^{[k]^u}$ (extension by zero) and $\mathrm{Enc}_C(\mathbb F_q^K,0)$, a set of cosets, denotes the union of these cosets (footnote 20). $C|_K$ is a CSS non-subsystem code with logical qudits labelled by $K$ and no gauge qudits; $C(q,u,n,k,K)=C|_K$.
--
--   Also defined: renaming the logical qudits of an encoded code along a map $g$ (the logical qudit $\kappa$ becomes $g(\kappa)$; used for bijections), and the disjoint union $\bigsqcup_b(C_b,\mathrm{Enc}_b)$ of encoded codes (Definition 3.26, without $\Gamma$ and bad sets).
--
--   **Formalization Note** The union of the cosets is the subspace spanned by the lifts $\mathrm{Enc}_C(x,0)$, $x\in\mathbb F_q^K$, together with $C_Z\cap C_X^\perp$. `unionEnc` repeats mission III's `AdvFTQC.ErrorCorrection.unionEnc` (a draft).
--
--   Mission VI copy: this definition item repeats `AdvFTQC.LargeAlphabet.RestrictedCode` of mission V (a draft) declaration for declaration, under the same short names, because drafts cannot import drafts; the consolidation step is expected to merge the copies.
-- source:
--   Breuckmann, Golowich, Vazirani, Fault-Tolerant Quantum Computation with Adversarial Errors, arXiv:2608.16857v2, Definition 6.9, p. 68; Definition 3.26, p. 28

import Mathlib
import Definitions.hex_c2.hex_e3.Def_AdvFTQC_AlphabetReduction_Codes

open scoped BigOperators Matrix

namespace AdvFTQC.AlphabetReduction

/-!
# The codes `C(q, u, n, k, K) = C|_K`, relabelling of logical qudits and disjoint unions

Mission VI copy: this module repeats `AdvFTQC.LargeAlphabet` (`Definitions.Def_AdvFTQC_LargeAlphabet_RestrictedCode`,
mission V) declaration for declaration, under the same short names: mission V is a draft and
drafts cannot import drafts.

N. P. Breuckmann, L. Golowich, U. Vazirani, *Fault-Tolerant Quantum Computation with Adversarial
Errors*, arXiv:2608.16857v2: Definition 6.9 (p. 68) and Definition 3.26 (p. 28).

**Formalization Note.**
* Definition 6.9 fixes a code `(C, Enc_C) ∈ C^{[u]}` and sets `C(q, u, n, k, K) = C|_K =
  (C_X + C_Z^⊥, Enc_C(F_q^K, 0))` with `Enc_{C|_K} = Enc_C|_K` (`restrictCode`). `Enc_C(F_q^K, 0)`,
  a set of cosets, is read as the union of these cosets (footnote 20), the subspace spanned by the
  lifts `Enc_C(x, 0)`, `x ∈ F_q^K`, and `C_Z ∩ C_X^⊥`. Its gauge register is empty (a non-subsystem
  code).
* `relabelEnc D g` renames the logical qudit `κ` of `D` to `g κ`; it is used with bijections `g`.
* `unionEnc` repeats `AdvFTQC.ErrorCorrection.unionEnc` (mission III) under the same short name.
-/

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

section Restriction

variable {V K K' : Type} [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] [Fintype K']
  [DecidableEq K']

/-- The linear map `F^{S ⊕ ∅} → F^{K ⊕ K'}`, `x ↦ (x extended by zero to K, 0)`. -/
def extendZero (S : Finset K) : ((↥S ⊕ Empty) → F) →ₗ[F] ((K ⊕ K') → F) :=
  LinearMap.pi (Sum.elim
    (fun κ => if h : κ ∈ S then LinearMap.proj (Sum.inl ⟨κ, h⟩) else 0) (fun _ => 0))

/-- **The code `C|_K`** (Definition 6.9, p. 68): for an encoded code `(C, Enc_C)` and `K ⊆ [k]^u`,
`C|_K = (C_X + C_Z^⊥, Enc_C(F_q^K, 0))` with encoding map `Enc_{C|_K} = Enc_C|_K`; here
`Enc_C(F_q^K, 0)` is the union of the cosets `Enc_C(x, 0)`, `x ∈ F_q^K` (footnote 20). -/
def restrictCode (D : EncodedCode F V K K') (S : Finset K) : EncodedCode F V ↥S Empty where
  CX := D.CX ⊔ dual D.CZ
  CZ := LinearMap.range (D.enc ∘ₗ extendZero S) ⊔ D.stab
  enc := D.enc ∘ₗ extendZero S

/-- Relabelling the logical qudits of an encoded code along `g : K → K₂` (the logical qudit `κ` of
`D` becomes the logical qudit `g κ`); used with bijections `g`. -/
def relabelEnc {K₂ : Type} (D : EncodedCode F V K K') (g : K → K₂) : EncodedCode F V K₂ K' where
  CX := D.CX
  CZ := D.CZ
  enc := D.enc ∘ₗ LinearMap.funLeft F F (Sum.map g id)

end Restriction

/-- The **disjoint union** `(C, Enc) = ⊔_b (C_b, Enc_b)` of encoded CSS subsystem codes
(Definition 3.26, p. 28): the code and encoding map of `unionCode` (this repeats
`AdvFTQC.ErrorCorrection.unionEnc`, mission III). -/
def unionEnc {ι : Type} [Fintype ι] [DecidableEq ι] {W Kᵢ K'ᵢ : ι → Type}
    [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] [∀ i, Fintype (Kᵢ i)]
    [∀ i, DecidableEq (Kᵢ i)] [∀ i, Fintype (K'ᵢ i)] [∀ i, DecidableEq (K'ᵢ i)]
    (D : ∀ i, EncodedCode F (W i) (Kᵢ i) (K'ᵢ i)) :
    EncodedCode F (Σ i, W i) (Σ i, Kᵢ i) (Σ i, K'ᵢ i) :=
  (unionCode fun i => (⟨D i, Set.univ, ∅⟩ : DecoratedCode F (W i) (Kᵢ i) (K'ᵢ i))).toEncodedCode

end AdvFTQC.AlphabetReduction


