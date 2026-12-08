-- Prove2me | Definitions.hex_a0.hex_63.Def_FullyConnectedAreaLaw_RE
-- name    : FullyConnectedAreaLaw_RE
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:24:14.927051+00:00
-- url     : https://prove2.me/theorems/a063bbe7-1d23-5c51-a2c4-1d412e059db9
-- title:
--   The RE decomposition: R_i, E_i, h́_{p,Z_p}, H́^{(≥2)}, H́_i, H́_{i,i^c}, Ě₀, and partial matrix elements
-- statement:
--   1. $E_i(\Phi)=\langle0|\Phi|0\rangle_i\otimes\hat1_i$ and $R_i(\Phi)=\Phi-E_i(\Phi)$ (S.123).
--   2. For $Z_p\subseteq Z$: $\acute h_{p,Z_p}=\prod_{i\in Z_p}R_i\prod_{i\in Z\setminus Z_p}E_i(h_Z)$ (S.127); the $N_Z=2^{|Z|}$ terms are indexed by the subsets of $Z$.
--   3. $\acute H^{(\ge2)}=\sum_Z\sum_{p:|Z_p|\ge2}\acute h_{p,Z_p}$ (S.140); $\acute H_i=\sum_Z\sum_{p:Z_p=\{i\}}\acute h_{p,Z_p}$ and $\check E_0=\sum_Z\sum_{p:Z_p=\emptyset}\acute h_{p,Z_p}$ (S.141); $\acute H_{i,i^c}=\sum_Z\sum_{p:Z_p\ni i,\,Z_p\cap i^c\ne\emptyset}\acute h_{p,Z_p}$ (S.135), (S.171).
--   4. $\langle\phi|A|\phi\rangle_{i^c}=(1_i\otimes\langle\phi|)A(1_i\otimes|\phi\rangle)$, an operator on site $i$.
--
--   **Formalization Note** The maps $R_i,E_j$ for distinct sites commute; they are applied in increasing site order.
-- source:
--   D. Kim and T. Kuwahara, Quantum complexity and generalized area law in fully connected models, arXiv:2411.02140v3, Eqs. (S.123)-(S.141), SI pp. 13-15 (PDF 24-26); Eq. (S.171), SI p. 19 (PDF 30)

import Mathlib
import Definitions.hex_7c.hex_06.Def_FullyConnectedAreaLaw_Basic

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace FullyConnectedAreaLaw

/-!
# The RE decomposition: `R_i`, `E_i`, the centered terms `h́_{p,Z_p}`, `H́^{(≥2)}`, `H́_i`,
`H́_{i,i^c}`, `Ě₀`, and partial matrix elements

D. Kim and T. Kuwahara, arXiv:2411.02140v3, Supplementary Note 4 D-E, Eqs. (S.123)-(S.141),
SI pp. 13-15 (PDF 24-26); footnote *3, Eq. (S.171), SI p. 19 (PDF 30); Lemma 3, Eq. (S.151),
SI p. 16 (PDF 27).

**Formalization Note.** For reference vectors `e i` (the paper's `|0⟩_i`),
`E_i(Φ) = ⟨0|Φ|0⟩_i ⊗ 1_i` (the partial matrix element on site `i`, tensored with the identity
on site `i`) and `R_i(Φ) = Φ − E_i(Φ)` (Eq. (S.123)). The decomposition of `h_Z` is indexed by the
subsets `Z_p ⊆ Z` (`N_Z = 2^{|Z|}`), with
`h́_{p,Z_p} = Π_{i ∈ Z_p} R_i Π_{i ∈ Z ∖ Z_p} E_i (h_Z)` (Eq. (S.127)); the maps for distinct
sites commute, and they are applied in increasing site order. Then
`H́^{(≥2)} = Σ_Z Σ_{|Z_p| ≥ 2} h́_{p,Z_p}` (S.140), `H́_i = Σ_Z Σ_{Z_p = {i}} h́_{p,Z_p}`,
`Ě₀ = Σ_Z Σ_{Z_p = ∅} h́_{p,Z_p}` (S.141), and
`H́_{i,i^c} = Σ_Z Σ_{Z_p ∋ i, Z_p ∩ i^c ≠ ∅} h́_{p,Z_p}` (S.135), (S.171).
-/

open Classical

/-- `E_i(Φ) = ⟨0|Φ|0⟩_i ⊗ 1_i` (Eq. (S.123)):
`E_i(Φ)_{x y} = [x_i = y_i] Σ_{s,t} conj(e_s) Φ_{x[i↦s], y[i↦t]} e_t`. -/
def Emap {n d : ℕ} (e : Fin n → Fin d → ℂ) (i : Fin n) (Φ : Op n d) : Op n d :=
  fun x y => if x i = y i then
    ∑ s : Fin d, ∑ t : Fin d,
      star (e i s) * Φ (Function.update x i s) (Function.update y i t) * e i t
  else 0

/-- `R_i(Φ) = Φ − E_i(Φ)` (Eq. (S.123)). -/
def Rmap {n d : ℕ} (e : Fin n → Fin d → ℂ) (i : Fin n) (Φ : Op n d) : Op n d := Φ - Emap e i Φ

/-- The RE term `h́_{p,Z_p} = Π_{i ∈ Z_p} R_i Π_{i ∈ Z ∖ Z_p} E_i (h_Z)` (Eq. (S.127)) for
`Z_p = W ⊆ Z`. -/
def reTerm {n d : ℕ} (e : Fin n → Fin d → ℂ) (h : Finset (Fin n) → Op n d)
    (Z W : Finset (Fin n)) : Op n d :=
  (W.sort (· ≤ ·)).foldr (fun i Φ => Rmap e i Φ)
    (((Z \ W).sort (· ≤ ·)).foldr (fun i Φ => Emap e i Φ) (h Z))

/-- `H́^{(≥2)} := Σ_{Z} Σ_{p : |Z_p| ≥ 2} h́_{p,Z_p}` (Eq. (S.140)). -/
def reMulti {n d : ℕ} (e : Fin n → Fin d → ℂ) (h : Finset (Fin n) → Op n d) : Op n d :=
  ∑ Z : Finset (Fin n), ∑ W ∈ Z.powerset.filter (fun W => 2 ≤ W.card), reTerm e h Z W

/-- The on-site potential `H́_i := Σ_Z Σ_{p : Z_p = {i}} h́_{p,Z_p}` (Eq. (S.141)). -/
def reSite {n d : ℕ} (e : Fin n → Fin d → ℂ) (h : Finset (Fin n) → Op n d) (i : Fin n) :
    Op n d :=
  ∑ Z : Finset (Fin n), ∑ W ∈ Z.powerset.filter (fun W => W = {i}), reTerm e h Z W

/-- The site-complement interaction `H́_{i,i^c} := Σ_Z Σ_{p : Z_p ∋ i, Z_p ∩ i^c ≠ ∅} h́_{p,Z_p}`
(Eqs. (S.135), (S.171)). -/
def reCross {n d : ℕ} (e : Fin n → Fin d → ℂ) (h : Finset (Fin n) → Op n d) (i : Fin n) :
    Op n d :=
  ∑ Z : Finset (Fin n),
    ∑ W ∈ Z.powerset.filter (fun W => i ∈ W ∧ ∃ j ∈ W, j ≠ i), reTerm e h Z W

/-- The constant term `Ě₀ := Σ_Z Σ_{p : Z_p = ∅} h́_{p,Z_p}` (Eq. (S.141)). -/
def reConst {n d : ℕ} (e : Fin n → Fin d → ℂ) (h : Finset (Fin n) → Op n d) : Op n d :=
  ∑ Z : Finset (Fin n), reTerm e h Z ∅

/-- The partial matrix element `⟨ϕ|A|ϕ⟩_{i^c} = (1_i ⊗ ⟨ϕ|) A (1_i ⊗ |ϕ⟩)`, an operator on
site `i`, for a vector `ϕ` of `i^c`. -/
def condElem {n d : ℕ} (A : Op n d) (i : Fin n) (ϕ : ({j : Fin n // j ≠ i} → Fin d) → ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  fun s t => ∑ b : {j : Fin n // j ≠ i} → Fin d, ∑ b' : {j : Fin n // j ≠ i} → Fin d,
    star (ϕ b) * A (glue1 i s b) (glue1 i t b') * ϕ b'

end FullyConnectedAreaLaw


