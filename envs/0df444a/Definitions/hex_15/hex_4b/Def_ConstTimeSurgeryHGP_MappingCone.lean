-- Prove2me | Definitions.hex_15.hex_4b.Def_ConstTimeSurgeryHGP_MappingCone
-- name    : ConstTimeSurgeryHGP_MappingCone
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:10:48.520528+00:00
-- url     : https://prove2.me/theorems/154b79f1-7d2f-534d-b9ab-78bb09b99c10
-- title:
--   Mapping cones, direct sums of complexes and the compacted code
-- statement:
--   Let $f:A_\bullet\to C_\bullet$ be a chain map of based complexes over $\mathbb F_2$. Its **mapping cone** $\operatorname{cone}(f)$ is the complex obtained by shifting $A_\bullet$ up one degree and attaching it to $C_\bullet$ through $f$:
--
--   $$
--   \operatorname{cone}(f)_k=A_{k-1}\oplus C_k,\qquad \partial_{\operatorname{cone}}(a,c)=(\partial_A a,\ f(a)+\partial_C c).
--   $$
--
--   With a four-term ancilla complex $A_2\to A_1\to A_0\to A_{-1}$ and a CSS code $C_2\to C_1\to C_0$, the cone is the deformed code with $Z$-type meta-checks $A_2$, $Z$-checks $A_1\oplus C_2$, qubits $A_0\oplus C_1$ and $X$-checks $A_{-1}\oplus C_0$. The **inclusion** $C_\bullet\subseteq\operatorname{cone}(f)$ sends $x$ to $(0,x)$.
--
--   For finitely many complexes $G[1]_\bullet,\dots,G[t]_\bullet$, the **direct sum** $\bigoplus_{i\in[t]}G[i]_\bullet$ has as basis the disjoint union of the bases and a block-diagonal boundary. Given chain maps $g[i]:G[i]_\bullet\to C_\bullet$, the **summed map** $\bar g=\sum_{i\in[t]}g'[i]$ acts as $g[i]$ on the summand $G[i]_\bullet$, where $g'[i]$ is the trivial extension of $g[i]$ by zero on the other summands. For chain maps $f[i]:A[i]_\bullet\to C_\bullet$ the **compacted code** (Definition 2) is
--
--   $$
--   \mathrm{CC}_\bullet=\operatorname{cone}\Big(\sum_{i\in[t]}f'[i]\Big).
--   $$
--
--   The compacted code is the proof device of the fast surgery result: it attaches all ancilla systems of a sequence of surgeries at once.
--
--   **Formalization Note** The cone's basis is `A.Cell ⊕ C.Cell` (`Sum.inl` for ancilla cells, whose degree is raised by one, `Sum.inr` for cells of `C`), and its boundary matrix is the block matrix with blocks $\partial_A$, $0$, $f$, $\partial_C$. Over $\mathbb F_2$ the sign of the cone differential is irrelevant. `inclVec f x` is $(0,x)$. The direct sum is `sigmaComplex G` with basis `Σ i, (G i).Cell`; `sumMap g` is $\bar g$; `compactedCode f` is `cone (sumMap f)`.
-- source:
--   Chang, He, Yoder, Zhu, Jochym-O'Connor, arXiv:2603.02157v1, Section II B-C, eqs. (10), (19), Definition 2 (eq. (23)), pp. 6-8; Section III C, eqs. (54)-(56), p. 12

import Mathlib
import Definitions.hex_0f.hex_c8.Def_ConstTimeSurgeryHGP_BasedComplex

/-!
Mapping cones, direct sums of finitely many complexes and the summed chain map of
Definition 2 (arXiv:2603.02157v1, Section II B-C, eqs. (10), (19), (23), pp. 6-8; Section
III C, eqs. (54)-(56), p. 12).
-/

namespace ConstTimeSurgeryHGP

/-- The mapping cone `cone(f)` of a chain map `f : A• → C•` (eqs. (10), (19)):
`cone(f)_k = A_{k-1} ⊕ C_k` (the complex `A•` is shifted up by one degree) with boundary
`(a, c) ↦ (∂_A a, f a + ∂_C c)`; over `𝔽₂` the sign of the cone differential vanishes.
Cells of `A` are `Sum.inl`, cells of `C` are `Sum.inr`. -/
def cone {A C : BasedComplex} (f : ChainMap A C) : BasedComplex where
  Cell := A.Cell ⊕ C.Cell
  deg := Sum.elim (fun a => A.deg a + 1) C.deg
  bd := Matrix.fromBlocks A.bd 0 f.mat C.bd
  bd_deg := by
    rintro (a | c) (a' | c') h
    · simp only [Matrix.fromBlocks_apply₁₁] at h
      have := A.bd_deg a a' h
      simp only [Sum.elim_inl]; omega
    · simp at h
    · simp only [Matrix.fromBlocks_apply₂₁] at h
      have := f.mat_deg c a' h
      simp only [Sum.elim_inl, Sum.elim_inr]; omega
    · simp only [Matrix.fromBlocks_apply₂₂] at h
      exact C.bd_deg c c' h
  bd_sq := by
    rw [Matrix.fromBlocks_multiply, A.bd_sq, C.bd_sq, f.comm]
    have h2 : f.mat * A.bd + f.mat * A.bd = 0 := by
      ext i j; exact CharTwo.add_self_eq_zero _
    simp [h2]

/-- The inclusion `C• ⊆ cone(f)` on vectors: `x ↦ (0, x)`. -/
def inclVec {A C : BasedComplex} (f : ChainMap A C) (x : C.Cell → ZMod 2) :
    (cone f).Cell → ZMod 2 :=
  Sum.elim 0 x

/-- The direct sum `⊕_{i ∈ [t]} G[i]•` of finitely many based complexes (eqs. (54), (55)):
basis cells are pairs `⟨i, a⟩` with `a` a cell of `G[i]`, and the boundary is block
diagonal. -/
def sigmaComplex {t : ℕ} (G : Fin t → BasedComplex) : BasedComplex where
  Cell := Σ i, (G i).Cell
  deg x := (G x.1).deg x.2
  bd := Matrix.blockDiagonal' fun i => (G i).bd
  bd_deg := by
    rintro ⟨k, a⟩ ⟨k', b⟩ h
    by_cases hk : k = k'
    · subst hk
      rw [Matrix.blockDiagonal'_apply_eq] at h
      exact (G k).bd_deg a b h
    · rw [Matrix.blockDiagonal'_apply_ne _ _ _ hk] at h
      exact absurd rfl h
  bd_sq := by
    show (Matrix.blockDiagonal' fun i => (G i).bd) * (Matrix.blockDiagonal' fun i => (G i).bd) = 0
    rw [← Matrix.blockDiagonal'_mul]
    simp only [BasedComplex.bd_sq]
    exact Matrix.blockDiagonal'_zero

/-- The summed chain map `ḡ = Σ_i g′[i] : ⊕_i G[i]• → C•` of eqs. (55)-(56), where `g′[i]`
acts as `g[i]` on the summand `G[i]•` and as zero on the other summands. -/
def sumMap {t : ℕ} {G : Fin t → BasedComplex} {C : BasedComplex}
    (g : ∀ i, ChainMap (G i) C) : ChainMap (sigmaComplex G) C where
  mat := Matrix.of fun c x => (g x.1).mat c x.2
  mat_deg := by
    rintro c ⟨k, a⟩ h
    exact (g k).mat_deg c a h
  comm := by
    show C.bd * (Matrix.of fun c (x : Σ i, (G i).Cell) => (g x.1).mat c x.2) =
      (Matrix.of fun c (x : Σ i, (G i).Cell) => (g x.1).mat c x.2) *
        Matrix.blockDiagonal' (fun i => (G i).bd)
    ext c ⟨k, a⟩
    simp only [Matrix.mul_apply, Fintype.sum_sigma, Matrix.of_apply]
    rw [Finset.sum_eq_single k]
    · simp only [Matrix.blockDiagonal'_apply_eq]
      have := congrFun (congrFun (g k).comm c) a
      simpa only [Matrix.mul_apply] using this
    · intro k' _ hk'
      simp [Matrix.blockDiagonal'_apply_ne _ _ _ hk']
    · simp

/-- The compacted code (Definition 2, eq. (23)): for chain maps `f[i] : A[i]• → C•`,
`i ∈ [t]`, the mapping cone `CC• = cone(Σ_{i ∈ [t]} f′[i])` of the summed trivial
extensions `f′[i] : ⊕_j A[j]• → C•`. -/
def compactedCode {t : ℕ} {A : Fin t → BasedComplex} {C : BasedComplex}
    (f : ∀ i, ChainMap (A i) C) : BasedComplex :=
  cone (sumMap f)

end ConstTimeSurgeryHGP


