-- Prove2me | Definitions.hex_51.hex_0e.Def_BipartiteQS_SpectraKron_Basic
-- name    : BipartiteQS_SpectraKron_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:23:43.430182+00:00
-- url     : https://prove2.me/theorems/510e71d4-508c-5fd1-aec0-f94774b62907
-- title:
--   $2^x$ on $[-\infty,\infty]$, the ball $\mathcal B_\epsilon(r)$ and the Kronecker coefficient $g_{\mu\nu\lambda}$
-- statement:
--   All Hilbert spaces are finite-dimensional ($\mathbb C^d$) and logarithms are to base 2. Young frames $\lambda\vdash(k,d)$ have $k$ boxes and at most $d$ rows; $\bar\lambda=\lambda/k\in\mathbb R^d$ (padded with zeros).
--
--   * $2^x$ for $x\in[-\infty,\infty]$, with $2^{-\infty}=0$, $2^{+\infty}=\infty$: the exponential that pairs with the base-2 distance $D$ in (2.21)–(2.22).
--   * **The ball** (p. 47): $\mathcal B_\epsilon(r)=\{r':\sum_i|r'_i-r_i|<\epsilon\}$.
--   * **Kronecker coefficient** ((2.8), p. 36): for frames $\mu,\nu,\lambda$ with the same number $k$ of boxes, $g_{\mu\nu\lambda}$ is the multiplicity of the irreducible $S_k$-representation $V_\lambda$ in $V_\mu\otimes V_\nu$, computed as $\dim\hom_{S_k}(V_\mu\otimes V_\nu,V_\lambda)$, the dimension of the space of linear maps $A$ with $A\circ(V_\mu(\pi)\otimes V_\nu(\pi))=V_\lambda(\pi)\circ A$ for all $\pi\in S_k$. $V_\lambda$ is the published Specht module (left ideal of the Young symmetriser).
--
--   **Formalization Note** $2^x=\exp(x\ln2)$ is computed with `EReal.exp`, valued in $[0,\infty]$; it is applied to $x=-kD$ with $D$ the published base-2 Kullback–Leibler distance `FlexRigidity.klDiv` (valued in $[0,\infty]$ on probability vectors). The Kronecker coefficient uses the published `QAlgorithms.Schur.spechtSpace`/`spechtRepresentation`; the multiplicity equals the dimension of the intertwiner space by Schur's lemma (Theorem 2.6, p. 35). An unpublished draft definition of $g_{\mu\nu\lambda}$ exists in chunk 02 of this series on a different frame type; drafts cannot be imported, so it is restated here on the published `Partition` type.
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, (2.8), p. 36; pp. 46–47

import Mathlib
import Definitions.hex_ef.hex_da.Def_KWSpectrum_Estimator_Model
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_f2.hex_30.Def_FlexRigidity_klDiv

set_option autoImplicit false

/-!
# `2^x` on `[-∞, ∞]`, the ball `B_ε(r)` and the Kronecker coefficient `g_{µνλ}` on
height-bounded Young frames

Christandl, *The Structure of Bipartite Quantum States* (PhD thesis, 2006),
arXiv:quant-ph/0604183v1: §2.2.2, (2.8), p. 36
(Kronecker coefficient); p. 47 (the ball `B_ε(r)`).

Conventions (thesis, pp. x, xviii, 46–48).
* Hilbert spaces are `ℂ^d`; logarithms are to base 2.
* The Kullback–Leibler distance `D(p‖q) = ∑ᵢ pᵢ log(pᵢ/qᵢ)` in bits (Lemma 0.2, p. xx), with
  `0 log 0 = 0` and `D = +∞` when `pᵢ > 0 = qᵢ` for some `i`, is the published
  `FlexRigidity.klDiv` (valued in `EReal`).
* Young frames `λ ⊢ (k, d)` (at most `d` rows, `k` boxes) are the published
  `QAlgorithms.Schur.Partition d k`; `λ̄ = λ / k ∈ ℝ^d` (rows padded with zeros) is the
  published `KWSpectrum.Estimator.youngFrac`. The projector `P_λ` onto `U_λ ⊗ V_λ ⊂ (ℂ^d)^{⊗k}` is
  the published `QAlgorithms.Schur.isotypicProjector λ`, `ρ^{⊗k}` is `QAlgorithms.piKron k ρ`,
  `P_X = ∑_{λ ⊢ (k,d) : λ̄ ∈ S} P_λ` is `KWSpectrum.Estimator.estimatorEffect d k S`, and
  "`r = Spec ρ`" (nonincreasingly ordered eigenvalues of a density operator) is
  `KWSpectrum.Estimator.IsSpectrumOf ρ r`.
* The Specht module `V_λ` of `S_k` is the published `QAlgorithms.Schur.spechtSpace λ` (the left
  ideal of the Young symmetriser in the regular representation) with the action
  `QAlgorithms.Schur.spechtRepresentation λ`.
-/

namespace BipartiteQS.SpectraKron

open scoped TensorProduct ENNReal
open QAlgorithms QAlgorithms.Schur

noncomputable section

/-- `2^x` for an extended real `x ∈ [-∞, ∞]`, in `[0, ∞]`: `2^x = exp(x ln 2)`, with
`2^{-∞} = 0` and `2^{+∞} = ∞`. This is the exponential that pairs with the base-2
Kullback–Leibler distance in (2.21)–(2.22). -/
def pow2 (x : EReal) : ℝ≥0∞ :=
  EReal.exp (x * ((Real.log 2 : ℝ) : EReal))

/-- The **ε-ball** `B_ε(r) := {r' : ∑ᵢ |r'ᵢ − rᵢ| < ε}` around a spectrum `r` (p. 47). -/
def epsBall {d : ℕ} (ε : ℝ) (r : Fin d → ℝ) : Set (Fin d → ℝ) :=
  {r' | ∑ i, |r' i - r i| < ε}

/-- The space `hom_{S_k}(V_µ ⊗ V_ν, V_λ)` of `S_k`-equivariant linear maps from `V_µ ⊗ V_ν`
(the inner tensor product, `π ↦ V_µ(π) ⊗ V_ν(π)`) to `V_λ`, for frames `µ, ν, λ` with the same
number `k` of boxes (heights bounded by `m`, `n`, `p`). -/
def kronHom {k m n p : ℕ} (mu : Partition m k) (nu : Partition n k) (la : Partition p k) :
    Submodule ℂ (spechtSpace mu ⊗[ℂ] spechtSpace nu →ₗ[ℂ] spechtSpace la) where
  carrier := {A | ∀ π : Equiv.Perm (Fin k),
    A ∘ₗ TensorProduct.map (spechtRepresentation mu π) (spechtRepresentation nu π) =
      spechtRepresentation la π ∘ₗ A}
  zero_mem' := by
    intro π
    simp
  add_mem' := by
    intro A B hA hB π
    simp only [Set.mem_ofPred_eq] at hA hB
    rw [LinearMap.add_comp, LinearMap.comp_add, hA π, hB π]
  smul_mem' := by
    intro c A hA π
    simp only [Set.mem_ofPred_eq] at hA
    rw [LinearMap.smul_comp, LinearMap.comp_smul, hA π]

/-- The **Kronecker coefficient** `g_{µνλ}` ((2.8), p. 36): the multiplicity of the irreducible
`S_k`-representation `V_λ` in `V_µ ⊗ V_ν`, computed as `dim hom_{S_k}(V_µ ⊗ V_ν, V_λ)`
(Theorem 2.6, Schur's lemma). -/
def kron {k m n p : ℕ} (mu : Partition m k) (nu : Partition n k) (la : Partition p k) : ℕ :=
  Module.finrank ℂ (kronHom mu nu la)

/-! ### Sanity checks -/

example : pow2 0 = 1 := by simp [pow2]

example : pow2 ⊥ = 0 := by
  have h : (0 : EReal) < ((Real.log 2 : ℝ) : EReal) := by
    exact_mod_cast Real.log_pos one_lt_two
  simp [pow2, EReal.bot_mul_of_pos h]

end

end BipartiteQS.SpectraKron


