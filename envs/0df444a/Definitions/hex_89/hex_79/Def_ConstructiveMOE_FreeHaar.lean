-- Prove2me | Definitions.hex_89.hex_79.Def_ConstructiveMOE_FreeHaar
-- name    : ConstructiveMOE_FreeHaar
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:29:26.008608+00:00
-- url     : https://prove2.me/theorems/8979df4a-d9bc-59b1-9825-84d18bda02f4
-- title:
--   Left-regular representation on $\ell^2(\Gamma)$, vacuum trace $\tau_{\mathrm{free}}$ and $T_{A,\mathrm{free}}=\sum_{i\ne j}A_{ij}\lambda(g_i)^*\lambda(g_j)$ (2.3)–(2.7)
-- statement:
--   For a discrete group $\Gamma$, $\ell^2(\Gamma)$ has the orthonormal basis $\{|h\rangle\}$ and the left-regular representation is $\lambda(g)|h\rangle=|gh\rangle$ (2.3). The vacuum trace is $\tau_{\mathrm{free}}(x)=\langle e|x|e\rangle$ (2.4). For the free group $F_k$ on generators $g_1,\dots,g_k$ and a $k\times k$ matrix $A$,
--   $$T_{A,\mathrm{free}}=\sum_{i\ne j}A_{ij}\,\lambda(g_i)^*\lambda(g_j)\qquad(2.7),$$
--   a bounded operator on $\ell^2(F_k)$; norms are operator norms.
--
--   **Formalization Note** $\ell^2(\Gamma)$ is `lp (fun _ ↦ ℂ) 2`, $F_k$ is `FreeGroup (Fin k)` with $g_{i+1}$ = `FreeGroup.of i`, and $^*$ is the Hilbert-space adjoint (`star` on bounded operators).
-- source:
--   L. Shou, A. V. Gorshkov, A constructive violation of additivity of minimum output von Neumann entropy, arXiv:2609.23946v2, Section 2.1, pp. 3–4, (2.3), (2.4), (2.7)

import Mathlib

open scoped ENNReal

/-!
# Left-regular representations on `ℓ²(Γ)`, the vacuum trace `τ_free` and `T_{A,free}`

Shou–Gorshkov, arXiv:2609.23946v2, Section 2.1, pp. 3–4, (2.3), (2.4), (2.7).

* `ℓ²(Γ) = lp (fun _ : Γ ↦ ℂ) 2` for a discrete group `Γ`, with standard basis `|h⟩ = δ_h`.
* The left-regular representation `λ(g)|h⟩ = |gh⟩` (2.3), i.e. `(λ(g) f)(h) = f(g⁻¹ h)`, a unitary
  bounded operator on `ℓ²(Γ)`.
* `τ_free(x) = ⟨e|x|e⟩` (2.4) for `|e⟩` the basis vector of the identity, on bounded operators.
* `F_k` is `FreeGroup (Fin k)` with free generators `g_1, …, g_k` (0-based: `g_{i+1} = of i`),
  `u_j = λ(g_j)` (2.4), and for a `k × k` matrix `A`
  `T_{A,free} = Σ_{i ≠ j} A_ij λ(g_i)* λ(g_j)` (2.7), with `*` the Hilbert-space adjoint.
Norms of operators are operator norms.
-/

namespace ConstructiveMOE

noncomputable section

/-- `ℓ²(Γ)`, the square-summable complex functions on a discrete group `Γ`. -/
abbrev L2 (Γ : Type*) := lp (fun _ : Γ => ℂ) 2

/-- The left-regular representation `λ(g)|h⟩ = |gh⟩` (2.3), i.e. `(λ(g) f)(h) = f(g⁻¹ h)`. -/
def leftReg {Γ : Type*} [Group Γ] (g : Γ) : L2 Γ →L[ℂ] L2 Γ :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨fun h => f (g⁻¹ * h), by
        have hf := (lp.memℓp f)
        rw [memℓp_gen_iff (by norm_num)] at hf
        show Memℓp (fun h : Γ => f (g⁻¹ * h)) 2
        rw [memℓp_gen_iff (by norm_num)]
        exact (Equiv.mulLeft g⁻¹).summable_iff.mpr hf⟩
      map_add' := fun f f' => by ext h; rfl
      map_smul' := fun c f => by ext h; rfl }
    1
    (by
      intro f
      rw [one_mul]
      apply le_of_eq
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [lp.norm_eq_tsum_rpow (by norm_num), lp.norm_eq_tsum_rpow (by norm_num)]
      congr 1
      exact (Equiv.mulLeft g⁻¹).tsum_eq (fun h => ‖f h‖ ^ (2 : ℝ≥0∞).toReal))

/-- The standard basis vector `|h⟩ = δ_h ∈ ℓ²(Γ)`. -/
def basisVec {Γ : Type*} (h : Γ) : L2 Γ := by
  classical exact lp.single 2 h (1 : ℂ)

/-- The vacuum trace `τ_free(x) = ⟨e|x|e⟩` (2.4), `|e⟩` the basis vector of the identity. -/
def tauFree {Γ : Type*} [Group Γ] (x : L2 Γ →L[ℂ] L2 Γ) : ℂ :=
  inner ℂ (basisVec (1 : Γ)) (x (basisVec (1 : Γ)))

/-- `T_{A,free} = Σ_{i ≠ j} A_ij λ(g_i)* λ(g_j)` on `ℓ²(F_k)` (2.7), with `F_k = FreeGroup (Fin k)`
and generators `g_{i+1} = FreeGroup.of i`; `*` is the Hilbert-space adjoint. -/
def TAfree {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) : L2 (FreeGroup (Fin k)) →L[ℂ] L2 (FreeGroup (Fin k)) :=
  ∑ i, ∑ j, if i = j then 0 else
    A i j • (star (leftReg (FreeGroup.of i)) * leftReg (FreeGroup.of j))

end

end ConstructiveMOE


