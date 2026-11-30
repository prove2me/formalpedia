-- Prove2me | Definitions.hex_ca.hex_fb.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_WeylPolynomialAlgebra
-- name    : Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_WeylPolynomialAlgebra
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T11:00:33.976358+00:00
-- url     : https://prove2.me/theorems/cafb01f7-204d-5447-89c3-ae52e8b9f582
-- title:
--   Weyl Polynomial Algebra
-- statement:
--   Definitions and structural lemmas for Weyl Polynomial Algebra, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/LatticeGeometry/PluckerHadamard/WeylPolynomialAlgebra.lean

import Definitions.hex_62.hex_ef.Def_Formalism_LocalToGlobal_LatticeGeometry_PluckerHadamard_BlockVandermondeForms
import Definitions.hex_49.hex_9b.Def_Formalism_DegreeFormula_PointDegree_FlagDeg
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MvPolynomial
namespace Formalism.L2.Geo
namespace WeylPolynomialAlgebra
section Polar
variable {R : Type*} [CommRing R] {ι : Type*} [DecidableEq ι]
def Qp (ℓ : ι → R) (s : Finset ι) (k : ℕ) : R :=
  ∑ S ∈ s.powerset, (-1) ^ (s.card - S.card) * (∑ i ∈ S, ℓ i) ^ k
end Polar
section Apol
variable {σ : Type*}
def apol (P g : MvPolynomial σ ℝ) : ℝ :=
  ∑ m ∈ P.support, P.coeff m * g.coeff m * (m.prod fun _ e => (e.factorial : ℝ))
theorem apol_add (P g h : MvPolynomial σ ℝ) : apol P (g + h) = apol P g + apol P h := by
  unfold apol; rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl (fun m _ => ?_); rw [coeff_add]; ring
theorem apol_smul (P g : MvPolynomial σ ℝ) (c : ℝ) : apol P (c • g) = c * apol P g := by
  unfold apol; rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun m _ => ?_); rw [coeff_smul, smul_eq_mul]; ring
end Apol
end WeylPolynomialAlgebra
namespace WeylPolynomialAlgebra
section ApolPow
variable {σ : Type*} [Fintype σ]
end ApolPow
open Formalism.ShimuraLimitIdentity (Pol)
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
def idxS (Ψ : Type) [Fintype Ψ] (N j : ℕ) : Finset (Ψ × Fin N × Fin N) :=
  univ.filter (fun t => t.2.1 < t.2.2 ∧ (t.2.1.val < j ↔ t.2.2.val < j))
def idxC (Ψ : Type) [Fintype Ψ] (N j : ℕ) : Finset (Ψ × Fin N × Fin N) :=
  univ.filter (fun t => t.2.1 < t.2.2 ∧ ¬ (t.2.1.val < j ↔ t.2.2.val < j))
def ell (t : Ψ × Fin N × Fin N) : Pol Ψ N := X (t.1, t.2.1) - X (t.1, t.2.2)
def nuT (t : Ψ × Fin N × Fin N) : Ψ → Fin N → ℝ := fun τ i =>
  (if (τ, i) = (t.1, t.2.2) then 1 else 0) - (if (τ, i) = (t.1, t.2.1) then 1 else 0)
end WeylPolynomialAlgebra
namespace WeylPolynomialAlgebra
open Formalism.ShimuraLimitIdentity (Pol)
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
def eW (Ψ : Type) (N j : ℕ) : Ψ → Fin N → ℝ := fun _ i => if j ≤ i.val then -1 else 0
end WeylPolynomialAlgebra
namespace WeylPolynomialAlgebra
open Formalism.ShimuraLimitIdentity (Pol)
variable {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {N : ℕ}
def apolL {σ : Type*} (P : MvPolynomial σ ℝ) : MvPolynomial σ ℝ →ₗ[ℝ] ℝ where
  toFun := apol P
  map_add' := apol_add P
  map_smul' c g := by rw [apol_smul]; rfl
def PhiL (j n : ℕ) : Pol Ψ N →ₗ[ℝ] ℝ := (degFlL Ψ N).comp (LinearMap.mulLeft ℝ (a0Mu j ^ n))
end WeylPolynomialAlgebra
open WeylPolynomialAlgebra
end Formalism.L2.Geo


