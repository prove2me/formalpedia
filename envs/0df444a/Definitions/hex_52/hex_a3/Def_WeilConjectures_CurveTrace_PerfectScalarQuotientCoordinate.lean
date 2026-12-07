-- Prove2me | Definitions.hex_52.hex_a3.Def_WeilConjectures_CurveTrace_PerfectScalarQuotientCoordinate
-- name    : WeilConjectures_CurveTrace_PerfectScalarQuotientCoordinate
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:07:37.988076+00:00
-- url     : https://prove2.me/theorems/52a3fa61-52e9-5a31-849c-0b174f50b142
-- title:
--   Descent of a linear form along a surjective semilinear map
-- statement:
--   Let $\delta\colon R\to S$ be a ring homomorphism, $M$ an $R$-module, $N$ an $S$-module and $u\colon M\to N$ a surjective $\delta$-semilinear map. Let $\varphi\colon M\to R$ be an $R$-linear form such that $\delta(\varphi(x))=0$ whenever $u(x)=0$.
--
--   - `coordinateAdd`: the additive map $\psi\colon N\to S$ with $\psi(u(x))=\delta(\varphi(x))$; `coordinateAdd_apply` states this formula.
--   - `coordinate`: if moreover $\delta$ is surjective, the same map as an $S$-linear form on $N$; `coordinate_apply` states $\psi(u(x))=\delta(\varphi(x))$.
--
--   **Formalization Note.** The rings need not be commutative; $\varphi$ is linear for the left action of $R$ on itself. The hypothesis on $\varphi$ is stated as an inclusion of kernels of additive maps.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.LinearAlgebra.Pi
import Mathlib.RingTheory.Finiteness.Projective
set_option autoImplicit false

noncomputable section

namespace WeilConjectures.CurveTrace.ScalarQuotientTrace

variable {R S M N : Type*} [Ring R] [Ring S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N]

def _root_.WeilConjectures.CurveTrace.ScalarQuotientTrace.coordinateAdd (δ : R →+* S) (u : M →ₛₗ[δ] N) (hu : Function.Surjective u)
    (φ : M →ₗ[R] R)
    (hk : u.toAddMonoidHom.ker ≤ (δ.toAddMonoidHom.comp φ.toAddMonoidHom).ker) : N →+ S :=
  u.toAddMonoidHom.liftOfSurjective hu ⟨δ.toAddMonoidHom.comp φ.toAddMonoidHom, hk⟩

theorem _root_.WeilConjectures.CurveTrace.ScalarQuotientTrace.coordinateAdd_apply (δ : R →+* S) (u : M →ₛₗ[δ] N) (hu : Function.Surjective u)
    (φ : M →ₗ[R] R)
    (hk : u.toAddMonoidHom.ker ≤ (δ.toAddMonoidHom.comp φ.toAddMonoidHom).ker) (x : M) :
    WeilConjectures.CurveTrace.ScalarQuotientTrace.coordinateAdd δ u hu φ hk (u x) = δ (φ x) :=
  AddMonoidHom.liftOfRightInverse_comp_apply u.toAddMonoidHom (Function.surjInv hu)
    (Function.rightInverse_surjInv hu) ⟨δ.toAddMonoidHom.comp φ.toAddMonoidHom, hk⟩ x

def _root_.WeilConjectures.CurveTrace.ScalarQuotientTrace.coordinate (δ : R →+* S) (hδ : Function.Surjective δ)
    (u : M →ₛₗ[δ] N) (hu : Function.Surjective u) (φ : M →ₗ[R] R)
    (hk : u.toAddMonoidHom.ker ≤ (δ.toAddMonoidHom.comp φ.toAddMonoidHom).ker) : N →ₗ[S] S :=
  { WeilConjectures.CurveTrace.ScalarQuotientTrace.coordinateAdd δ u hu φ hk with
    map_smul' := by
      intro s y
      obtain ⟨r, rfl⟩ := hδ s
      obtain ⟨x, rfl⟩ := hu y
      change WeilConjectures.CurveTrace.ScalarQuotientTrace.coordinateAdd δ u hu φ hk (δ r • u x) = δ r • WeilConjectures.CurveTrace.ScalarQuotientTrace.coordinateAdd δ u hu φ hk (u x)
      rw [← u.map_smulₛₗ, WeilConjectures.CurveTrace.ScalarQuotientTrace.coordinateAdd_apply, WeilConjectures.CurveTrace.ScalarQuotientTrace.coordinateAdd_apply, φ.map_smul]
      simp only [smul_eq_mul, map_mul] }

theorem _root_.WeilConjectures.CurveTrace.ScalarQuotientTrace.coordinate_apply (δ : R →+* S) (hδ : Function.Surjective δ)
    (u : M →ₛₗ[δ] N) (hu : Function.Surjective u) (φ : M →ₗ[R] R)
    (hk : u.toAddMonoidHom.ker ≤ (δ.toAddMonoidHom.comp φ.toAddMonoidHom).ker) (x : M) :
    WeilConjectures.CurveTrace.ScalarQuotientTrace.coordinate δ hδ u hu φ hk (u x) = δ (φ x) :=
  WeilConjectures.CurveTrace.ScalarQuotientTrace.coordinateAdd_apply δ u hu φ hk x

end WeilConjectures.CurveTrace.ScalarQuotientTrace

end


