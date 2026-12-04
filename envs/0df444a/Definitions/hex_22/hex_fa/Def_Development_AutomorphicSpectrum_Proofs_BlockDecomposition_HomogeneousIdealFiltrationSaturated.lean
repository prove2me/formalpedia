-- Prove2me | Definitions.hex_22.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousIdealFiltrationSaturated
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomogeneousIdealFiltrationSaturated
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T23:17:55.670727+00:00
-- url     : https://prove2.me/theorems/22fa5b67-9cea-57cd-a2fd-e9d52ab4ce62
-- title:
--   Homogeneous Ideal Filtration Saturated
-- statement:
--   Definitions and structural lemmas for Homogeneous Ideal Filtration Saturated, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HomogeneousIdealFiltrationSaturated.lean

import Mathlib
import Definitions.hex_ae.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VanIdealHomog
import Definitions.hex_70.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompatibleSectionsGlueHomogeneousStatement
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out MvPolynomial GlobalTheory.CompanionTheory.GE
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (PSpace)
noncomputable section
namespace GlobalTheory.CompanionTheory.GE.Lift
variable {R : Type} [CommRing R] (I : Ideal R) (N : ℕ)
def iota : reesAlgebra I →+* Polynomial (MvPolynomial (Fin (N + 1)) R) :=
  (Polynomial.mapRingHom (C : R →+* MvPolynomial (Fin (N + 1)) R)).comp
    (reesAlgebra I).val.toRingHom
def Psi : MvPolynomial (Fin (N + 1)) (reesAlgebra I) →+*
    Polynomial (MvPolynomial (Fin (N + 1)) R) :=
  eval₂Hom (iota I N) (fun i => Polynomial.C (X i))
def phi (d : ℕ) (p : MvPolynomial (Fin (N + 1)) (reesAlgebra I)) :
    MvPolynomial (Fin (N + 1)) R :=
  (Psi I N p).coeff d
variable {I N}
theorem phi_add (d : ℕ) (p q : MvPolynomial (Fin (N + 1)) (reesAlgebra I)) :
    phi I N d (p + q) = phi I N d p + phi I N d q := by
  unfold GlobalTheory.CompanionTheory.GE.Lift.phi
  rw [map_add, Polynomial.coeff_add]
theorem phi_zero (d : ℕ) : phi I N d 0 = 0 := by
  unfold GlobalTheory.CompanionTheory.GE.Lift.phi
  rw [map_zero, Polynomial.coeff_zero]
theorem phi_X_mul (d : ℕ) (i : Fin (N + 1)) (p : MvPolynomial (Fin (N + 1)) (reesAlgebra I)) :
    phi I N d (X i * p) = X i * phi I N d p := by
  unfold GlobalTheory.CompanionTheory.GE.Lift.phi
  rw [map_mul, GlobalTheory.CompanionTheory.GE.Lift.Psi, MvPolynomial.eval₂Hom_X', Polynomial.coeff_C_mul]
theorem phi_C_mul (d : ℕ) (b : reesAlgebra I) (p : MvPolynomial (Fin (N + 1)) (reesAlgebra I)) :
    phi I N d (C b * p) = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal d,
      C ((b : Polynomial R).coeff x.1) * phi I N x.2 p := by
  unfold GlobalTheory.CompanionTheory.GE.Lift.phi
  rw [map_mul, Polynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [GlobalTheory.CompanionTheory.GE.Lift.Psi, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C,
    GlobalTheory.CompanionTheory.GE.Lift.iota, RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
  rfl
def reesIdeal (L : ℕ → Ideal (MvPolynomial (Fin (N + 1)) R))
    (hL : ∀ k e, (I.map (C : R →+* MvPolynomial (Fin (N + 1)) R)) ^ k * L e ≤ L (e + k)) :
    Ideal (MvPolynomial (Fin (N + 1)) (reesAlgebra I)) where
  carrier := {p | ∀ d, phi I N d p ∈ L d}
  add_mem' := fun hp hq d => by
    rw [phi_add]
    exact add_mem (hp d) (hq d)
  zero_mem' := fun d => by
    rw [phi_zero]
    exact zero_mem _
  smul_mem' := fun c p hp => by
    show ∀ d, phi I N d (c * p) ∈ L d
    induction c using MvPolynomial.induction_on with
    | C b =>
      intro d
      rw [phi_C_mul]
      refine sum_mem fun x hx => ?_
      have hx' : x.2 + x.1 = d := by
        rw [add_comm]
        exact Finset.HasAntidiagonal.mem_antidiagonal.1 hx
      rw [← hx']
      refine hL x.1 x.2 ?_
      refine Ideal.mul_mem_mul ?_ (hp x.2)
      rw [← Ideal.map_pow]
      exact Ideal.mem_map_of_mem _ ((mem_reesAlgebra_iff I _).1 b.2 x.1)
    | add a b ha hb =>
      intro d
      rw [add_mul, phi_add]
      exact add_mem (ha d) (hb d)
    | mul_X a i ha =>
      intro d
      rw [mul_comm a, mul_assoc, phi_X_mul]
      exact Ideal.mul_mem_left _ _ (ha d)
end GlobalTheory.CompanionTheory.GE.Lift


