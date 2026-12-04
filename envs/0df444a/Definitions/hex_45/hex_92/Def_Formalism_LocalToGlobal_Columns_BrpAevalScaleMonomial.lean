-- Prove2me | Definitions.hex_45.hex_92.Def_Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
-- name    : Formalism_LocalToGlobal_Columns_BrpAevalScaleMonomial
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:36:15.689747+00:00
-- url     : https://prove2.me/theorems/45921edd-0774-570d-ae25-c29d1dc7eab5
-- title:
--   Brp Aeval Scale Monomial
-- statement:
--   Definitions and structural lemmas for Brp Aeval Scale Monomial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrpAevalScaleMonomial.lean

import Mathlib
import Definitions.hex_92.hex_93.Def_Formalism_LocalToGlobal_Columns_BrpStarLatLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField
open scoped Matrix
noncomputable section
namespace Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV
section Scale
variable {K σ : Type} [Field K] [Fintype σ]
end Scale
section Scalar
variable (K : Type) [Field K] {n : ℕ}
def brpSc (t : Kˣ) : GL (Fin n) K := Units.map (algebraMap K (Matrix (Fin n) (Fin n) K)).toMonoidHom t
end Scalar
section Chi
variable (K : Type) [Field K] {n : ℕ}
def brpConst : GL (Fin n) K →* (Unit → GL (Fin n) K) := MonoidHom.pi fun _ => MonoidHom.id _
def chiW (lam : DomWeight n) : GL (Fin n) K →* K :=
  (LinearMap.det : Module.End K (VV K (oneW lam)) →* K).comp ((rhoK (oneW lam)).comp (brpConst K))
def wsum (lam : DomWeight n) : ℤ := ∑ i, lam.w i
end Chi
section ChiPow
variable (K : Type) [Field K] [CharZero K] {n : ℕ}
def brpGL (M : Matrix (Fin n) (Fin n) K) (h : IsUnit M.det) : GL (Fin n) K := Matrix.nonsingInvUnit M h
theorem brp_isUnit_transvection (i j : Fin n) (hij : i ≠ j) (c : K) : IsUnit (Matrix.transvection i j c).det := by
  rw [Matrix.det_transvection_of_ne _ _ hij]
  exact isUnit_one
def brpDiag : (Fin n → Kˣ) →* GL (Fin n) K :=
  (Units.map (Matrix.diagonalRingHom (Fin n) K).toMonoidHom).comp (MulEquiv.piUnits.symm.toMonoidHom)
end ChiPow
section ChiPow2
variable (K : Type) [Field K] [CharZero K] {n : ℕ}
end ChiPow2
section ChiPow3
variable (K : Type) [Field K] [CharZero K] {n : ℕ}
abbrev dimW (lam : DomWeight n) : ℕ := Module.finrank K (VV K (oneW lam))
end ChiPow3
end Formalism.L2.Col


