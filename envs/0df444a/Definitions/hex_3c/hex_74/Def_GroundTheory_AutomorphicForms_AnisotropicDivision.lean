-- Prove2me | Definitions.hex_3c.hex_74.Def_GroundTheory_AutomorphicForms_AnisotropicDivision
-- name    : GroundTheory_AutomorphicForms_AnisotropicDivision
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:03:48.167584+00:00
-- url     : https://prove2.me/theorems/3c7489c9-982a-5731-a7c0-4c999eeddfa4
-- title:
--   Anisotropic Division
-- statement:
--   Definitions and structural lemmas for Anisotropic Division, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/AnisotropicDivision.lean

import Mathlib
import Definitions.hex_97.hex_96.Def_GroundTheory_AutomorphicForms_AnisotropicRestrict
import Definitions.hex_24.hex_86.Def_GroundTheory_AutomorphicForms_AnisotropicHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open Module Matrix TensorProduct NumberField IsDedekindDomain
open scoped NumberField.AdeleRing
set_option linter.unusedSectionVars false
namespace GroundTheory.Automorphic
noncomputable section
namespace Anisotropic
variable {K : Type*} [Field K] {κ : Type*} [Fintype κ] [DecidableEq κ]
section General
variable {A : Type*} [Ring A] [Algebra K A] (b : Basis κ K A)
variable (R : Type*) [CommRing R] [Algebra K R] {R' : Type*} [CommRing R'] [Algebra K R']
variable {R}
variable (R)
def normCoords (y : κ → R) : Fin 1 → R := fun _ => (rmat b R ((coords b R).symm y)).det
variable {R}
def normPoly (i : Fin 1) : MvPolynomial κ K :=
  normCoords b (MvPolynomial κ K) MvPolynomial.X i
end General
section Division
variable [NumberField K] {D : Type*} [DivisionRing D] [Algebra K D] {d : ℕ} (b : Basis (Fin d) K D)
def rmatUnits (R : Type*) [CommRing R] [Algebra K R] : (R ⊗[K] D)ˣ →* GL (Fin d) R :=
  Units.map (rmatHom b R : R ⊗[K] D →ₐ[R] Matrix (Fin d) (Fin d) R).toRingHom.toMonoidHom
def normOneUnits : Subgroup (𝔸[K] ⊗[K] D)ˣ :=
  (Reduction.normOneGL K d).comap (rmatUnits b 𝔸[K])
def rationalUnits' : (K ⊗[K] D)ˣ →* (𝔸[K] ⊗[K] D)ˣ :=
  Units.map (baseMap (Algebra.ofId K 𝔸[K]) : K ⊗[K] D →ₐ[K] 𝔸[K] ⊗[K] D).toRingHom.toMonoidHom
end Division
end Anisotropic
end
end GroundTheory.Automorphic


