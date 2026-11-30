-- Prove2me | Definitions.hex_68.hex_46.Def_Formalism_LocalToGlobal_HermitianColumns_CoordinateLatticeSelfDual
-- name    : Formalism_LocalToGlobal_HermitianColumns_CoordinateLatticeSelfDual
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T17:52:05.982112+00:00
-- url     : https://prove2.me/theorems/6846eaa0-446e-569e-b0e6-e4d00fc9036b
-- title:
--   Coordinate Lattice Self Dual
-- statement:
--   Definitions and structural lemmas for Coordinate Lattice Self Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianColumns/CoordinateLatticeSelfDual.lean

import Definitions.hex_23.hex_b7.Def_Formalism_LocalToGlobal_HermitianColumns_InLocalDiscriminantKernel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.Herm
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.BasicNotions
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
def toGLb {V : Type} [AddCommGroup V] [Module E V] {n : ℕ} (b : Module.Basis (Fin n) E V) :
    (V ≃ₗ[E] V) ≃* GL (Fin n) E :=
  (LinearMap.GeneralLinearGroup.generalLinearEquiv E V).symm.trans
    (Units.mapEquiv (LinearMap.toMatrixAlgEquiv b).toMulEquiv)
def AdStep {n : ℕ} (σ : E →ₐ[F] E) (J : Matrix (Fin n) (Fin n) E) (U : Subgroup (GL (Fin n) (E ⊗[F] Af F)))
    (y y' : GL (Fin n) (E ⊗[F] Af F)) (γ : GL (Fin n) E) (v : HeightOneSpectrum (𝓞 F)) : Prop :=
  ∃ κ ∈ U, ∃ η ∈ UPts σ J (Af F), (∀ w : HeightOneSpectrum (𝓞 F), w ≠ v → bc (prV (E := E) w) η = 1) ∧
    bc (inclE (F := F) (Af F)) γ * y' = y * η * κ
def AdSame {n : ℕ} (U : Subgroup (GL (Fin n) (E ⊗[F] Af F)))
    (y y' : GL (Fin n) (E ⊗[F] Af F)) (γ : GL (Fin n) E) : Prop :=
  ∃ κ ∈ U, bc (inclE (F := F) (Af F)) γ * y' = y * κ
def UAd (hc : CMData F E) (S : HSpace E) : Subgroup (GL (Fin S.rank) (E ⊗[F] AdeleRing (𝓞 F) F)) :=
  UPts hc.sig S.gram (AdeleRing (𝓞 F) F)
def URe (S : HSpace E) (τ : E →+* ℂ) : Subgroup (GL (Fin S.rank) ℂ) :=
  UJ (starRingEnd ℂ) (S.gram.map τ)
end Formalism.L2.Herm
end


