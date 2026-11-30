-- Prove2me | Definitions.hex_19.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CcDualWtAnti
-- name    : Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CcDualWtAnti
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T13:06:31.492281+00:00
-- url     : https://prove2.me/theorems/198a27c1-22dd-5185-b72f-b5d4c2c19abe
-- title:
--   Cc Dual Wt Anti
-- statement:
--   Definitions and structural lemmas for Cc Dual Wt Anti, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CcDualWtAnti.lean

import Definitions.hex_25.hex_3a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudDefs
import Definitions.hex_9b.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ResidueClassCountOfTensorBasisInclusion
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility
section Formal2
variable {O Kf V₁ V₂ V : Type*} [CommRing O] [Field Kf] [Algebra O Kf] [AddCommGroup V₁] [Module Kf V₁] [Module O V₁]
  [IsScalarTower O Kf V₁] [AddCommGroup V₂] [Module Kf V₂] [Module O V₂] [IsScalarTower O Kf V₂] [AddCommGroup V]
  [Module Kf V] [Module O V] [IsScalarTower O Kf V]
end Formal2
section RSC
variable {p n' : ℕ} (R : RS p n') {m : ℕ}
variable {X₁ X₂ X : Fin n' → Fin (m + 1) → ℤ}
def IntB (μ : Vsp R.Kf X₁ →ₗ[R.Kf] Vsp R.Kf X₂ →ₗ[R.Kf] Vsp R.Kf X) : Prop :=
  ∀ M : Fin n' → Submodule R.O (Fin (m + 1) → R.Kf), (∀ s, IsLattice R.O (M s)) →
    ∀ F ∈ toV X₁ (Hten R.O X₁ M), ∀ z ∈ toV X₂ (Hten R.O X₂ M), μ F z ∈ toV X (Hten R.O X M)
variable {R}
end RSC
end Formalism.MainNotions.flipOneThree.Pf
end


