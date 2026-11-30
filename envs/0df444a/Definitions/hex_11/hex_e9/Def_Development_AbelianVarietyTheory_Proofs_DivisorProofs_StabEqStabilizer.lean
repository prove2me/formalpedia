-- Prove2me | Definitions.hex_11.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabEqStabilizer
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabEqStabilizer
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T18:43:17.053336+00:00
-- url     : https://prove2.me/theorems/11e99b1a-efaa-56b9-826e-2345808657d1
-- title:
--   Stab Eq Stabilizer
-- statement:
--   Definitions and structural lemmas for Stab Eq Stabilizer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StabEqStabilizer.lean

import Mathlib
import Definitions.hex_e4.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointSide
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LKCount
def LeftCosets {Γ G : Type} [Group Γ] [Group G] (_ι : Γ →* G) (K : Subgroup G) : Type := G ⧸ K
namespace LeftCosets
variable {Γ G : Type} [Group Γ] [Group G] (ι : Γ →* G) (K : Subgroup G)
instance : MulAction Γ (LeftCosets ι K) := MulAction.compHom (G ⧸ K) ι
def mk (x : G) : LeftCosets ι K := ((x : G ⧸ K) : G ⧸ K)
def rep (y : LeftCosets ι K) : G := Quotient.out (y : G ⧸ K)
variable {ι K}
end LeftCosets
section Terms
variable {Γ G₁ G₂ : Type} [Group Γ] [Group G₁] [Group G₂]
def cosetTerm (ι₁ : Γ →* G₁) (ι₂ : Γ →* G₂) (θ : G₂ →* G₂) (K₁ : Subgroup G₁) (K₂ : Subgroup G₂) (δ : G₂)
    (f₁ : G₁ → ℂ) (φ : G₂ → ℂ) (y : LeftCosets (ι₁.prod ι₂) (K₁.prod K₂)) (γ : Γ) : ℂ :=
  term ι₁ ι₂ θ δ f₁ φ (LeftCosets.rep _ _ y) γ
end Terms
end GlobalTheory.LKCount


