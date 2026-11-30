-- Prove2me | Definitions.hex_5e.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugacyClassPartEqWeightMulKottwitzPointSum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugacyClassPartEqWeightMulKottwitzPointSum
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T20:24:35.00312+00:00
-- url     : https://prove2.me/theorems/5e06985e-762c-501c-b047-8a0747e4b643
-- title:
--   Conjugacy Class Part Eq Weight Mul Kottwitz Point Sum
-- statement:
--   Definitions and structural lemmas for Conjugacy Class Part Eq Weight Mul Kottwitz Point Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConjugacyClassPartEqWeightMulKottwitzPointSum.lean

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_ae.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToVInjective
import Definitions.hex_98.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumDoubleCosetEqFinsumOrbit
import Definitions.hex_99.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixLineConjIff
import Definitions.hex_f7.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianPositivityInvariant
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
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
namespace GlobalTheory.CxUnfoldGen
open GlobalTheory.CxUnfold
section Abstract
variable {Γ : Type} [Group Γ]
end Abstract
end GlobalTheory.CxUnfoldGen
noncomputable section
namespace GlobalTheory.CxUnfoldGen
open GlobalTheory.CxUnfold
section Point
variable {Γ G₁ G₂ : Type} [Group Γ] [Group G₁] [Group G₂]
def cosetVal (ι₁ : Γ →* G₁) (ι₂ : Γ →* G₂) (K₁ : Subgroup G₁) (K₂ : Subgroup G₂) (γ : G₁) (δ : G₂)
    (f₁ : G₁ → ℂ) (φ : G₂ → ℂ) (u : LeftCosets (ι₁.prod ι₂) (K₁.prod K₂)) : ℂ :=
  f₁ ((LeftCosets.rep _ _ u).1⁻¹ * γ * (LeftCosets.rep _ _ u).1) *
    φ ((LeftCosets.rep _ _ u).2⁻¹ * δ * (LeftCosets.rep _ _ u).2)
variable (ι₁ : Γ →* G₁) (ι₂ : Γ →* G₂) {K₁ : Subgroup G₁} {K₂ : Subgroup G₂} (γ : G₁) (δ : G₂)
  {f₁ : G₁ → ℂ} {φ : G₂ → ℂ}
end Point
end GlobalTheory.CxUnfoldGen
noncomputable section
namespace GlobalTheory.CxUnfoldGen
open GlobalTheory.CxUnfold
end GlobalTheory.CxUnfoldGen


