-- Prove2me | Definitions.hex_d7.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSystemRealisationRegularAtPrime
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSystemRealisationRegularAtPrime
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:58:34.852674+00:00
-- url     : https://prove2.me/theorems/d76b6b62-1bef-5061-9f73-707817e84b0e
-- title:
--   Exists Theta System Realisation Regular At Prime
-- statement:
--   Definitions and structural lemmas for Exists Theta System Realisation Regular At Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsThetaSystemRealisationRegularAtPrime.lean

import Mathlib
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemOfPolarisedLevel
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_8f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMemberP
import Definitions.hex_7b.hex_04.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_FinalTheorems
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.ThetaReal
noncomputable section
namespace GlobalTheory.ThetaRealAt
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
def locAt (R : Subalgebra o Ω) (𝔭 : Ideal R) [𝔭.IsPrime] : Subalgebra o Ω where
  carrier := {z | ∃ a b : R, b ∉ 𝔭 ∧ z = (a : Ω) / (b : Ω)}
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, h₁, rfl⟩ ⟨a₂, b₂, h₂, rfl⟩
    exact ⟨a₁ * a₂, b₁ * b₂, fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim h₁ h₂, by
      rw [div_mul_div_comm]; rfl⟩
  add_mem' := by
    rintro _ _ ⟨a₁, b₁, h₁, rfl⟩ ⟨a₂, b₂, h₂, rfl⟩
    have n₁ : (b₁ : Ω) ≠ 0 := fun e => h₁ (by rw [show b₁ = 0 from Subtype.ext e]; exact 𝔭.zero_mem)
    have n₂ : (b₂ : Ω) ≠ 0 := fun e => h₂ (by rw [show b₂ = 0 from Subtype.ext e]; exact 𝔭.zero_mem)
    exact ⟨a₁ * b₂ + b₁ * a₂, b₁ * b₂, fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim h₁ h₂, by
      rw [div_add_div _ _ n₁ n₂]; rfl⟩
  algebraMap_mem' r := ⟨algebraMap o R r, 1, fun h => (‹𝔭.IsPrime›.ne_top) ((Ideal.eq_top_iff_one _).2 h), by
    rw [OneMemClass.coe_one, div_one]; rfl⟩
end GlobalTheory.ThetaRealAt
end
end
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory


