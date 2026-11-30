-- Prove2me | solution 1 for GlobalTheory.EX.range_eq_of_faithful
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:41:31.066691+00:00
-- url     : https://prove2.me/submissions/2a41a267-9b2c-47a7-bd2b-c4935fe674e6

import Mathlib
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_65.hex_98.Def_Formalism_LocalToGlobal_HermitianColumns_SymAll
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_15.hex_77.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_Statement
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_fb.hex_a8.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_GoodPairSystems
import Definitions.hex_41.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointConductorPlacesExcludedSet
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EX
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR
open NumberField IsDedekindDomain GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.EX
theorem _root_.solution {Γ : Type*} [CommGroup Γ] [Finite Γ] (φ ψ : Γ →* ℂˣ) (hφ : Function.Injective φ)
    (hψ : Function.Injective ψ) : φ.range = ψ.range := by
  haveI : NeZero (Nat.card Γ) := ⟨Nat.card_pos.ne'⟩
  have key : ∀ χ : Γ →* ℂˣ, Function.Injective χ → χ.range = rootsOfUnity (Nat.card Γ) ℂ := by
    intro χ hχ
    apply Subgroup.eq_of_le_of_card_ge
    · rintro _ ⟨y, rfl⟩
      rw [mem_rootsOfUnity, ← map_pow, pow_card_eq_one', map_one]
    · rw [← Nat.card_congr (MonoidHom.ofInjective hχ).toEquiv]
      exact card_rootsOfUnity ℂ (Nat.card Γ)
  rw [key φ hφ, key ψ hψ]
end GlobalTheory.EX
