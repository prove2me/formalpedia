-- Prove2me | solution 1 for GlobalTheory.UnitPsi.exists_rescale_even_bimult_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:00:38.98761+00:00
-- url     : https://prove2.me/submissions/b8378e0a-e1e9-407b-9bb7-4ac9a10fc501

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_4c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalFunctionOfHomomorphismStatement
import Definitions.hex_8d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RescalePsiEvenTauBimultIffStatement
import Definitions.hex_12.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomEvenDefectBimultiplicativePeriods
import Definitions.hex_0c.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHalfRankOne
import Definitions.hex_27.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUnitValEqMul
import Definitions.hex_56.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PsiScalarsRelationsUpToBaseUnits
import Definitions.hex_c6.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationRescaleTauBimultExistsStatement
import Definitions.hex_47.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubicalFunctionLiftUnitsStatement
import Definitions.hex_0a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiScalingIntegralRescaleStatement
import Definitions.hex_c7.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerationRescaleEvenBimultExists
import Theorems.hex_2d.hex_1b.Thm_GlobalTheory_UnitPsi_rescale_rescale
import Theorems.hex_b4.hex_df.Thm_GlobalTheory_UnitPsi_even_step
import Theorems.hex_8c.hex_c9.Thm_GlobalTheory_UnitPsi_top_step
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_f3.hex_08.Thm_GlobalTheory_T_degeneration_rescale_tau_bimult_exists
import Theorems.hex_74.hex_97.Thm_GlobalTheory_ThetaFamily_IsFibreFrame_rescale
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.UnitPsi
namespace GlobalTheory.UnitPsi
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R]
    (D : DegPre R), ∃ g : D.X → (FractionRing R)ˣ, (GlobalTheory.PolDeg.rescale D g).PsiEven ∧
      (GlobalTheory.PolDeg.rescale D g).TauBimult ∧ Nonempty (PsiOn (GlobalTheory.PolDeg.rescale D g) ⊤) := by
  intro R _ _ _ _ D
  obtain ⟨g₁, h₁⟩ := GlobalTheory.T.degeneration_rescale_tau_bimult_exists R D
  obtain ⟨g₂, e₂, b₂⟩ := even_step R (GlobalTheory.PolDeg.rescale D g₁) h₁
  obtain ⟨g₃, e₃, b₃, p₃⟩ := top_step R _ e₂ b₂
  refine ⟨fun χ => g₃ χ * g₂ χ * g₁ χ, ?_⟩
  rw [rescale_rescale, rescale_rescale] at e₃ b₃ p₃
  exact ⟨e₃, b₃, p₃⟩
end GlobalTheory.UnitPsi
