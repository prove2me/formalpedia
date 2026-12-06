-- Prove2me | Definitions.hex_ca.hex_3e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_CoeSmEqSymm
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_CoeSmEqSymm
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T19:55:11.207989+00:00
-- url     : https://prove2.me/theorems/ca3e77cd-e2bb-5883-8648-b86ef53deafa
-- title:
--   Coe Sm Eq Symm
-- statement:
--   Definitions and structural lemmas for Coe Sm Eq Symm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/SiegelHeights/CoeSmEqSymm.lean

import Definitions.hex_d8.hex_38.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_SiegelHeight
import Definitions.hex_19.hex_25.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SiegelHeights_MultiCentre
import Definitions.hex_eb.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_IsArchSmoothOfContDiffChart
import Definitions.hex_ce.hex_8b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_ContDiffChartOfIsArchSmooth
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_86.hex_7e.Thm_GroundTheory_Automorphic_AutomorphicForm_IsSmoothKZ_uAction
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_70.hex_fb.Thm_UpperTheory_contDiff_chart_of_isArchSmooth
import Theorems.hex_ba.hex_6f.Thm_UpperTheory_isArchSmooth_of_contDiff_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
namespace UpperTheory.V.Fb
attribute [local instance 100] LieRing.ofAssociativeRing
variable (E : Type) [Field E] [NumberField E] [IsTotallyReal E] (a : ℕ)
theorem sm_eq : TR.Sm E a = archSmooth E a :=
  le_antisymm (fun φ h => UpperTheory.isArchSmooth_of_contDiff_chart E a φ h) fun φ h => UpperTheory.contDiff_chart_of_isArchSmooth E a φ h
def smEq : TR.Sm E a ≃ₗ[ℂ] archSmooth E a := LinearEquiv.ofEq _ _ (sm_eq E a)
def uTR : UEnv E a →ₐ[ℝ] Module.End ℂ (TR.Sm E a) :=
  ((smEq E a).symm.conjAlgEquiv ℝ).toAlgHom.comp uAction
variable {E a}
open Classical in

def genU (v : InfinitePlace E) (i j : Fin a) : UEnv E a :=
  UniversalEnvelopingAlgebra.ι ℝ (lieEq E a (TR.toL (Matrix.single i j (Pi.single v 1))))
end UpperTheory.V.Fb


