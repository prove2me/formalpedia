-- Prove2me | solution 1 for GlobalTheory.LN.uniformisation_dvr
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:29:49.543517+00:00
-- url     : https://prove2.me/submissions/28f6a7de-9ef9-42b7-b117-bdceb5383682

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_11.hex_98.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ToATotal
import Definitions.hex_d3.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CardTorsionPointsAbelianVarietyStatement
import Definitions.hex_9d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsDegenerationDataUniformisationOfTorsionCouStatement
import Definitions.hex_7f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionIdentificationWithPairing
import Definitions.hex_bf.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisationCompleteDvrOfLaws
import Theorems.hex_1d.hex_65.Thm_GlobalTheory_T_card_torsion_points_abelianVariety
import Theorems.hex_2c.hex_d4.Thm_GlobalTheory_T_exists_degenerationData_uniformisation_of_torsionCount
import Theorems.hex_25.hex_f4.Thm_GlobalTheory_TorsionIso_torsion_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.LN
open GlobalTheory GlobalTheory.LN
theorem solution : Laws → Laws2 → Laws3 → Laws4 → Laws5 → USt := by
  intro h1 h2 h3 h4 h5 V _ _ _ A G _ _ s
  obtain ⟨D, U, hL, hg, -⟩ := GlobalTheory.T.exists_degenerationData_uniformisation_of_torsionCount (GlobalTheory.T.card_torsion_points_abelianVariety h1.globalFns h1.rigidity) h1 h2 V A G s
  refine ⟨D, U, hL, hg, ?_⟩
  obtain ⟨hdvr, hcomp, hchar⟩ := s.cdvr
  have hadm : AdmBase V (IsLocalRing.maximalIdeal V) := ⟨inferInstance, inferInstance, inferInstance, hcomp⟩
  intro F _ _ _ k hk p
  obtain ⟨f, hf, -⟩ := GlobalTheory.TorsionIso.torsion_eq ⟨h1, h2, h3, h4, h5⟩ V _ hadm D A G s.semi U F k hk
  exact ⟨f p, (hf p _).2 rfl⟩
