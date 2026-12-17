-- Prove2me | Definitions.hex_16.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEffCartierCompl
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEffCartierCompl
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:03:39.294532+00:00
-- url     : https://prove2.me/theorems/1657f8f2-a824-5ef2-babf-b35693c00453
-- title:
--   Exists Eff Cartier Compl
-- statement:
--   Definitions and structural lemmas for Exists Eff Cartier Compl, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEffCartierCompl.lean

import Mathlib
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CuspIso
import Definitions.hex_84.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Multiplier
import Definitions.hex_8e.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagSpaceComponentSmoothProjectiveConnected
import Definitions.hex_c9.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CommonRestrIsoTens
import Definitions.hex_70.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeFormula
import Definitions.hex_68.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsBijectiveKappa
import Definitions.hex_de.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SysExOfPol
import Definitions.hex_0f.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefLineBundleWeightGapStatement
import Definitions.hex_90.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsExtendVanishCompactifiedFlagSpaceStatement
import Definitions.hex_18.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanBdLeSpace
import Definitions.hex_e9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyIntegralFlagModelOfSmoothCoefficientFiel
import Definitions.hex_f7.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PushInvertibleOfHasTheta
import Definitions.hex_25.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasFibrewiseNonvanishingThetaSectionOfSmoothMode
import Definitions.hex_bc.hex_c2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AdmissibleBaseChartRing_5c7cba666a6da6ed
import Definitions.hex_f1.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleIsoExponentDivisorPullbackFlagCoverStatement
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open Filter
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompProport
section Flag
open GlobalTheory.VarFlag
open GlobalTheory.ShFam (EigFrame FlagCpt FlagTor)
open GlobalTheory.Toroidal (gen genι genStr genBd genBdIdeal HasToricChart)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
end Flag
section Good
open Formalism.BasicNotions Formalism.L2.Theta GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.DegCmp
open GlobalTheory.Toroidal (genBd HasToricChart)
end Good
end GlobalTheory.CompProport


