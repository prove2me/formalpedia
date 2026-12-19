-- Prove2me | Definitions.hex_7a.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_LocalEmbeddingNorms_LeviDiv
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_LocalEmbeddingNorms_LeviDiv
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T06:00:45.073737+00:00
-- url     : https://prove2.me/theorems/7ad455a3-a786-5cbb-b0ea-7b005875f99b
-- title:
--   Levi Div
-- statement:
--   Definitions and structural lemmas for Levi Div, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/GammaLaurentFactors/LocalEmbeddingNorms/LeviDiv.lean

import Definitions.hex_e6.hex_3a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_HodgeTateFromSandwich
import Definitions.hex_0c.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_LaurentBlockInduction_LdMulti
import Definitions.hex_4b.hex_49.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_LaurentBlockInduction_LdBlock
import Definitions.hex_74.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_LocalZetaIntegralLaurentExpansion
import Definitions.hex_fc.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_LocalZetaIntegralShellMean
import Definitions.hex_27.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_LocalZetaIntegralTateComparison
import Definitions.hex_24.hex_2e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_LocalZetaFunctionalUniqueness
import Theorems.hex_42.hex_c8.Thm_Formalism_L2_SG_Pf_Sinf_levi
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_LiftsToSymplectic_levi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Measure GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Parabolic
open GroundTheory.Automorphic.GodementJacquet
open scoped NNReal ENNReal Classical ValuativeRel
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
namespace UpperTheory.V.Z.Gam
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} {β : Fin n → ℕ}
  {W : Type} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
end UpperTheory.V.Z.Gam


