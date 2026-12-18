-- Prove2me | Definitions.hex_ce.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombinedMetrizedBundleNefAntitone
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombinedMetrizedBundleNefAntitone
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T07:07:50.647484+00:00
-- url     : https://prove2.me/theorems/ce5f3d4f-091c-538e-ae37-d8975f78ff61
-- title:
--   Combined Metrized Bundle Nef Antitone
-- statement:
--   Definitions and structural lemmas for Combined Metrized Bundle Nef Antitone, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CombinedMetrizedBundleNefAntitone.lean

import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemConeOfMem
import Definitions.hex_0c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormsOfInduces
import Definitions.hex_c9.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicNormNefPartialSumsStatement
import Definitions.hex_e8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicNormNefIndicatorsStatement
import Definitions.hex_8d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NefCombinationOfPartialIndicatorsStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory GlobalTheory.ArInt GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam.Pad GlobalTheory.VertForm GlobalTheory.CoverNorm
noncomputable section
namespace GlobalTheory.HtNefCore
end GlobalTheory.HtNefCore


