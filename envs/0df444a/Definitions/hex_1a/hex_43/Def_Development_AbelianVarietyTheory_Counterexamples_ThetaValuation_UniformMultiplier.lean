-- Prove2me | Definitions.hex_1a.hex_43.Def_Development_AbelianVarietyTheory_Counterexamples_ThetaValuation_UniformMultiplier
-- name    : Development_AbelianVarietyTheory_Counterexamples_ThetaValuation_UniformMultiplier
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T18:07:16.343163+00:00
-- url     : https://prove2.me/theorems/1a43b55e-c12f-5335-9104-fab17e84d726
-- title:
--   Uniform Multiplier
-- statement:
--   Definitions and structural lemmas for Uniform Multiplier, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/ThetaValuation/UniformMultiplier.lean

import Mathlib
import Definitions.hex_d3.hex_b0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SupAtUnit
import Definitions.hex_78.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_NegLogEpStar
import Definitions.hex_e4.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelDataX
import Definitions.hex_e6.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLattice
import Definitions.hex_f8.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GamAtOfLawsCore
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_LatticeAndConstantUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
  ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatB
  ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLat
namespace GlobalTheory.ModelLatExamples
end GlobalTheory.ModelLatExamples


