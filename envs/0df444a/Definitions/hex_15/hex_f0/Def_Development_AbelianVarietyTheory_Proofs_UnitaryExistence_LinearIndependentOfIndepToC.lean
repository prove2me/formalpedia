-- Prove2me | Definitions.hex_15.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LinearIndependentOfIndepToC
-- name    : Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LinearIndependentOfIndepToC
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-02T18:05:11.669894+00:00
-- url     : https://prove2.me/theorems/15f0e88e-e4b7-5635-b11b-bf787b7b4d0d
-- title:
--   Linear Independent Of Indep To C
-- statement:
--   Definitions and structural lemmas for Linear Independent Of Indep To C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/LinearIndependentOfIndepToC.lean

import Mathlib
import Definitions.hex_bf.hex_53.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieUpA
import Definitions.hex_61.hex_28.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_BaseChangeTensorProduct
import Definitions.hex_e6.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_SiegelSpaceAlgebraHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace GlobalTheory.ReadingComparison
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps
  ReciprocityTheory.ChartRestriction.G.PullbackSections
open scoped TensorProduct
open GlobalTheory.IndefiniteRowSideFullHecke
section General
variable {K L : Type} [Field K] [Field L] [Algebra K L] {σ : K →+* ℂ} {σ' : L →+* ℂ}
  {C W : Type} [AddCommGroup C] [Module K C] [AddCommGroup W] [Module ℂ W]
end General
variable {D : D7} {T : Top D} (h : LawsP T) (j : ℕ)
end GlobalTheory.ReadingComparison


