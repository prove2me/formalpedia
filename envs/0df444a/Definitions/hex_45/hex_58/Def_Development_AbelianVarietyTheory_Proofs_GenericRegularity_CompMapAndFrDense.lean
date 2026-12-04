-- Prove2me | Definitions.hex_45.hex_58.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_CompMapAndFrDense
-- name    : Development_AbelianVarietyTheory_Proofs_GenericRegularity_CompMapAndFrDense
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:09:43.102153+00:00
-- url     : https://prove2.me/theorems/45582f31-efbe-5d69-82a8-fcd15b18fcea
-- title:
--   Comp Map And Fr Dense
-- statement:
--   Definitions and structural lemmas for Comp Map And Fr Dense, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/CompMapAndFrDense.lean

import Mathlib
import Definitions.hex_62.hex_50.Def_Formalism_LocalToGlobal_ProjectiveLattices_FnDefE
import Definitions.hex_52.hex_30.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieGen
import Definitions.hex_44.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_PoinStatementPfD
import Definitions.hex_cc.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SupCLeISupGeneric
import Definitions.hex_c1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFramesOfHolPeriods
import Definitions.hex_61.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ContinuousRmulPair
import Definitions.hex_0c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameBorelGroupoidProperties
import Definitions.hex_35.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointBaseChangeUniqueReflIff
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD CompSplitPfB
namespace GlobalTheory.Reg.GenericFrameDensity
section Gen
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {r : ℕ}
open Classical in

def toGoodAut (c : Coeff l) (σ : c.F →+* ℂ) : ℂ →+* ℂ := if GoodEmb c σ then RingHom.id ℂ else starRingEnd ℂ
end Gen
end GlobalTheory.Reg.GenericFrameDensity


